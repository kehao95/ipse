#include "theory.hpp"
#include "search.hpp"
#include "terms.hpp"

#include <filesystem>
#include <iostream>
#include <set>
#include <stdexcept>

namespace ipse::live {
namespace {
using std::string;
using std::vector;
using record::encode;

bool installed(Store& db) {
    auto tables=db.rows("SELECT name FROM sqlite_master WHERE type='table' "
                        "AND name IN ('laws','evidence','instances')");
    if (!tables.empty() && tables.size()!=3)
        throw std::runtime_error("incomplete theory tables");
    return !tables.empty();
}

void describe(const string& id, const Bundle& b, size_t count) {
    auto q=encode(b.problem);
    const auto pos=q.find("\ngoal ");
    std::cout<<"law="<<id<<" instances="<<count<<" "
             <<q.substr(pos+1,q.find('\n',pos+1)-pos-1)<<" requires=[";
    for (size_t i=0;i<b.problem.signature.size();++i)
        std::cout<<(i?" ":"")<<b.problem.signature[i].name;
    auto term=encode(b.problem,b.proof);
    auto start=term.find("\nterm ")+1;
    std::cout<<"] "<<term.substr(start,term.find('\n',start)-start)<<'\n';
}

struct Case {
    Bundle original, rebuilt;
};

vector<Case> replay(Store& db,const string& id,const Bundle& law) {
    vector<Case> cases;
    std::set<string> seen;
    for (const auto& row:db.rows(
            "SELECT original,rebuilt,site FROM instances JOIN evidence ON evidence.id=source "
            "WHERE law=? ORDER BY source",{id})) {
        Case x{record::parse_bundle(row[0]),record::parse_bundle(row[1])};
        auto site=std::stoull(row[2]);
        if (std::to_string(site)!=row[2]) throw std::runtime_error("invalid site");
        auto key=distillation::audit(law,x.original,site,x.rebuilt);
        if (seen.insert(key).second) cases.push_back(std::move(x));
    }
    if (cases.size()<2) throw std::runtime_error("missing distinct reconstructions");
    return cases;
}

void write_case(const std::filesystem::path& dir,const string& name,const Bundle& b) {
    write_new_file((dir/(name+".question")).string(),encode(b.problem));
    write_new_file((dir/(name+".bundle")).string(),encode(b));
}
} // namespace

void prepare_theory(Store& db) {
    if (installed(db)) return;
    db.exec(R"sql(
CREATE TABLE laws(
 id INTEGER PRIMARY KEY, bundle TEXT UNIQUE NOT NULL);
CREATE TABLE evidence(
 id INTEGER PRIMARY KEY, original TEXT UNIQUE NOT NULL);
CREATE TABLE instances(
 law INTEGER NOT NULL REFERENCES laws, source INTEGER NOT NULL REFERENCES evidence,
 site INTEGER NOT NULL CHECK(site>=0), rebuilt TEXT NOT NULL, PRIMARY KEY(law,source));
)sql");
}

// Persist checked discoveries together with the exact sites needed for
// replay. A law is identified by its full ordered signature and proof.
// This operation grants no authority to any receiving question.
vector<string> publish_laws(Store& db,const vector<Bundle>& inputs,
                            const vector<distillation::Law>& laws) {
    vector<string> ids;
    for (const auto& law:laws) {
        if (law.instances.size()<2) throw std::runtime_error("missing law instances");
        const auto encoded=encode(law.rule);
        db.exec("INSERT INTO laws(bundle) VALUES(?) ON CONFLICT(bundle) DO NOTHING",{encoded});
        const auto id=db.rows("SELECT id FROM laws WHERE bundle=?",{encoded}).at(0).at(0);
        ids.push_back(id);
        for (const auto& occurrence:law.instances) {
            const auto raw=encode(inputs.at(occurrence.source));
            db.exec("INSERT INTO evidence(original) VALUES(?) ON CONFLICT(original) DO NOTHING",{raw});
            db.exec("INSERT INTO instances(law,source,site,rebuilt) "
                    "VALUES(?,(SELECT id FROM evidence WHERE original=?),?,?) "
                    "ON CONFLICT(law,source) DO NOTHING",
                    {id,raw,std::to_string(occurrence.site),encode(occurrence.rebuilt)});
        }
    }
    return ids;
}

int distill(Store& db,const vector<string>& args) {
    vector<Bundle> originals;
    if (!args.empty() && args.front()=="--files") {
        if (args.size()<5 || args.size()%2!=1)
            throw std::runtime_error("expected at least two QUESTION BUNDLE pairs");
        for (size_t i=1;i<args.size();i+=2) {
            auto b=record::restore(args[i+1]);
            if (encode(b.problem)!=encode(record::question(args[i])))
                throw std::runtime_error("source question mismatch: "+args[i]);
            originals.push_back(std::move(b));
        }
    } else {
        for (const auto& name:args) {
            auto answers=source_answers(db,name);
            if (answers.empty()) throw record::Missing("no checked answer for "+name);
            for (auto& b:answers) originals.push_back(std::move(b));
        }
    }
    if (originals.size()<2) throw std::runtime_error("expected at least two source proofs");
    auto laws=distillation::discover(originals);
    if (laws.empty()) {
        std::cerr<<"unresolved no shared derivation found in this fragment\n";
        return 2;
    }
    vector<string> ids;
    db.transaction([&] {
        prepare_theory(db);
        ids=publish_laws(db,originals,laws);
    });
    for (size_t i=0;i<laws.size();++i)
        describe(ids[i],laws[i].rule,laws[i].instances.size());
    return 0;
}

static Bundle read_law(Store& db,const string& id) {
    if (!installed(db)) throw std::runtime_error("no theory in this workspace");
    auto rows=db.rows("SELECT bundle FROM laws WHERE id=?",{id});
    if (rows.size()!=1) throw std::runtime_error("unknown law "+id);
    auto b=record::parse_bundle(rows[0][0]);
    auto verdict=check(b.problem,b.proof);
    if (verdict.status==Status::abort) throw record::Missing(verdict.diagnostic);
    if (verdict.status!=Status::accept || !b.problem.context.empty() ||
        !b.proof.defs.empty() || verdict.used.size()!=b.problem.signature.size() ||
        b.problem.goal->tag!=Tag::pi || b.proof.term->tag!=Tag::lam)
        throw std::runtime_error("invalid or nonminimal law "+id);
    return b;
}

int theory(Store& db,const string& id,const string& directory) {
    if (id.empty()) {
        if (installed(db))
            for (const auto& r:db.rows("SELECT id FROM laws ORDER BY id")) {
                auto law=read_law(db,r[0]);
                describe(r[0],law,replay(db,r[0],law).size());
            }
        return 0;
    }
    auto law=read_law(db,id);
    auto cases=replay(db,id,law);
    describe(id,law,cases.size());
    if (directory.empty()) return 0;
    const std::filesystem::path out(directory);
    if (!std::filesystem::create_directory(out))
        throw std::runtime_error("export directory already exists");
    write_case(out,"law",law);
    for (size_t i=0;i<cases.size();++i) {
        auto name=std::to_string(i+1);
        write_case(out,name,cases[i].original);
        write_new_file((out/(name+".rebuilt.bundle")).string(),encode(cases[i].rebuilt));
    }
    return 0;
}

std::optional<Bundle> try_import_law(Store& db,const string& id,const Problem& q) {
    auto law=read_law(db,id);
    replay(db,id,law);
    return transfer(law,opened(q));
}

void use(Store& db,const string& id,const string& owner) {
    auto row=db.rows("SELECT question FROM questions WHERE name=?",{owner});
    if (row.size()!=1) throw std::runtime_error("unknown destination");
    if (!try_import_law(db,id,record::parse_question(row[0][0])))
        throw std::runtime_error("missing or changed law prerequisites");
    const auto payload=id+" "+owner;
    bool queued=db.enqueue("law "+payload,"law",payload,true);
    std::cout<<(queued?"queued":"already requested")<<" law="<<id<<" question="<<owner<<'\n';
}
} // namespace ipse::live
