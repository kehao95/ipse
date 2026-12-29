// Experimental, untrusted proof transformations. No access to the checker
// internals. The only semantic decisions are made by ipse::check.
#include "extract.hpp"
#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>

namespace {
using namespace ipse;
using namespace ipse::record;
using namespace ipse::extraction;
using namespace std;
using Path = filesystem::path;

Result verify(const Bundle& b, Cost& cost) {
    auto r = cost.charge(check(b.problem, b.proof));
    require(r.status == Status::accept, r.diagnostic);
    return r;
}

void flatten(Bundle b, const Path& out, Cost& cost) {
    Expand e;
    for (const auto& d : b.proof.defs) e.defs.emplace(d.name,d.body);
    auto raw = b.proof.term;
    auto flat = e.run(raw);
    require(same_proof(cost,b.problem,raw,flat,b.proof.defs),"unfolding changed the proof");
    b.proof = {{},flat};
    verify(b, cost);
    save(out.string(),encode(b));
}

void extract(const Bundle& b, const Path& out, Cost& cost) {
    const Library lib(b.problem);
    auto discovery = propose(b, lib, sites(b), cost);
    auto& candidates = discovery.candidates;
    filesystem::create_directories(out);
    ostringstream catalog,manifest;
    manifest<<"id\trules\tparameters\tsources\n";
    size_t serial=0, verified=0;
    for (auto& item:candidates) {
        string id;
        do { id="H4_"+to_string(++serial); } while (lib.decl.contains(id));
        item.lemma.name=id;
        Result verdict{};
        auto rebuilt = reconstruct(b, item, cost, verdict);
        if (!rebuilt) continue;
        cost.charge(publish((out/(id+".module")).string(),*rebuilt,verdict,id,Limits{}));
        save((out/(id+".bundle")).string(),encode(*rebuilt));
        catalog<<def_line(item.lemma)<<'\n';
        ++verified;
        manifest<<id<<'\t'<<item.rules<<'\t'<<item.args.size()<<'\t';
        for (auto it=item.sources.begin(); it!=item.sources.end(); ++it)
            manifest<<(it==item.sources.begin() ? "" : ",")<<*it;
        manifest<<'\n';
    }
    save((out/"catalog").string(),catalog.str());
    save((out/"manifest.tsv").string(),manifest.str());
    cout<<"trials="<<discovery.tried<<" outside="<<discovery.outside<<" trivial="<<discovery.trivial
        <<" distinct="<<candidates.size()<<" verified="<<verified<<" ";
}

void reuse(const Bundle& b, const Path& library, const Path& out, Cost& cost) {
    const auto& q=b.problem;
    const auto all=sites(b);
    ifstream in(library/"manifest.tsv");
    string header;
    getline(in,header);
    require(header=="id\trules\tparameters\tsources","invalid manifest");
    filesystem::create_directories(out);
    size_t eligible=0, hits=0, attempted=0, comparisons=0;
    ostringstream report;
    string id,sources;
    size_t score,arity;
    while (in>>id>>score>>arity>>sources) {
        require(valid_name(id),"invalid candidate id");
        ++attempted;
        Proof p;
        try {
            cost.charge(attach(p,q,(library/(id+".module")).string(),Limits{}));
        } catch (const runtime_error& e) {
            if (!string_view(e.what()).starts_with("missing prerequisite ") &&
                !string_view(e.what()).starts_with("changed prerequisite ")) throw;
            continue;
        }
        ++eligible;
        require(p.defs.back().name==id,"wrong module");
        T pattern=p.defs.back().body;
        vector<string> slots;
        while (pattern->tag==Tag::lam) {
            slots.push_back(pattern->name);
            pattern=pattern->right;
        }
        require(arity==slots.size(),"wrong arity");
        for (const auto& site:all) {
            ++comparisons;
            Match m;
            for (const auto& s:slots) m.parameters[s]={};
            if (!m.run(pattern,site.term)) continue;
            vector<T> args;
            for (const auto& s:slots) if (m.parameters[s]) args.push_back(m.parameters[s]);
            if (args.size()!=arity) continue;
            p.term=replace_one(b.proof.term,site.term,apply_args(id,args));
            const auto verdict=cost.charge(check(q,p));
            if (verdict.status!=Status::accept || !same_proof(cost,q,b.proof.term,p.term,p.defs)) continue;
            const auto root=q.signature.size()+p.defs.size()-1;
            require(binary_search(verdict.used.begin(),verdict.used.end(),root),"dead import");
            ++hits;
            report<<id<<'\t'<<score<<'\t'<<arity<<'\t'<<verdict.steps<<'\n';
            save((out/(id+".bundle")).string(),encode(Bundle{q,p}));
            break;
        }
    }
    require(in.eof(),"unreadable catalog");
    save((out/"matches.tsv").string(),report.str());
    cout<<"attempted="<<attempted<<" eligible="<<eligible<<" comparisons="<<comparisons
        <<" matches="<<hits<<' ';
}
}

int main(int argc, char** argv) try {
    const auto start=chrono::steady_clock::now();
    if (argc<4) throw runtime_error("flatten IN OUT | extract FLAT DIR | reuse FLAT LIB DIR");
    string mode=argv[1];
    auto b=restore(argv[2]);
    Cost cost;
    verify(b, cost);
    if (mode=="flatten" && argc==4) flatten(b,argv[3],cost);
    else if (mode=="extract" && argc==4) extract(b,argv[3],cost);
    else if (mode=="reuse" && argc==5) reuse(b,argv[3],argv[4],cost);
    else throw runtime_error("invalid command");
    auto us=chrono::duration_cast<chrono::microseconds>(chrono::steady_clock::now()-start).count();
    cout<<mode<<" checks="<<cost.calls<<" rejected="<<cost.rejected<<" steps="<<cost.steps
        <<" elapsed_us="<<us<<'\n';
} catch (const ipse::record::Missing& e) {
    std::cerr<<"abort "<<e.what()<<'\n'; return 2;
} catch (const std::exception& e) {
    std::cerr<<"error "<<e.what()<<'\n'; return 1;
}
