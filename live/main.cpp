// The workspace is an untrusted client. No database is linked to ipse replay.
#include "search.hpp"
#include "theory.hpp"
#include "record.hpp"

#include <charconv>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {
using namespace ipse::live;
using std::string;
int usage() {
    std::cerr <<
        "ipse-live add DB NAME QUESTION [--defer a,b] [--compact]\n"
        "ipse-live distill DB NAME... | distill DB --files QUESTION BUNDLE QUESTION BUNDLE ...\n"
        "ipse-live theory DB [ID [NEW_DIRECTORY]] | use DB ID DEST\n"
        "ipse-live link DB SOURCE DEST [instances|after-root|live] | refine DB NAME\n"
        "ipse-live withdraw DB OLD NEW GIVEN,...\n"
        "ipse-live oppose DB OWNER EMPTY\n"
        "ipse-live candidate DB OWNER LABEL QUESTION EMPTY [--search-exclusion]\n"
        "ipse-live exclusion DB OWNER LABEL QUESTION PROOF\n"
        "ipse-live run DB [--grow] [--distill] [--compose] [--directed] [--steps N] [--workers N] [--ms N] [--bytes N] [--until NAME]\n"
        "ipse-live proof DB NAME QUESTION PROOF [--avoid a,b]\n"
        "ipse-live frontier DB NAME FILE\n"
        "ipse-live save-methods DB NAME FILE | load-methods DB NAME FILE\n"
        "ipse-live show DB [--trace] | backup DB DEST\n"
        "ipse-live lean-put DB SOURCE FILE | lean-read DB AFTER EXCLUDE\n"
        "ipse-live lean-save DB SOURCE FILE | lean-load DB SOURCE\n";
    return 2;
}
long long number(std::string_view s) {
    long long n = 0;
    auto last = s.data()+s.size();
    auto result = std::from_chars(s.data(),last,n);
    if (result.ec != std::errc{} || result.ptr != last || n < 0)
        throw std::runtime_error("invalid nonnegative integer");
    return n;
}
int invoke(int n, char** a) {
    if (n < 3) return usage();
    const string cmd = a[1];
    if (cmd=="lean-load" && n==4) {
        Store db(a[2]);
        const auto payload=db.lean_load(a[3]);
        if (!payload.empty()) std::cout<<payload<<'\n';
        return 0;
    }
    if ((cmd == "lean-put" || cmd=="lean-save") && n == 5) {
        std::ifstream input(a[4]);
        string payload;
        if (!std::getline(input,payload) || input.peek()!=EOF || payload.empty())
            throw std::runtime_error("expected one Lean record");
        Store db(a[2]);
        if (cmd=="lean-put") db.lean_put(a[3],payload);
        else db.lean_save(a[3],payload);
        return 0;
    }
    if (cmd == "lean-read" && n == 5) {
        Store db(a[2]);
        std::cout << db.lean_read(number(a[3]),a[4]);
        return 0;
    }
    if (cmd == "add" && n >= 5) {
        string defer;
        bool compact = false;
        for (int i=5;i<n;++i) {
            const string arg = a[i];
            if (arg == "--compact") compact = true;
            else if (arg == "--defer" && i+1<n) defer = a[++i];
            else return usage();
        }
        Store db(a[2]);
        db.acquire();
        init(db);
        add(db,a[3],a[4],defer,compact);
        return 0;
    }
    if (cmd=="distill" && n>=4) {
        const bool files=string(a[3])=="--files";
        Store db(a[2],files);
        db.acquire();
        if (files) init(db);
        return distill(db,std::vector<string>(a+3,a+n));
    }
    Store db(a[2],false);
    if (cmd=="theory" && n<=5)
        return theory(db,n>=4?std::to_string(number(a[3])):"",n==5?a[4]:"");
    if (cmd=="use" && n==5) {
        db.acquire();
        use(db,std::to_string(number(a[3])),a[4]);
        return 0;
    }
    if (cmd == "backup" && n==4) db.backup(a[3]);
    else if (cmd=="oppose" && n==5) {
        db.acquire();
        oppose(db,a[3],a[4]);
    }
    else if (cmd=="frontier" && n==5) {
        db.acquire();
        frontier(db,a[3],a[4]);
    }
    else if ((cmd=="save-methods" || cmd=="load-methods") && n==5) {
        db.acquire();
        methods(db,a[3],a[4],cmd=="load-methods");
    }
    else if (cmd == "show" && (n==3 || (n==4 && string(a[3])=="--trace"))) show(db,n==4);
    else if (cmd == "proof" && (n==6 || (n==8 && string(a[6])=="--avoid")))
        return deliver(db,a[3],a[4],a[5],n==8 ? a[7] : "");
    else if (cmd == "candidate" && (n==7 || (n==8 && string(a[7])=="--search-exclusion"))) {
        db.acquire();
        candidate(db,a[3],a[4],a[5],a[6],n==8);
    } else if (cmd == "exclusion" && n==7) {
        return deliver_exclusion(db,a[3],a[4],a[5],a[6]);
    } else if (cmd == "link" && (n==5 || n==6)) {
        db.acquire();
        link(db,a[3],a[4],n==6?a[5]:"live");
    } else if (cmd == "refine" && n==4) {
        db.acquire();
        refine(db,a[3]);
    } else if (cmd=="withdraw" && n==6) {
        db.acquire();
        withdraw(db,a[3],a[4],a[5]);
    } else if (cmd=="run") {
        Budget b;
        for (int i=3;i<n;++i) {
            const string flag=a[i];
            if (flag=="--grow") { b.grow=true; continue; }
            if (flag=="--distill") { b.distill=true; continue; }
            if (flag=="--compose") { b.compose=true; continue; }
            if (flag=="--directed") { b.directed=true; continue; }
            if (i+1>=n) return usage();
            if (flag == "--steps") b.steps=number(a[i+1]);
            else if (flag == "--ms") b.ms=number(a[i+1]);
            else if (flag == "--bytes") b.bytes=number(a[i+1]);
            else if (flag == "--until") b.until=a[i+1];
            else if (flag == "--workers") {
                auto count=number(a[i+1]);
                if (count<1 || count>128) return usage();
                b.workers=static_cast<unsigned>(count);
            } else return usage();
            ++i;
        }
        db.acquire();
        return run(db,b);
    } else return usage();
    return 0;
}
}
int main(int argc,char** argv) try {
    return invoke(argc,argv);
} catch (const ipse::record::Missing& e) {
    std::cerr << "unresolved " << e.what() << '\n';
    return 2;
} catch (const std::exception& e) {
    std::cerr << "error " << e.what() << '\n';
    return 1;
}
