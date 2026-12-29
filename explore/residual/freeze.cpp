// Set the question before search, using the public ordered metric laws.
// No proof search and no access to the searcher's hypotheses or code.
#include "problem.hpp"
#include <iostream>

namespace {
using namespace residual;
void extend(Problem& q) {
    const auto x=v("x"), y=v("y"), z=v("z");
    const Bindings two{{"x",R},{"y",R}}, three{{"x",R},{"y",R},{"z",R}};
    q.signature.insert(q.signature.end(),{
        assume("PlusComm",wrap(two,eq(add(x,y),add(y,x)))),
        assume("PlusAssoc",wrap(three,eq(add(add(x,y),z),add(x,add(y,z))))),
        assume("CancelLeft",wrap(three,arrow(le(add(x,y),add(x,z)),le(y,z)))),
        assume("SelfDistance",pi("x",R,eq(dist(x,x),zero))),
        assume("DistanceNonneg",wrap(two,le(zero,dist(x,y)))),
        assume("MaxSelectLeft",wrap(two,arrow(le(y,x),eq(mx(x,y),x)))),
        assume("MaxSelectRight",wrap(two,arrow(le(x,y),eq(mx(x,y),y))))
    });
}
}

int main(int argc,char** argv) try {
    using namespace residual;
    if (argc!=4) throw std::runtime_error("freeze OLD.question {base|metric|restore|MODULE} OUTPUT");
    auto q=record::question(argv[1]);
    string mode=argv[2];
    if (mode=="base" || mode=="metric" || mode=="restore") {
        const Task task(q);
        if (mode!="base") extend(q);
        if (mode!="restore") {
            q.signature.push_back({"Receipt",type()});
            q.goal=task.goal();
        }
        record::save(argv[3],record::encode(q));
    } else {
        Proof p;
        record::attach(p,q,mode,Limits{});
        auto root=p.defs.back();
        p.defs.pop_back();
        p.term=root.body;
        q.goal=root.type;
        if (check(q,p).status!=Status::accept) throw std::runtime_error("invalid original lemma");
        record::save(string(argv[3])+".question",record::encode(q));
        record::save(string(argv[3])+".bundle",record::encode(record::Bundle{q,p}));
    }
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n'; return 1;
}
