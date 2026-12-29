#pragma once
#include "record.hpp"
#include <algorithm>
#include <map>
#include <set>

namespace residual {
using namespace horos;
using std::string;
using std::vector;
using Bindings = vector<Binding>;
using Env = std::map<string,T>;
inline const T R=c("Real"), zero=c("Zero"), dist=c("Dist"), add=c("Add"),
               mx=c("Max"), eq=c("EqR"), le=c("Le");
inline bool same(T a,T b) {
    if (a.node==b.node) return true;
    return a && b && a->tag==b->tag && a->name==b->name &&
           same(a->left,b->left) && same(a->right,b->right);
}
inline bool binary(T t,T op) {
    return t->tag==Tag::app && t->left->tag==Tag::app && same(t->left->left,op);
}
inline T lhs(T t) { return t->left->right; }
inline T rhs(T t) { return t->right; }
inline T sub(T t,const Env& env) {
    if (t->tag==Tag::var) return env.contains(t->name) ? env.at(t->name) : t;
    if (t->tag==Tag::app) return app(sub(t->left,env),sub(t->right,env));
    if (t->tag!=Tag::con) throw std::runtime_error("expected first-order expression");
    return t;
}
inline T wrap(const Bindings& xs,T body,Tag k=Tag::pi) {
    for (auto i=xs.rbegin();i!=xs.rend();++i) body=make(k,i->name,i->type,body);
    return body;
}
inline T specialize(T t,const Bindings& xs,const Env& env={}) {
    for (auto& x:xs) t=t(env.contains(x.name) ? env.at(x.name) : v(x.name));
    return t;
}

// Withdraw the equality premises. Their variables are the only coordinates
// visible to a uniform repair and to a witness for each hidden coordinate.
struct Task {
    Bindings points, visible, hidden, dropped;
    T original, left, budget;
    explicit Task(const Problem& q): original(q.goal) {
        if (!q.context.empty()) throw std::runtime_error("expected closed theorem");
        auto t=original;
        std::set<string> names,anchors;
        for (;t->tag==Tag::pi;t=t->right) {
            auto d=t->left;
            if (dropped.empty() && same(d,R)) {
                points.push_back({t->name,d});
                names.insert(t->name);
            } else {
                if (!binary(d,eq)) throw std::runtime_error("only equality withdrawal supported");
                for (auto x:{lhs(d),rhs(d)}) {
                    if (x->tag!=Tag::var || !names.contains(x->name))
                        throw std::runtime_error("expected equality of bound points");
                    anchors.insert(x->name);
                }
                dropped.push_back({t->name,d});
            }
        }
        if (!binary(t,le) || anchors.empty()) throw std::runtime_error("expected an ordered bound");
        left=lhs(t); budget=rhs(t);
        for (auto& x:points) (anchors.contains(x.name)?visible:hidden).push_back(x);
    }
    T upper(T r) const { return wrap(points,le(left,add(budget,r))); }
    T tight(T r,const Env& w) const { return wrap(visible,eq(sub(left,w),add(sub(budget,w),r))); }
    T positive(T r) const { return wrap(visible,le(zero,r)); }
    T vanishes(T r) const { return wrap(visible,wrap(dropped,eq(r,zero))); }
    T least(T r) const {
        auto other=wrap(hidden,le(left,add(budget,v("s"))));
        return wrap(visible,pi("s",R,arrow(other,le(r,v("s")))));
    }
    // A fresh result type and one continuation encode the joint obligation.
    // The unknowns are bound before all checks. No proposed formula or
    // witness occurs in this question.
    T goal() const {
        auto fn=wrap(visible,R);
        Bindings args{{"F",fn}};
        const auto r=specialize(v("F"),visible);
        Env w;
        for (auto& x:hidden) {
            auto name="w"+x.name;
            args.push_back({name,fn});
            w[x.name]=specialize(v(name),visible);
        }
        args.push_back({"upper",upper(r)});
        args.push_back({"attained",tight(r,w)});
        args.push_back({"least",least(r)});
        args.push_back({"nonnegative",positive(r)});
        args.push_back({"vanishes",vanishes(r)});
        args.push_back({"restore",arrow(upper(r),original)});
        auto receipt=c("Receipt");
        return arrow(wrap(args,receipt),receipt);
    }
};
}
