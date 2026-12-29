#pragma once
#include "problem.hpp"

namespace residual {
inline const T half=c("Half"), neg=c("Neg");
inline bool unary(T x,T op) {
    return x->tag==Tag::app && same(x->left,op);
}
// All the symbolic simplifications below build ordinary, explicit proofs.
struct EqStep { T from, to, proof; };
inline EqStep refl(T a) { return {a,a,c("EqRefl")(a)}; }
inline EqStep reverse(EqStep e) { return {e.to,e.from,c("EqSym")(e.from,e.to,e.proof)}; }
inline EqStep congr(T op,EqStep e) {
    return {op(e.from),op(e.to),c("CongR")(op,e.from,e.to,e.proof)};
}
inline EqStep then(EqStep a,EqStep b) {
    if (!same(a.to,b.from)) throw std::logic_error("disconnected equality");
    if (same(a.from,a.to)) return b;
    if (same(b.from,b.to)) return a;
    return {a.from,b.to,c("EqTrans")(a.from,a.to,b.to,a.proof,b.proof)};
}
inline EqStep lift(T op,EqStep a,EqStep b) {
    auto out=refl(op(a.from,b.from));
    if (!same(a.from,a.to)) {
        T f=lam("z",R,op(v("z"),b.from));
        out={out.from,op(a.to,b.from),c("CongR")(f,a.from,a.to,a.proof)};
    }
    if (!same(b.from,b.to)) {
        T f=op(a.to);
        out=then(out,{out.to,op(a.to,b.to),c("CongR")(f,b.from,b.to,b.proof)});
    }
    return out;
}
inline EqStep comm(T a,T b) {
    return {add(a,b),add(b,a),c("PlusComm")(a,b)};
}
inline EqStep assoc(T a,T b,T d) {
    return {add(add(a,b),d),add(a,add(b,d)),c("PlusAssoc")(a,b,d)};
}
inline EqStep remove_zero(T x) {
    return {add(x,zero),x,c("AddZero")(x)};
}
inline string show(T t) {
    if (t->tag==Tag::var) return "#"+t->name.substr(1);
    if (same(t,zero)) return "0";
    if (unary(t,half)||unary(t,neg))
        return t->left->name+"("+show(t->right)+")";
    if (binary(t,dist)||binary(t,add)||binary(t,mx))
        return t->left->left->name+"("+show(lhs(t))+","+show(rhs(t))+")";
    throw record::Missing("unsupported operation in point or bound");
}

// Merge two sorted, right-associated sums using no implicit AC conversion.
inline EqStep merge_sum(T a,T b) {
    if (same(b,zero)) return remove_zero(a);
    if (same(a,zero)) return then(comm(a,b),remove_zero(b));
    if (binary(a,add)) {
        auto x=lhs(a),y=rhs(a);
        auto sub=merge_sum(y,b);
        return then(then(assoc(x,y,b),lift(add,refl(x),sub)),merge_sum(x,sub.to));
    }
    if (!binary(b,add)) return show(a)<=show(b) ? refl(add(a,b)) : comm(a,b);
    auto x=lhs(b),y=rhs(b);
    if (show(a)<=show(x)) return refl(add(a,b));
    auto swap=then(reverse(assoc(a,x,y)),lift(add,comm(a,x),refl(y)));
    return then(then(swap,assoc(x,a,y)),lift(add,refl(x),merge_sum(a,y)));
}
using Relations=std::map<std::pair<string,string>,EqStep>;
inline Relations closure(const Task& t) {
    Relations r;
    for (auto& h:t.dropped) {
        EqStep e{lhs(h.type),rhs(h.type),v(h.name)};
        r[{e.from->name,e.to->name}]=e;
        r[{e.to->name,e.from->name}]=reverse(e);
    }
    for (auto& [k,_k]:t.visible) for (auto& [i,_i]:t.visible) for (auto& [j,_j]:t.visible)
        if (i!=j && !r.contains({i,j}) && r.contains({i,k}) && r.contains({k,j}))
            r[{i,j}]=then(r.at({i,k}),r.at({k,j}));
    return r;
}
inline T nonneg(T x) {
    if (same(x,zero)) return c("LeRefl")(zero);
    if (binary(x,dist)) return c("DistanceNonneg")(lhs(x),rhs(x));
    if (binary(x,mx)) {
        if (auto a=nonneg(lhs(x)))
            return c("LeTrans")(zero,lhs(x),x,a,c("MaxLeft")(lhs(x),rhs(x)));
    }
    if (unary(x,half)) {
        if (auto a=nonneg(x->right)) {
            auto l=c("LeReplaceLeft")(zero,add(zero,zero),x->right,reverse(remove_zero(zero)).proof,a);
            auto r=c("EqSym")(add(x,x),x->right,c("AddHalves")(x->right));
            return c("CancelDoubleLe")(zero,x,c("LeReplaceRight")(add(zero,zero),x->right,add(x,x),r,l));
        }
    }
    if (binary(x,add)) {
        auto a=nonneg(lhs(x)), b=nonneg(rhs(x));
        if (a && b) return c("AddNonnegative")(lhs(x),rhs(x),a,b);
    }
    return {};
}
inline EqStep norm(T t,const Relations& equalities={}) {
    if (same(t,zero)) return refl(t);
    if (unary(t,half)) {
        auto e=congr(half,norm(t->right,equalities));
        if (!same(e.to,half(zero))) return e;
        auto x=e.to;
        auto a=then(EqStep{add(x,x),zero,c("AddHalves")(zero)},reverse(remove_zero(zero)));
        auto fwd=c("CancelDoubleLe")(x,zero,c("LeReplaceRight")(a.from,a.from,a.to,
                a.proof,c("LeRefl")(a.from)));
        auto bwd=nonneg(x);
        auto m=mx(x,zero);
        return then(e,then(reverse({m,x,c("MaxSelectLeft")(x,zero,bwd)}),
                           {m,zero,c("MaxSelectRight")(x,zero,fwd)}));
    }
    if (binary(t,dist)) {
        auto x=lhs(t),y=rhs(t);
        auto it=equalities.find({x->name,y->name});
        if (same(x,y) || (x->tag==Tag::var && y->tag==Tag::var && it!=equalities.end())) {
            auto step=same(x,y) ? refl(t) : lift(dist,it->second,refl(y));
            return then(step,{dist(y,y),zero,c("SelfDistance")(y)});
        }
        if (show(x)>show(y)) return {t,dist(y,x),c("DistanceSymmetry")(x,y)};
        return refl(t);
    }
    if (!binary(t,add) && !binary(t,mx)) throw record::Missing("unsupported metric term");
    auto e=lift(t->left->left,norm(lhs(t),equalities),norm(rhs(t),equalities));
    auto a=lhs(e.to),b=rhs(e.to);
    if (binary(t,add)) return then(e,merge_sum(a,b));
    if (same(a,b)) return then(e,{e.to,a,c("MaxSelectLeft")(a,b,c("LeRefl")(a))});
    if (same(b,zero) && nonneg(a)) return then(e,{e.to,a,c("MaxSelectLeft")(a,b,nonneg(a))});
    if (same(a,zero) && nonneg(b)) return then(e,{e.to,b,c("MaxSelectRight")(a,b,nonneg(b))});
    return e;
}
inline void summands(T t,vector<T>& terms) {
    if (binary(t,add)) { summands(lhs(t),terms); summands(rhs(t),terms); }
    else if (!same(t,zero)) terms.push_back(t);
}
}
