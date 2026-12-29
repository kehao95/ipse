#pragma once
#include "ordered.hpp"
#include <optional>

// All calculations here produce evidence in the caller's *original*
// signature. A failed normal form only rules out this proof attempt.
namespace residual::dyadic {
inline T twice(T t) { return add(t,t); }
inline T times(T t,unsigned n) {
    while (n--) t=twice(t);
    return t;
}
inline unsigned depth(T t) {
    if (t->tag!=Tag::app) return 0;
    return unsigned(unary(t,half))+std::max(depth(t->left),depth(t->right));
}
using ordered::doubled;

// Distribute only as far as a sum or a division requires. In particular
// a maximum remains a single choice at each copy.
inline EqStep distribute(T a,T b,unsigned n) {
    auto e=refl(add(a,b));
    while (n--) {
        auto group=reverse({add(a,add(a,twice(b))),twice(add(a,b)),c("PairSum")(a,b)});
        e=then(doubled(e),then(group,reverse(assoc(a,a,twice(b)))));
        a=twice(a); b=twice(b);
    }
    return e;
}
// Factor a proof that treats large operands opaquely through fresh
// parameters. Such a step only passes if the general proof also checks.
inline EqStep split(T a,T b,unsigned n) {
    if (!n) return refl(add(a,b));
    auto e=distribute(v("u"),v("w"),n);
    return {times(add(a,b),n),add(times(a,n),times(b,n)),
            lam({{"u",R},{"w",R}},e.proof)(a,b)};
}
inline EqStep scale(T t,unsigned n) {
    if (!n || !depth(t)) return refl(times(t,n));
    if (unary(t,half)) {
        EqStep e{twice(t),t->right,c("AddHalves")(t->right)};
        for (unsigned i=1;i<n;++i) e=doubled(e);
        return then(e,scale(t->right,n-1));
    }
    if (unary(t,neg)) {
        auto a=t->right;
        auto e=refl(t);
        for (unsigned i=0;i<n;++i) {
            auto permute=reverse({neg(twice(a)),twice(neg(a)),c("NegAdd")(a,a)});
            e=then(doubled(e),permute);
            a=twice(a);
        }
        return then(e,congr(neg,scale(t->right,n)));
    }
    if (!binary(t,add)) return refl(times(t,n));
    auto a=lhs(t),b=rhs(t);
    return then(split(a,b,n),lift(add,scale(a,n),scale(b,n)));
}
inline T unscale(T x,T y,unsigned n,T lexy) {
    while (n) {
        --n;
        lexy=c("CancelDoubleLe")(times(x,n),times(y,n),lexy);
    }
    return lexy;
}
inline EqStep restore(T x,T y,unsigned n,EqStep scaled) {
    if (!same(times(x,n),scaled.from)||!same(times(y,n),scaled.to))
        throw std::logic_error("unequal scales");
    if (!n) return scaled;
    auto a=scaled.from,b=scaled.to;
    // Share the proof of the scaled equality across both directions.
    auto f=c("LeReplaceRight")(a,a,b,v("scaleEq"),c("LeRefl")(a));
    auto r=c("LeReplaceLeft")(a,b,a,v("scaleEq"),c("LeRefl")(a));
    auto cancel=c("AntiSym")(x,y,unscale(x,y,n,f),unscale(y,x,n,r));
    return {x,y,lam("scaleEq",eq(a,b),cancel)(scaled.proof)};
}

// A linear expression is sorted as a signed sum. Cancel inverse pairs by
// reordering the sum and using a proved additive inverse, not arithmetic in
// the verifier. The remaining coefficients can be read off as multiplicities.
inline EqStep sort_sum(T x) {
    if (!binary(x,add)) return refl(x);
    auto a=sort_sum(lhs(x)),b=sort_sum(rhs(x));
    return then(lift(add,a,b),merge_sum(a.to,b.to));
}
inline EqStep permutation(T from,T to) {
    if (same(from,to)) return refl(from);
    vector<T> atoms;
    Bindings slots;
    auto abstract=[&](auto& self,T t)->T {
        if (binary(t,add)) {
            auto left=self(self,lhs(t));
            return add(left,self(self,rhs(t)));
        }
        if (same(t,zero)) return t;
        for (size_t i=0;i<atoms.size();++i) if (same(atoms[i],t)) return v(slots[i].name);
        slots.push_back({"s"+std::to_string(atoms.size()),R});
        atoms.push_back(t);
        return v(slots.back().name);
    };
    auto a=abstract(abstract,from);
    auto b=abstract(abstract,to);
    auto e=then(sort_sum(a),reverse(sort_sum(b)));
    auto p=wrap(slots,e.proof,Tag::lam);
    for (auto& x:atoms) p=p(x);
    return {from,to,p};
}
inline EqStep combine(T a,T b) {
    if (same(a,zero)||same(b,zero)) return merge_sum(a,b);
    if (binary(a,add)) {
        auto x=lhs(a),y=rhs(a);
        auto joined=combine(y,b);
        return then(then(assoc(x,y,b),lift(add,refl(x),joined)),combine(x,joined.to));
    }
    auto x=binary(b,add)?lhs(b):b;
    auto base=[](T t){return unary(t,neg)?t->right:t;};
    if (same(base(a),base(x)) && !same(a,x)) {
        auto inv=ordered::inverse(base(a));
        if (unary(a,neg)) inv=then(comm(a,x),inv);
        if (!binary(b,add)) return inv;
        auto y=rhs(b);
        return then(then(reverse(assoc(a,x,y)),lift(add,inv,refl(y))),merge_sum(zero,y));
    }
    if (show(base(a))<=show(base(x))) return refl(add(a,b));
    if (!binary(b,add)) return comm(a,b);
    auto y=rhs(b);
    auto swap=then(reverse(assoc(a,x,y)),lift(add,comm(a,x),refl(y)));
    return then(then(swap,assoc(x,a,y)),lift(add,refl(x),combine(a,y)));
}
inline EqStep signed_sum(T x) {
    if (binary(x,add)) {
        auto a=signed_sum(lhs(x)),b=signed_sum(rhs(x));
        auto original=same(a.from,b.from)?doubled(a):lift(add,a,b);
        return then(original,combine(a.to,b.to));
    }
    if (!unary(x,neg)) return refl(x);
    auto y=x->right;
    if (same(y,zero)) return {x,zero,c("NegZero")};
    if (unary(y,neg)) return then({x,y->right,c("NegNeg")(y->right)},signed_sum(y->right));
    if (!binary(y,add)) return refl(x);
    auto a=lhs(y),b=rhs(y);
    return then({x,add(neg(a),neg(b)),c("NegAdd")(a,b)},signed_sum(add(neg(a),neg(b))));
}
// 2^n |x| = |2^n x|. AbsDouble is a derived lemma, checked with the proof.
inline EqStep magnitude(T x,unsigned n) {
    auto f=ordered::mag;
    auto e=refl(f(x));
    while (n--) {
        e=then(doubled(e),reverse({f(twice(x)),twice(f(x)),c("AbsDouble")(x)}));
        x=twice(x);
    }
    return e;
}

// Recognize an absolute linear form if its reduced coefficients are equal
// opposite multiplicities. Other forms are left for other methods.
inline std::optional<EqStep> distance(T t,unsigned n) {
    if (lhs(t)->tag==Tag::var && rhs(t)->tag==Tag::var) return norm(times(t,n));
    auto x=add(lhs(t),neg(rhs(t)));
    auto s=scale(x,n);
    auto linear=then(s,signed_sum(s.to));
    auto e=then(magnitude(x,n),congr(ordered::mag,linear));
    e.from=times(t,n); // Dist is definitionally Abs(Add ... (Neg ...)).
    if (same(linear.to,zero))
        return then(e,{e.to,zero,c("AbsNonnegative")(zero,c("LeRefl")(zero))});
    vector<T> atoms;
    summands(linear.to,atoms);
    T pos,minus;
    unsigned count=0;
    for (auto a:atoms) {
        bool negative=unary(a,neg);
        if (negative) a=a->right;
        if (a->tag!=Tag::var) return {};
        T& slot=negative?minus:pos;
        if (slot && !same(a,slot)) return {};
        slot=a;
        if (!negative) ++count;
    }
    if (!pos||!minus||count*2!=atoms.size()||count>10) return {};
    auto base=add(pos,neg(minus));
    auto canonical=then(ordered::repeat_magnitude(base,count),
                        congr(ordered::mag,signed_sum(ordered::repeat(base,count))));
    auto result=then(e,reverse(canonical));
    result.to=ordered::repeat(dist(pos,minus),count);
    return then(result,norm(result.to));
}

// Interchange repetitions by induction, without sorting the full product.
inline EqStep interchange(T x,unsigned k,unsigned n) {
    if (!n||k==1) return refl(times(ordered::repeat(x,k),n));
    if (!(k%2)) return doubled(interchange(x,k/2,n));
    return then(split(x,ordered::repeat(x,k-1),n),
                lift(add,refl(times(x,n)),interchange(x,k-1,n)));
}

// Normalize a prospective attained value at a common scale. Select a
// branch only if the comparison has a proof for every visible input.
inline std::optional<EqStep> sample(T t,unsigned n) {
    if (same(t,zero)) return norm(times(t,n));
    if (binary(t,dist)) return distance(t,n);
    if (unary(t,half) && n) {
        EqStep e{twice(t),t->right,c("AddHalves")(t->right)};
        for (unsigned i=1;i<n;++i) e=doubled(e);
        if (auto r=sample(t->right,n-1)) return then(e,*r);
        return {};
    }
    if (!binary(t,add)&&!binary(t,mx)) return {};
    auto x=lhs(t),y=rhs(t);
    if (binary(t,add)) {
        vector<T> atoms;
        summands(t,atoms);
        if (!atoms.empty() && atoms.size()<=10 &&
            std::all_of(atoms.begin(),atoms.end(),[&](T a){return same(a,atoms[0]);})) {
            auto a=sample(atoms[0],n);
            if (!a) return {};
            T z=v("arg"),many=ordered::repeat(z,atoms.size());
            auto exchange=interchange(z,atoms.size(),n);
            auto repeated=ordered::repeat(atoms[0],atoms.size());
            auto first=permutation(times(t,n),times(repeated,n));
            EqStep inter{first.to,ordered::repeat(a->from,atoms.size()),lam("arg",R,exchange.proof)(atoms[0])};
            EqStep step{inter.to,ordered::repeat(a->to,atoms.size()),congr(lam("arg",R,many),*a).proof};
            auto sorted=sort_sum(step.to).to;
            return then(then(first,inter),then(step,permutation(step.to,sorted)));
        }
    }
    auto a=sample(x,n),b=sample(y,n);
    if (!a||!b) return {};
    if (binary(t,add)) {
        auto pair=lift(add,*a,*b);
        return then(split(x,y,n),then(pair,permutation(pair.to,merge_sum(a->to,b->to).to)));
    }
    if (!n) {
        auto e=lift(mx,*a,*b);
        return then(e,norm(e.to));
    }
    if (same(a->to,b->to)) {
        // Reuse the common normalized result through an abstract variable.
        auto u=v("u"),w=v("w"),z=v("z"),su=times(u,n),sw=times(w,n);
        auto cmp=ordered::left({z,sw,c("EqSym")(sw,z,v("b"))},z,c("LeRefl")(z));
        cmp=ordered::right(sw,{z,su,c("EqSym")(su,z,v("a"))},cmp);
        EqStep selected{mx(u,w),u,c("MaxSelectLeft")(u,w,unscale(w,u,n,cmp))};
        for (unsigned i=0;i<n;++i) selected=doubled(selected);
        auto body=then(selected,{su,z,v("a")});
        auto proof=lam({{"u",R},{"w",R},{"z",R},{"a",eq(su,z)},{"b",eq(sw,z)}},body.proof);
        return EqStep{times(t,n),a->to,proof(x,y,a->to,a->proof,b->proof)};
    }
    auto cmp=[&](const EqStep& l,const EqStep& r) -> T {
        T p;
        if (same(l.to,r.to)) p=c("LeRefl")(r.to);
        else if (same(l.to,zero)) p=nonneg(r.to);
        if (!p) return {};
        return ordered::right(l.from,reverse(r),ordered::left(reverse(l),r.to,p));
    };
    auto select=[&](T hi,T lo,EqStep big,EqStep small,T rule) -> std::optional<EqStep> {
        auto actual=big.proof;
        big.proof=v("selected");
        auto p=cmp(small,big);
        if (!p) return {};
        EqStep choose{t,hi,rule(x,y,unscale(lo,hi,n,p))};
        for (unsigned i=0;i<n;++i) choose=doubled(choose);
        auto e=then(choose,big);
        e.proof=lam("selected",eq(big.from,big.to),e.proof)(actual);
        return e;
    };
    if (auto e=select(x,y,*a,*b,c("MaxSelectLeft"))) return e;
    return select(y,x,*b,*a,c("MaxSelectRight"));
}
} // namespace residual::dyadic
