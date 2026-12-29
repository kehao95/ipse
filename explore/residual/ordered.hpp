#pragma once
#include "equations.hpp"

namespace residual {
namespace ordered {
inline const T mag=c("Abs");
inline T left(EqStep e,T b,T proof) {
    return c("LeReplaceLeft")(e.from,e.to,b,e.proof,proof);
}
inline T right(T a,EqStep e,T proof) {
    return c("LeReplaceRight")(a,e.from,e.to,e.proof,proof);
}
inline T twice(T a,T b,T proof) {
    return c("AddLe")(a,a,b,b,proof,proof);
}
inline EqStep inverse(T x) {
    return {add(x,neg(x)),zero,c("AddInverse")(x)};
}
inline EqStep at_zero(T x) {
    auto e=then(lift(add,refl(x),{neg(zero),zero,c("NegZero")}),remove_zero(x));
    return {dist(x,zero),mag(x),c("CongR")(mag,e.from,e.to,e.proof)};
}

inline void derive(Proof& p) {
    const auto x=v("x"),y=v("y"), ax=mag(x);
    auto lemma=[&](string name,const Bindings& vars,T result,T body) {
        p.defs.push_back({name,wrap(vars,result),wrap(vars,body,Tag::lam)});
    };
    const Bindings one{{"x",R}};
    // If both comparisons hold, both arguments equal their maximum.
    auto maximum=mx(x,y);
    lemma("AntiSym",{{"x",R},{"y",R},{"xy",le(x,y)},{"yx",le(y,x)}},eq(x,y),
          then(reverse({maximum,x,c("MaxSelectLeft")(x,y,v("yx"))}),
               {maximum,y,c("MaxSelectRight")(x,y,v("xy"))}).proof);

    // m = x + (-x) is self-negative and |m|=0. AbsBound gives |m| <= m.
    auto m=add(x,neg(x));
    auto fixed=then(then({neg(m),add(neg(x),neg(neg(x))),c("NegAdd")(x,neg(x))},
                         lift(add,refl(neg(x)),{neg(neg(x)),x,c("NegNeg")(x)})),
                    comm(neg(x),x));
    auto mm=c("LeRefl")(m);
    auto bound=c("AbsBound")(m,m,left(reverse(fixed),m,mm),mm);
    EqStep self{mag(m),zero,c("SelfDistance")(x)};
    auto positive=left(self,m,bound);
    lemma("AddInverse",one,eq(m,zero),
          then(reverse({mag(m),m,c("AbsNonnegative")(m,positive)}),self).proof);

    // For u=max(x,0), the triangle through x gives u <= (u-x) + |x|.
    auto u=mx(x,zero), gap=add(u,neg(x));
    auto gap_pos=left(inverse(x),gap,c("AddLe")(x,neg(x),u,neg(x),
                      c("MaxLeft")(x,zero),c("LeRefl")(neg(x))));
    auto total=then(at_zero(u),{mag(u),u,c("AbsNonnegative")(u,c("MaxRight")(x,zero))});
    auto legs=lift(add,{mag(gap),gap,c("AbsNonnegative")(gap,gap_pos)},at_zero(x));
    auto back=then(assoc(u,neg(x),x),lift(add,refl(u),then(comm(neg(x),x),inverse(x))));
    auto rewrite=then(total,reverse(then(back,remove_zero(u))));
    auto tri=left(rewrite,legs.from,c("DistanceTriangle")(u,x,zero));
    lemma("AbsUpper",one,le(x,ax),c("CancelLeft")(gap,x,ax,right(rewrite.to,legs,tri)));

    // Apply the same bound to -x, add x, then cancel |x|.
    auto upper=right(neg(x),{mag(neg(x)),ax,c("AbsNeg")(x)},c("AbsUpper")(neg(x)));
    auto shift=c("AddLe")(x,neg(x),x,ax,c("LeRefl")(x),upper);
    auto align=left(then(inverse(x),reverse(inverse(ax))),add(x,ax),shift);
    lemma("AbsLower",one,le(neg(ax),x),
          c("CancelLeft")(ax,neg(ax),x,right(add(ax,neg(ax)),comm(x,ax),align)));

    // Bound |2x| above by 2|x| and bound |x| above by half of |2x|.
    auto xx=add(x,x), aa=add(ax,ax), b=mag(xx), h=half(b);
    auto lo=twice(neg(ax),x,c("AbsLower")(x)), hi=twice(x,ax,c("AbsUpper")(x));
    auto fwd=c("AbsBound")(xx,aa,left(reverse({neg(aa),add(neg(ax),neg(ax)),
                                                c("NegAdd")(ax,ax)}),xx,lo),hi);
    EqStep halves{add(h,h),b,c("AddHalves")(b)};
    auto split=then(EqStep{neg(b),neg(halves.from),c("CongR")(neg,b,halves.from,reverse(halves).proof)},
                    {neg(halves.from),add(neg(h),neg(h)),c("NegAdd")(h,h)});
    auto below=c("CancelDoubleLe")(neg(h),x,left(split,xx,c("AbsLower")(xx)));
    auto above=c("CancelDoubleLe")(x,h,right(xx,reverse(halves),c("AbsUpper")(xx)));
    auto rev=right(aa,halves,twice(ax,h,c("AbsBound")(x,h,below,above)));
    lemma("AbsDouble",one,eq(b,aa),c("AntiSym")(b,aa,fwd,rev));

    // Triangle inequality for a sum, by taking (x,0,-y).
    auto result=mag(add(x,y)), legs_xy=add(ax,mag(y));
    auto l=congr(mag,lift(add,refl(x),{neg(neg(y)),y,c("NegNeg")(y)}));
    auto ry=then({dist(zero,neg(y)),dist(neg(y),zero),c("DistanceSymmetry")(zero,neg(y))},
                 then(at_zero(neg(y)),{mag(neg(y)),mag(y),c("AbsNeg")(y)}));
    auto t=left(l,add(dist(x,zero),dist(zero,neg(y))),c("DistanceTriangle")(x,zero,neg(y)));
    lemma("AbsSum",{{"x",R},{"y",R}},le(result,legs_xy),
          right(result,lift(add,at_zero(x),ry),t));

    // Equality at the endpoints forces equality at the intervening sum.
    auto r=v("r"), lim=add(ax,r), outer=mag(add(x,add(x,y)));
    auto high=right(result,lift(add,refl(ax),{mag(y),r,v("inner")}),c("AbsSum")(x,y));
    auto low=left({outer,add(ax,lim),v("outer")},add(ax,result),c("AbsSum")(x,add(x,y)));
    lemma("AbsBetween",{{"x",R},{"y",R},{"r",R},{"inner",eq(mag(y),r)},
                        {"outer",eq(outer,add(ax,lim))}},eq(lim,result),
          c("AntiSym")(lim,result,c("CancelLeft")(ax,lim,result,low),high));

    // x+(x+(y+y)) = (x+y)+(x+y).
    auto reorder=then(reverse(assoc(x,y,y)),lift(add,comm(x,y),refl(y)));
    reorder=then(reorder,assoc(y,x,y));
    auto group=then(lift(add,refl(x),reorder),reverse(assoc(x,y,add(x,y))));
    lemma("PairSum",{{"x",R},{"y",R}},eq(group.from,group.to),group.proof);
}

inline T repeat(T x,unsigned n) {
    if (!n) throw std::invalid_argument("positive multiplicity required");
    if (n==1) return x;
    if (n%2) return add(x,repeat(x,n-1));
    auto a=repeat(x,n/2);
    return add(a,a);
}
inline EqStep doubled(EqStep e) {
    return {add(e.from,e.from),add(e.to,e.to),
            c("CongR")(lam("d",R,add(v("d"),v("d"))),e.from,e.to,e.proof)};
}
inline EqStep prepend(T x,unsigned n) {
    auto sum=add(x,repeat(x,n));
    if (n==1 || !(n%2)) return refl(sum);
    auto y=repeat(x,n/2), pair=add(x,y);
    return then({sum,add(pair,pair),c("PairSum")(x,y)},doubled(prepend(x,n/2)));
}
inline EqStep repeat_magnitude(T x,unsigned n) {
    if (!n) throw std::invalid_argument("positive multiplicity required");
    if (n==1) return refl(mag(x));
    auto even=[&](unsigned k) {
        auto e=repeat_magnitude(x,k);
        auto y=repeat(x,k);
        return then(doubled(e),reverse({mag(add(y,y)),add(mag(y),mag(y)),c("AbsDouble")(y)}));
    };
    if (!(n%2)) return even(n/2);
    auto inner=reverse(even(n/2));
    auto outer=then(congr(mag,prepend(x,n)),reverse(even(n/2+1)));
    outer=then(outer,reverse(prepend(mag(x),n)));
    return {repeat(mag(x),n),mag(repeat(x,n)),
            c("AbsBetween")(x,repeat(x,n-1),inner.to,inner.proof,outer.proof)};
}
} // namespace ordered

inline void ordered_lemmas(Proof& p) { ordered::derive(p); }
} // namespace residual
