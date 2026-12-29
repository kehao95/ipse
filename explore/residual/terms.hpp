#pragma once
#include "equations.hpp"

namespace residual {
// The method supports the additive fragment with dyadic coefficients.
// Constructors must also be present at the requested type in the input.
// Quotienting linear expressions is a search heuristic only. Every use of
// the selected syntax in a successful answer requires an explicit proof.
struct Terms {
    static constexpr unsigned limit=5;
    using Key=vector<int>;
    struct Term { T expr; Key key; };
    vector<vector<Term>> layers;
    std::set<Key> seen;
    vector<vector<T>> ops{3};
    vector<T> reusable;
    // An observed scalar subexpression is available as a point in Real
    // only if it uses no hidden variable. No rewriting or interpolation.
    bool collect(T x,const std::set<string>& names) {
        if (x->tag==Tag::var) return names.contains(x->name);
        if (x->tag==Tag::con) return true;
        if (x->tag!=Tag::app) return false;
        auto l=collect(x->left,names),r=collect(x->right,names);
        if (l && r && (binary(x,dist)||binary(x,mx)) &&
            std::none_of(reusable.begin(),reusable.end(),[&](T y){return same(x,y);}))
            reusable.push_back(x);
        return l && r;
    }
    void offer(T t,Key k) {
        if (!seen.insert(k).second) return;
        if (seen.size()>4096) throw record::Missing("constructor budget");
        layers.back().push_back({t,std::move(k)});
    }
    Terms(const Problem& q,const Task& t,const string& omit) {
        auto& visible=t.visible;
        std::set<string> names;
        for (auto& x:visible) names.insert(x.name);
        if (omit!="reuse") { collect(t.left,names); collect(t.budget,names); }
        layers.emplace_back();
        for (size_t i=0;i<visible.size();++i) {
            Key k(visible.size()+reusable.size());
            k[i]=1<<limit;
            offer(v(visible[i].name),k);
        }
        for (const auto& d:q.signature) {
            if (d.name==omit) continue;
            auto t=d.type,op=c(d.name);
            unsigned arity=0;
            while (t->tag==Tag::pi && same(t->left,R)) { ++arity; t=t->right; }
            if (!same(t,R)) continue;
            if ((arity==0 && same(op,zero)) ||
                (arity==1 && (same(op,neg)||same(op,half))) ||
                (arity==2 && same(op,add))) ops[arity].push_back(op);
        }
    }
    void grow() {
        auto n=layers.size();
        if (n>limit) throw record::Missing("constructor depth");
        layers.emplace_back();
        if (n==1) for (size_t j=0;j<reusable.size();++j) {
            Key k(layers[0].size()+reusable.size());
            k[layers[0].size()+j]=1<<limit;
            offer(reusable[j],std::move(k));
        }
        if (n==1) for (auto op:ops[0]) offer(op,Key(layers[0][0].key.size()));
        for (auto op:ops[1]) for (auto& x:layers[n-1]) {
            auto k=x.key;
            for (auto& a:k) a=same(op,neg)?-a:a/2;
            offer(op(x.expr),std::move(k));
        }
        for (auto op:ops[2]) for (size_t i=0;i<n;++i)
            for (auto& x:layers[i]) for (auto& y:layers[n-1-i]) {
                auto k=x.key;
                for (size_t j=0;j<k.size();++j) k[j]+=y.key[j];
                offer(op(x.expr,y.expr),std::move(k));
            }
    }
};
}
