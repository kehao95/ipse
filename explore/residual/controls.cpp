#include "record.hpp"

#include <filesystem>
#include <iostream>

namespace {
using namespace horos;
using record::Bundle;

const T real = c("Real"), dist = c("Dist"), add = c("Add"), eq = c("EqR");
const T a = v("a"), b = v("b"), u = v("c"), e = v("e");
const T p = v("p"), q = v("q"), r = v("r"), h1 = v("h1"), h2 = v("h2");

struct Bound { T left, right, proof; };

// Start with the triangle at the given anchor. Each step supplies a new
// anchor and evidence that it equals the preceding one in the second leg.
Bound triangle(T x, T y, T anchor, std::initializer_list<std::pair<T, T>> steps,
               bool reverse_last = false) {
    const T left = dist(x, y), first = dist(x, anchor);
    const auto rhs = [&](T z) { return add(first, dist(z, y)); };
    T proof = c("DistanceTriangle")(x, anchor, y);
    T last = anchor;
    for (const auto& [next, same] : steps) {
        const T change = c("CongR")(lam("z", real, rhs(v("z"))), last, next, same);
        proof = c("LeReplaceRight")(left, rhs(last), rhs(next), change, proof);
        last = next;
    }
    if (!reverse_last) return {left, rhs(last), proof};
    const T right = add(first, dist(y, last));
    const T flip = c("CongR")(add(first), dist(last, y), dist(y, last),
                              c("DistanceSymmetry")(last, y));
    return {left, right, c("LeReplaceRight")(left, rhs(last), right, flip, proof)};
}

Bound sum(const Bound& x, const Bound& y) {
    return {add(x.left, y.left), add(x.right, y.right),
            c("AddLe")(x.left, y.left, x.right, y.right, x.proof, y.proof)};
}

Bundle theorem(Problem source, std::initializer_list<Binding> vars, const Bound& bound) {
    source.goal = pi(vars, c("Le")(bound.left, bound.right));
    return {std::move(source), {{}, lam(vars, bound.proof)}};
}

Bundle double_case(const Problem& source) {
    return theorem(source, {{"a", real}, {"b", real}, {"c", real}, {"e", real},
                            {"p", real}, {"q", real}, {"h1", eq(p, q)}},
                   sum(triangle(a, b, p, {{q, h1}}), triangle(u, e, p, {{q, h1}})));
}

Bundle zero_case(const Problem& source) {
    // Use the equality and the right arm of Max in the original proof.
    const auto path = triangle(a, b, p, {{q, h1}});
    const T first = dist(a, p), x = dist(p, b), y = dist(q, b);
    const T m = c("Max")(x, y), right = add(first, m);
    const T widen = c("AddLe")(first, y, first, m, c("LeRefl")(first), c("MaxRight")(x, y));
    return theorem(source, {{"a", real}, {"b", real}, {"p", real}, {"q", real}, {"h1", eq(p, q)}},
                   {path.left, right, c("LeTrans")(path.left, path.right, right, path.proof, widen)});
}

Bundle chain_case(const Problem& source) {
    return theorem(source, {{"r", real}, {"c", real}, {"b", real}, {"p", real}, {"e", real},
                            {"q", real}, {"a", real}, {"h1", eq(p, q)}, {"h2", eq(q, r)}},
                   sum(triangle(a, b, p, {{q, h1}, {r, h2}}, true),
                       triangle(u, e, q, {{r, h2}}, true)));
}

// This source uses the extended metric library. No solution of the
// withdrawn-premise problem is included in the original proof.
T zero_distance(T i,T j,T h) {
    auto self=c("EqSym")(dist(i,i),c("Zero"),c("SelfDistance")(i));
    return c("EqTrans")(c("Zero"),dist(i,i),dist(i,j),self,c("CongR")(dist(i),i,j,h));
}
Bundle midpoint_case(const Problem& source) {
    auto x=dist(a,p),y=dist(a,q),max=c("Max")(x,y);
    auto upper=c("LeTrans")(c("Zero"),x,max,
        c("DistanceNonneg")(a,p),c("MaxLeft")(x,y));
    auto equal=zero_distance(p,q,h1);
    auto proof=c("LeReplaceLeft")(c("Zero"),dist(p,q),max,equal,upper);
    return theorem(source,{{"p",real},{"a",real},{"q",real},{"h1",eq(p,q)}},
                   {dist(p,q),max,proof});
}

// Independently supplied conditional questions. Keep only the original
// proofs, with no claims about how the lost premise can be repaired.
Bundle weighted_case(const Problem& source) {
    auto x=dist(a,p),y=dist(q,a),first=add(x,add(x,x)),max=c("Max")(first,y);
    auto nn=c("LeTrans")(c("Zero"),y,max,c("DistanceNonneg")(q,a),c("MaxRight")(first,y));
    auto proof=c("LeReplaceLeft")(c("Zero"),dist(p,q),max,zero_distance(p,q,h1),nn);
    return theorem(source,{{"q",real},{"p",real},{"a",real},{"h1",eq(p,q)}},
                   {dist(p,q),max,proof});
}
Bound two_distances(T x,T y,T zx,T zy,T right,T nn) {
    auto z=c("Zero"),left=add(x,y);
    auto start=c("EqSym")(add(z,z),z,c("AddZero")(z));
    auto s=c("CongR")(lam("v",real,add(v("v"),z)),z,x,zx);
    auto f=c("CongR")(add(x),z,y,zy);
    auto hit=c("EqTrans")(z,add(z,z),left,start,c("EqTrans")(add(z,z),add(x,z),left,s,f));
    return {left,right,c("LeReplaceLeft")(z,left,right,hit,nn)};
}
Bundle readout_case(const Problem& source) {
    auto x=dist(p,q),y=dist(q,r),first=add(a,a),second=c("Max")(x,y);
    return theorem(source,{{"r",real},{"a",real},{"p",real},{"q",real},
                           {"h2",eq(q,r)},{"h1",eq(p,q)}},
                   two_distances(x,y,zero_distance(p,q,h1),zero_distance(q,r,h2),
                                 dist(first,second),c("DistanceNonneg")(first,second)));
}

Bundle shifted_case(const Problem& source,bool compound) {
    auto x=add(a,p),y=compound?add(p,a):q;
    auto proof=c("LeReplaceLeft")(c("Zero"),dist(p,q),dist(x,y),zero_distance(p,q,h1),
                                  c("DistanceNonneg")(x,y));
    return theorem(source,{{compound?"p":"a",real},{compound?"a":"p",real},{"q",real},{"h1",eq(p,q)}},
                   {dist(p,q),dist(x,y),proof});
}

Bundle obstruction_case(const Problem& source) {
    auto x=dist(a,p),y=dist(a,r),z=dist(a,q);
    auto left=add(x,y),right=add(z,add(z,z)),m=c("Max")(left,right);
    auto pos=c("AddNonnegative")(x,y,c("DistanceNonneg")(a,p),c("DistanceNonneg")(a,r));
    auto nn=c("LeTrans")(c("Zero"),left,m,pos,c("MaxLeft")(left,right));
    return theorem(source,{{"q",real},{"a",real},{"r",real},{"p",real},
                           {"h1",eq(r,q)},{"h2",eq(p,q)}},
                   two_distances(dist(p,q),dist(r,q),zero_distance(p,q,h2),zero_distance(r,q,h1),m,nn));
}

void write_case(const std::filesystem::path& path, const Bundle& bundle) {
    const auto result = check(bundle.problem, bundle.proof);
    if (result.status != Status::accept)
        throw std::runtime_error(path.string() + ": " + result.diagnostic);
    record::save(path.string() + ".question", record::encode(bundle.problem));
    record::save(path.string() + ".bundle", record::encode(bundle));
}
} // namespace

int main(int argc, char** argv) try {
    if (argc != 4) {
        std::cerr << "usage: controls SOURCE.question METRIC.question OUTDIR\n";
        return 2;
    }
    const auto source = horos::record::question(argv[1]);
    const std::filesystem::path out(argv[3]);
    std::filesystem::create_directories(out);
    write_case(out / "double", double_case(source));
    write_case(out / "zero", zero_case(source));
    write_case(out / "chain", chain_case(source));
    const auto metric=horos::record::question(argv[2]);
    write_case(out / "mid", midpoint_case(metric));
    write_case(out / "weighted", weighted_case(metric));
    write_case(out / "readout", readout_case(metric));
    write_case(out / "compound", shifted_case(metric,true));
    write_case(out / "shift", shifted_case(metric,false));
    write_case(out / "obstruction", obstruction_case(metric));
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
