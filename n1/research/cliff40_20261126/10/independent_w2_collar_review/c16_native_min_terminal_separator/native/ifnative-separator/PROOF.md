# Minimal native source-separating context and one exact transport

At fixed p1=(5,3,4,3), the minimum vertex width separating the actual left and right source supports is **3** in the native odd interaction graph. Vertex width counts surviving odd quaternion arguments, not angular harmonics/bond dimension. Conditional source support excludes p1's fixed marked unary (put it in the boundary factor W). On the left it is {(5,3,6,3),(6,3,4,4),(6,3,6,4)}, on the right {(3,6,5,5),(5,4,3,3),(5,6,3,3)}. Graph includes each integrated even factor's clique on all original surviving odd inputs, as well as each original primitive odd-odd bond. Cap restrictions do not remove a support edge. A lower bound is certified by three paths internally vertex-disjoint outside the fixed source sets, with exact physical bond/even witnesses. Conditioning the other three original pins achieves this width. This is not exact graph treewidth or approximate low-rank computational complexity.

## Alternate minimum separator preserving all 18 active and six left caps

The more useful cut is {p2=(5,3,8,3), u=(9,1,2,3), v=(9,3,8,3)} plus fixed/outer p1. Removing these yields exactly A=34 left odds, including all 18 previously active and all six genuine left caps; and B=130 odds, including all original 90 right and three right caps, 38 other left, and p3,p4. All three cut odds are not capped; p2 still has its true restricted radial band and full angular support. u,v are unrestricted. Original p1 is a common conditioned argument when evaluating an island and then integrates over the actual island support.

Assign every factor with an interior argument to its one component and boundary-only factors to W:
    owner       integrated C1 evens    bare primitives     original marked edges
    A34         120                    112                 2
    B130        464                    406                 10
    W           8                      10                  3
Sum =592 evens and 528 primitive factors, i.e. 5,264 original primitive edges before even integration. W's three phase edge incidences include the literal marked p1 unary and its cancelling anchored terms, not an additional source. The receipt includes complete scope and ownership. Do not reuse a prior fixed source factor again in W.

## Exact moment assembly and missing inputs

At common boundary (p1,p2,u,v), required tensors A34 and B130 are **unnormalized** raw conditional jets over the exact original support on their respective sides. W is its small boundary-only product. For two raw operands f,g use exact product:
    Z = Zf Zg
    K = Kf Zg + Zf Kg
    S = Sf Zg + Zf Sg
    M = Mf Zg + Kf Sg + Sf Kg + Zf Mg.
If keeping six slots also use
    U = Uf Zg + 2 Sf Sg + Zf Ug
    T = Tf Zg + Uf Kg + 2 Mf Sg + 2 Sf Mg + Kf Ug + Zf Tg.
Multiply A34, B130 and W in this algebra, then integrate each resulting raw channel over original shared boundary Haar separately for each island. The 18-odd frozen-exterior left tape, right90 fixed-central chart, and portal suppliers are not the missing A34/B130 conditional tensors. Per-coordinate marginals, scalar normalized derivatives, and independently normalized heat/source hats cannot substitute. This is exact provider binding, not a union sign result.

## Genuine exact local elimination

The actual width-3 vertex u=(9,1,2,3) has one + fixed primitive and seven adjacent even factors: five unary F7 and two H6 connectors to a=(9,2,3,3) (genuine left cap) and b=(9,0,3,3) (outside free odd). Eliminate u and its seven even fields on full Haar:
    J(k;a,b)= integral exp(k u0) F(k²(50+14u0))^5 H6(k;a,u) H6(k;b,u) dHaar(u).
Return (J,J_k,0,0), including both connector and all unary thermal terms. This removes one vertex in a tensor-transfer implementation but not the minimal joint interface information. The two neighboring endpoints remain jointly weighted; do not multiply by an already integrated u supplier or omit J_k with a source-bearing remainder.

Native a=(9999999999/10000000001,0,0,±200000/10000000001) lies inside left radius 1/25000; b=(3/5,0,0,±4/5) is unrestricted, and orthogonal b is tested separately. Full exact finite spherical pair moment and degree-216 radial polynomial, both native 145/151 directed rules and physical F/exponential tails. True cross ratio in [1.000000092546,1.000000092548] and its log thermal derivative in [1.43822e-7,1.43895e-7]. This elimination preserves dependence in both partition and heat. Monotonic H6 gives strict analytic nonfactorization via the product of two odd projection differences of the same sign. No unconditional exterior or island claim.

Replay: cd the restored original C16 replay tree; bash ifnative-separator/run.sh . Local CPU only, no Git.
