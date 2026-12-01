# N=42 explicit positive central vacuum coefficient

**Scope:** a nonasymptotic lower bound in the original compact Wilson–Majorana vacuum, uniform on the admitted mass cap. No Ward numerator, finite-g Ward root or terminal coupling is evaluated. Pins: [fundamental physical regulator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L35), [PR81 Wilson cone and rooted central coefficient](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57), and the local actual charts, Pfaffian and global gauge complement proved in ward_rooted_haar_density.md, ward_actual_central_constants.md and ward_global_tree_haar_upper.md. Gauge links are periodic; the original antiperiodic fermion seam is retained.

Let N=42, V=N^4, d=9(V−1), R_c=10^(-11), r_*=R_c/4, L=log(1/g), and |m|≤1/2592. Write P_m(U) for the full oriented Wilson–Majorana Pfaffian, positive at the free central field. Its original normalization is unchanged. The exact normalized gauge quotient density at the center, in original Lebesgue generator coefficients with orthonormal transverse coordinates, is

$$
 J_0=(16\pi^2)^{-(3V+1)}V^{9/2}
       \prod_{k\ne0}s(k)^{3/2},\qquad
 s(k)=4\sum_\mu\sin^2(k_\mu/2).
$$

As before, products are over the finite periodic lattice reciprocal points; rooted site gauge Haar integrates to one, not to an untracked volume factor.

## Verified actual positive integration region

Use all sixteen disjoint rooted central sectors. In each take just **one** of the four possible longest constant rows, and choose in the actual chart

$$
 a_0=r n,\quad a_i=r u_i n+(g/r)v_i,\quad v_i\perp n,\quad Y=g y,
$$

with r∈[sqrt(g),r_*], n∈S², |u_i|≤1/2 for i=1,2,3, ||v||≤1/(4sqrt(V)) in the full six-dimensional perpendicular array, and ||y||≤1/4 in the d-dimensional transverse space. Use the explicit nonempty coupling interval

$$
                  0<g\le r_*^4=(4\cdot10^{11})^{-4}.
$$

There q=g/r²≤1 and each u_i²+q²|v_i|²≤1/4+1/(16V)<1, so row zero is uniquely longest. Gauge log links, after removing their exact central seam factors, have sup length ≤r+g/4<R_c. This is within the previously verified injective Haar chart, where its density relative to J_0 is ≥1/2. The exact complete-vacuum perturbation estimate of ward_actual_central_constants.md gives P_m(U)/P_m(1)≥1/2 there, uniformly in m. The same positivity applies to the **entire** original central chart radius R_c (not only this constructed subregion). It follows either by the stated log bound, or by no zero of the Wilson free-gap interpolation with link-operator perturbation ≤8R_c. The free orientation is independent of the central seam signs, which are identity in the adjoint.

For the actual finite action, write U(A,Y)=exp(a_mu+Y_e) on the slice with central signs suppressed. Duhamel for skew generators gives ||U_e(A,Y)−U_e(A,0)||_F≤|Y_e|/sqrt(2), and product telescoping over each of the 4V×6/4 plaquettes, together with the six incident plaquettes per link, gives

$$
 \left\|(U_p(A,Y)-U_p(A,0))_p\right\|_F^2
   \le12\|Y\|^2,\qquad
 S_W(A,Y)\le2S_W(A,0)+24\|Y\|^2.
$$

Here the last assertion uses the exact fundamental identity S_W=Σ_p||U_p−I||_F². The compact constant action has the exact sinc formula from the pinned cone calculation. With P≤4||v||² and Q≤||v||⁴/3, its upper bound gives

$$
 2 S_W(A,0)/g^2\le V(P+q^2 Q)
 \le 1/4+1/(768V).
$$

Since ||y||≤1/4, the complete action/g² is <2. Thus the exact original exponential weight exceeds e^(−2)>1/9 on this region. No nonconstant term of the Wilson action has been dropped.

## Exact coefficient and g-range

Let omega_j=pi^(j/2)/Gamma(j/2+1), the unit j-ball volume. At fixed longest row, the spherical radius contributes r² dr dOmega. The three remaining rows have combined Jacobian \(r^3(g/r)^6\), and \(dY=g^d\,dy\). The coordinate-volume element of the product region is therefore exactly \(g^{d+6}(dr/r)d\Omega\,d^3u\,d^6v\,dy\). Choosing measurable orthonormal perpendicular bases for the direction n does not change this factor: conditional linear Jacobian in the other rows is unchanged. The radial log width satisfies

$$
 \int_{\sqrt g}^{r_*}\frac{dr}{r}
 = L/2-\log(1/r_*) \ge L/4.
$$

The u cube volume is one and the sphere area is 4pi. Summing the sixteen disjoint sectors, with density ≥J_0/2, Pfaffian ≥P_m(1)/2, Boltzmann factor >1/9 and radial width ≥L/4, gives on the entire central union

$$
 Z_{\rm cent}(m,g)\ge c_{\rm cent}\,P_m(1)\,g^{9V-3}\log(1/g),\qquad
 c_{\rm cent}=\frac{4\pi J_0}{9}\,
          \frac{\omega_6}{(4N^2)^6}\frac{\omega_d}{4^d}.
$$

This is a true lower bound, not an identification of the full leading residue: only one longest-row sector and small perpendicular/transverse balls were retained. A mass-uniform rational replacement is \(Z_{\rm cent}\ge c_{\rm lo}\,g^{9V-3}L\), where

$$
 c_{\rm lo}=21^{-6V}\,256^{-(3V+1)}
            (4/441)^{2(V-1)}
            (12N^2)^{-6}(2d)^{-d}.
$$

Indeed the antiperiodic free symbol has singular gap >1/21 (N is even), yielding P_m(1)≥21^(-6V) over the entire mass cap. On every nonzero gauge mode s(k)>4/441. Use pi<4, drop V^{9/2}≥1, and the normal balls contain cubes of sides 1/(12N²) and 1/(2d), respectively. The angular-prefactor 4pi/9>1 was dropped in c_lo.

## A constructive but very conservative full-vacuum sign interval

For clarity, positivity on the **whole** contour also follows for an explicit (much smaller) interval when the independently verified global complement bound is used. Put M=3V−3, L_W=24112529847 and eta=1/5644800000000000 from the actual original S_W tree inequality. Define the positive rational

$$
 C_{\rm co}=217\,2^{2M}\eta^{-6} L_W^{9V-3}.
$$

It dominates the explicit pure-gauge complement constant, since its Gaussian factor A^M<1, 1/16+216\,2^(3M/2)<217\,2^(2M), and L_W^{(9V-3)/2}≤L_W^{9V-3}. The absolute Pfaffian satisfies |P_m(U)|≤9^(6V) throughout the full lattice contour; pair the forward/backward factors with complementary spin projectors to bound each direction by one, so ||D_W||≤|m+4|+4<9. Thus \(Z_{\rm rest}(m,g)\ge-9^{6V} C_{\rm co}g^{9V-3}\) without assuming any sign there. For the named positive range

$$
 0<g\le
 \min\left\{r_*^4,\exp[-2\cdot 9^{6V} C_{\rm co}/c_{\rm lo}]\right\}
$$

we obtain the strictly positive full signed bound \(Z(m,g)\ge(c_{\rm lo}/2)g^{9V-3}L\) uniformly in the mass cap. The fraction/exponential is an exact symbolic threshold, not promised computationally useful. It does **not** establish the six physical source errors required for the Ward bracket or a numerical terminal coupling. The central lower alone requires only the larger radius-limited interval above and is independent of the complement estimate.

Run: python3 -I -B ward_central_log_fixture.py

The fixture checks local-domain containment, full Wilson action budgets and the exact radial/dimension/range arithmetic. It does not evaluate the full partition integral or any Ward numerator.
