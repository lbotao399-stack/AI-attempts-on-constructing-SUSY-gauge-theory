# N=42 original signed denominator: integrated matching to the PR81 measure

**Scope.** A quantitative fixed-period denominator comparison on the actual compact, thermal Wilson–Majorana contour, not a Ward-source or fixed-output certificate. Pins: [PR81 rooted Wilson cone and residue (3), 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57), [actual action and thermal Ward convention, 9e1e1902](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L56). Uses the verified actual Haar chart, positive central vacuum factors, mixed action price, and full gauge complement of the accompanying local notes. No changed mass, group measure, source or signed prescription.

Set N=42, V=N⁴, d=9(V−1), R_c=10^(−11), r_*=R_c/4, L=log(1/g), and require 0<g≤r_*² and |m|≤1/2592. Write P_0=P_m(1)>0 for the **full original** thermal vacuum normalization at a central flat, common to all sixteen sectors. Keep P_0 in the model; do not replace it by one or by the reduced-heatscheme factor at the other regulator.

## 1. Exact same-u leading factor

On one cone use the original change of variables r,u,v,y. Per fixed u and color axis n its normal Gaussian is exp(−E_0), with E_0=V P(u,v)/2+<y,H_0 y>/2. The two identical three-by-three perpendicular color blocks are (1+|u|²)I−uu^T and each has determinant (1+|u|²)². Consequently the exact six-variable integral is (2pi/V)³/(1+|u|²)². The cube integral of (1+|u|²)^(-2) is pi²/4: radial projection of the eight three-dimensional faces of the four-cube onto S³ has exactly that Jacobian per face, and all eight images have equal surface area.

Write G_Y for the actual transverse Gaussian mass. After the four longest rows, axis area and full u cube, the total leading angular mass per central sector is

$$
 G = 4\cdot4\pi\cdot\frac{\pi^2}{4}
             (2\pi/V)^3\,G_Y
   = \frac{32\pi^6}{V^3}G_Y.
$$

The original transverse Hessian has nine eigenvalues s(k) for each nonzero k, so G_Y=(2pi)^(d/2) prod_(k≠0) s(k)^(-9/2). Its use in J_0 P_0 G keeps all original mode multiplicities. Put K_N=8 J_0 G, where the 8 is sixteen centers times the leading radial width L/2. Explicit substitution of the rooted J_0 gives

$$
 K_N
 = 16\pi^2 V C_{\rm reg}\prod_{k\ne0}s(k)^{-3},
 \qquad C_{\rm reg}
  = (2\pi)^{(d+6)/2}(16\pi^2)^{-3V}\frac{\sqrt V}{8\pi},
$$

which matches PR81 (3) in this exact Wilson normalization. This identity is a deterministic gauge normalization check; it is independent of whether any Ward observable converges quantitatively.

## 2. Named cone: combine positive Haar and Pfaffian into one remainder

On the actual named inner annulus sqrt(g)≤r≤r_*, ||Y||_infty≤r_*, with the longest-row inequalities retained, the original Pfaffian stays positive and satisfies the actual log-ratio bound C_P R², C_P=169848 V, while Haar satisfies C_H R², C_H=39045514125779280, with R=max_e|A_e+Y_e|. It is therefore legitimate to combine the two **logarithms** with C=C_P+C_H; no product-of-errors expansion or sign assumption outside the chart is needed. The entire original central chart has R≤R_c, where exp(CR_c²)<2. On the named cone the same-u integrated replacement under exp(−S_W/g²), relative to J_0 P_0 times its full unlogged Gaussian mass, is bounded by

$$
 \frac{4 C}{3(1-C(2r_*)^2)}
 \left(\frac{r_*^2}{2}+2r_*^3\cdot56000+
   \frac{d}{h}\frac{r_*^4}{8}\right)<2\cdot10^{-7},
 \quad h=(1-1764R_c)\,4/441 .
$$

This follows from the same r², gr and g² radial bounds and Gaussian moment controls as the Haar-only estimate. It pays the quantitative original *finite-m* vacuum variation with the same normalization, uniformly in the mass cap. In the other summand replace the exponential using the earlier actual mixed-action unlogged price <1/4, multiplied by the **leading** J_0 P_0. Thus there is no uncontrolled mixed term.

## 3. Sharper actual core bound instead of losing V³

Use the full actual central chart: R≤R_c implies r≤R_c and ||Y||_infty≤2R_c. Its transverse action lower comparison is lambda_f<y,H_0 y>/2 with lambda_f=1−8820 R_c. Its full normal Gaussian mass ratio relative to the leading model is <4; the same bound applies to the transverse portion alone. In the region r<sqrt(g) the constant action must **not** be set to zero for efficient volume control. The three pairs involving the longest row and the exact compact sine factors give for the true perpendicular variables z:

$$
 S_W(A,Y)/g^2
 \ge \lambda_f\left[
       \frac{V r^2\|z\|^2}{2g^2}
       +\frac12\langle y,H_0y\rangle
       \right].
$$

This holds without requiring g/r²≤1. At each r each of the three actual two-dimensional perpendicular coordinates lies in its disk of radius r by longest-row geometry. Combine the three-disk bound pi³r^6 with the full six-dimensional Gaussian bound (2pi/(lambda_f V))³ g^6/r^6. The radial Jacobian before z-dilation is r^5 dr, because the three longitudinal components are r u_i and the longest row contributes r². Hence the relevant radial integral is bounded exactly by

$$
 \int_0^{\sqrt g}\!\!r^5
  \min\left\{\pi^3 r^6,\ 
     \left(\frac{2\pi}{\lambda_f V}\right)^3\frac{g^6}{r^6}\right\}dr
 =
 \left(\frac{2\pi}{\lambda_f V}\right)^3 g^6
 \left[\frac1{12}+\frac14\log(\lambda_f V/2)\right].
$$

Here the switch is at r_c=sqrt(g)(2/(lambda_f V))^(1/4) inside the interval. This verifies the core price by retaining the actual action even arbitrarily close to r=0. Multiply by the four row sectors, n area 4pi, u volume eight, transverse Gaussian, and the combined density/positive-vacuum bound J P_m≤2J_0 P_0. After dividing by J_0 P_0 G g^(d+6), it costs

$$
 \frac{64}{\pi^2}\lambda_f^{-(d+6)/2}
 \left[\frac1{12}+\frac14\log(\lambda_f V/2)\right]
 < \frac{256}{9}\left[\frac1{12}+\frac{15}{4}\right]<110.
$$

The weak last inequalities use pi>3 and V/2<e^15 (already with e>8/3). The previous crude core estimate 32V³/81 was ∼10^19; this actual gauge suppression reduces it to <110. It does not approximate any source numerator near the core.

## 4. Assemble central and exterior

All prices below are measured in one central sector's unlogged unit J_0 P_0 G g^(d+6). Separate positive mass outside the named cone from leading model subtraction, and compare the two exactly the same-u on the retained set:

| Contribution | Price bound |
|---|---:|
| Combined positive original rooted Haar and full Pfaffian, under the actual action on named cone | <2e−7 |
| Actual action replacement, against fixed leading J_0 P_0 on that cone | <1/4 |
| Model omission at longest-row coordinate boundary and its normal Y cutoff | ≤24/V + (d/(4/441)) r_*²/8 |
| Model radial length replacement by L/2 | <28 |
| Actual outer annulus and actual inner-annulus Y cutoff tail with J P≤2J_0 P_0 | <16 + 2e−14 |
| Actual core, using the longest-row plaquette lower bound above | <110 |

Their sum is <155. These terms partition the actual central chart up to overlaps only on the leading-model omissions, where it is safe to add upper costs. Multiply by sixteen; since K_N=8J_0 G, the actual signed central integral obeys

$$
 \left|\frac{Z_{\rm cent}(m,g)}{K_N P_0 g^{9V-3}L}-1\right|
 \le \frac{310}{L}.
$$

For the global signed contour, use the independently verified *actual-chart* exterior upper bound \(C_{\rm co}\,g^{9V-3}\) for pure Haar/Wilson, where \(C_{\rm co}=217\,2^{2M}\eta^{-6}L_W^{9V-3}\), \(M=3V-3\), \(L_W=24112529847\), \(\eta=1/5644800000000000\). Multiplying by 9^(6V) bounds the exterior contribution in absolute value, since the full original Wilson paired directional hops give ||D_W||≤|4+m|+4<9. No sign is asserted there. In the denominator P_0≥21^(−6V) by the actual free antiperiodic gap. Thus define the explicit finite constant

$$
 C_{\rm vac}=310+189^{6V}C_{\rm co}/K_N.
$$

We obtain **for the full signed physical integral**, uniformly in the mass cap,

$$
 \left|\frac{Z(m,g)}{K_N P_0 g^{9V-3}\log(1/g)}-1\right|
 \le C_{\rm vac}/\log(1/g)\qquad (0<g\le r_*^2).
$$

In particular \(g\le\min\{r_*^2,\exp(-8122 C_{\rm vac})\}\) guarantees the earlier exact relative-vacuum error budget 1/8122, not just positivity. This is a named mathematical interval, extremely conservative due to the exterior estimates. If only rational input to its exponent is desired, replace K_N by the verified smaller rational \(256^{-(3V+1)}(4/441)^{2(V-1)}(3/8)^d/V^3\): use the prior rooted residue floor, s(k)≤16 and pi>3 in the exact G. The result then becomes looser but remains explicit.

This comparison pays **only the vacuum half** of the N=42 channel budget. The six actual signed and scaled source numerators still need absolute errors relative to the same K_N P_0; the target for each is 1/40 in the matched units, independently of this denominator calculation. No fixed-output coupling or B08 completion is implied.

Run: python3 -I -B ward_vacuum_matching_fixture.py

Exact arithmetic checks the common normalization factors, combined determinant tolerance, actual core switch and bound, central error sum, and the quoted exterior parameters. No external writes.
