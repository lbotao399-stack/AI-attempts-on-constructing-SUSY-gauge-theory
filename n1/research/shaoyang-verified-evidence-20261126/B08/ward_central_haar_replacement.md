# N=42: integrated rooted Haar replacement on the actual central cone

**Scope.** Quantitative central *gauge density* and geometric cutoff accounting, separate from the action replacement and from any physical insertion. Pins: [rooted quotient and density](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e369aa13006958f7e156467b556666ae04b7051a/n1/weak_coupling_measure.md#L16-L30), [original Wilson cone](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57), and the actual determinant and mixed action derivations ward_rooted_haar_density.md and ward_central_action_remainder.md. No source Pfaffian ratio or finite-g Ward sign is inferred.

Let V=N⁴, d=9(V−1), N=42, R_c=10^(−11), r_*=R_c/4, 0<g≤r_*². In one original rooted central chart J(A,Y) denotes its scalar normalized Haar density and J_0 its actual origin value. The complete action is S_W. In longest-row variables r,u,v,y, the two normal scales are z=(g/r)v and Y=g y, and the leading Gaussian action is E_0=(V/2)P+(1/2)<y,H_0 y>. Write h_0=4/441; H_0≥h_0 I. For fixed u and color axis let M(u)=∫exp(−E_0) dv dy be its full six-plus-d normal mass. Use the named cone sqrt(g)≤r≤r_*, ||Y||_infty≤r_*, and the actual constraints u_i²+q²|v_i|²≤1 with q=g/r². All are original Wilson log-links; no independent substitute link action is used.

## Relative Haar bound really loses the logarithm

The actual rooted determinant gives |log(J/J_0)|≤C_H R² with C_H=39045514125779280 and R=max_e|A_e+Y_e|. On the named cone R≤2r_*. Put e_*=C_H(2r_*)²<10^(−6). Then

$$
 |J/J_0-1|\le \frac{C_H}{1-e_*}R^2
 \le \frac{C_H}{1-e_*}\big(r+g\|y\|_\infty\big)^2.
$$

The mixed action bound on this **same** set gives S_W/g²≥lambda E_0, lambda=1−1764 R_c, and the Gaussian mass ratio at lambda E_0 versus E_0 is less than 4/3. With h=lambda h_0, the normalized covariance comparison yields E||y||²≤d/h and E||y||≤sqrt(d/h)<56000 (in either term one may replace ||y||_infty by ||y||). Extend the positive integrable majorant to full v,y. The exact radial factors obey

$$
 \int_{\sqrt g}^{r_*} r^2\frac{dr}{r}<r_*^2/2,\qquad
 2g\int_{\sqrt g}^{r_*}r\frac{dr}{r}\le2r_*^3,
 \qquad
 \int_{\sqrt g}^{r_*}g^2\frac{dr}{r}\le r_*^4/(4e)<r_*^4/8.
$$

The last bound maximizes (g/r_*²)² log(r_*²/g), rather than multiplying an unscaled pointwise density error by log(1/g). Hence for each fixed u and axis the integrated absolute Haar replacement, divided by J_0 g^(d+6) M(u) and keeping the genuine action exponential, is **at most**

$$
 \frac{4 C_H}{3(1-e_*)}
       \left[r_*^2/2+2r_*^3\cdot 56000+(d/h)\,r_*^4/8\right]
 <\frac1{5{,}000{,}000}.
$$

This is an unlogged price against the full same-u Gaussian mass, not an upper bound on the whole Haar-weighted integral. It is separate from the actual action replacement price; one may split J exp(−S/g²)−J_0 exp(−E_0) into (J−J_0) exp(−S/g²) and J_0[exp(−S/g²)−exp(−E_0)] without paying a cross term.

## The exact status of the omitted portions

Define G as the full leading angular-normal mass in **one** central chart, summing all four longest-row choices, integrating n over S², integrating u∈[-1,1]³, and integrating full v,y as above. Then J_0 g^(d+6) G is our common **unlogged** unit. The four angular measures repeat the same Gaussian mass by lattice permutation. In particular with G_Y=∫ exp(−<y,H_0 y>/2)dy,

$$
 G\ge4\cdot4\pi\cdot \tfrac12(2\pi/V)^3\,G_Y,
$$

from the exact perpendicular normalized Gaussian determinant (2pi/V)^3/(1+|u|²)² and cube volume eight. These are relative pure geometric constants.

**Leading-model cutoffs (upper bounds for the model only):**

- Cone coordinate boundary u_i²+q²|v_i|²>1: at fixed v, excluded u volume ≤8q²||v||². The v quadratic form is at least V||v||²/2. Thus before radial integration, its omitted mass divided by the full angular-normal mass is ≤96 q²/V: use Gaussian E||v||²=6/V and the preceding lower angular integral. Since ∫q² dr/r≤1/4, the model subtraction costs at most **24/V**.
- Y cutoff at ||Y||_infty>r_*: Markov on the full leading Gaussian, then the exact g² radial bound, gives model price ≤(d/h_0) r_*²/8. Overlapping omitted pieces may be added using the union bound.
- Replacing the radial length log(r_*/sqrt(g)) of the annulus by (1/2)log(1/g) shifts the model by the unlogged constant log(1/r_*)<28. This is the whole radial bookkeeping term, not a missing rate.

**Actual leftover pieces inside the original central chart:** any actual combined log array with max|A+Y|≤R_c decomposes into its link-direction means A and mean-zero Y, so r=max|A|≤R_c and ||Y||_infty≤2R_c. The original differential formula, without changing the regulator, gives
\(\lambda_{\rm full}=1-8820R_c\) as a uniform relative lower coefficient for the transverse Gaussian in that chart ((24R_c+16R_c)/(h_0/2)=8820R_c). Combining with the constant-cone sinc gives S_W/g²≥lambda_full E_0 wherever sqrt(g)≤r≤R_c. For r<sqrt(g) it gives S_W/g²≥(lambda_full/2)<y,H_0 y>, since the actual constant action is nonnegative. Across this original chart J≤2J_0. The ratio lambda_full^(-(d+6)/2)<4 follows from −log(1−x)≤x/(1−x) with ceil((d+6)/2)·8820R_c/(1−8820R_c)<5/4 and exp(5/4)<4, so it also bounds the ratio involving only the d transverse dimensions.

- Outer r_*\u2264r≤R_c actual annulus: integrate full normal majorant and radial width log(4), for price ≤8 log(4)<16.
- Inner-annulus actual Y tail outside the named cone: use the full-chart domination just established, and Markov on its y Gaussian. Its price is at most (d/(lambda_full h_0)) r_*² < 2×10^(−14) (density factor 2 and mass ratio 4 cancel the radial /8). This is an actual tail estimate, unlike the model-Y bound.
- Actual core 0≤r<sqrt(g): ignore nonnegative constant action, bound the four constant rows by four 3-balls of radius sqrt(g), and retain the d-dimensional transverse Gaussian. With J≤2J_0 and transverse mass ratio <4, its relative price is at most 8 omega_3⁴ G_Y/G ≤32 V³/81, using the displayed lower bound for G. This is crude but explicit and unlogged. No central core contributes a second hidden leading logarithm in this bound.

Apply these pieces per central sign; disjoint sectors multiply both sides by sixteen. The central exponent and all cutoff names match the earlier exact central chart. The full exterior complement is separately bounded by the global tree estimate. None of the above computes the **signed** six-source replacement: the singularly scaled insertions must be dominated and replaced on both cone and excluded sites with their complete Pfaffian minor/source factors. Nor does a small unlogged Haar error certify any particular g or terminal coupling for B08.

Run: python3 -I -B ward_central_haar_replace_fixture.py

The fixture checks exact relative determinant and radial constants, all Gaussian comparison inequalities, and the explicit cutoff prices. No external writes.
