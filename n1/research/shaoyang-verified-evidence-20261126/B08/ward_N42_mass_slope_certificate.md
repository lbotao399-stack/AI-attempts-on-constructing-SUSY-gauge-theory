# N=42: positive original fixed-bare Ward mass slope

**Scope.** This is a fixed-period, fixed-bare-coupling uniqueness result for the original full probe, conditional only on the explicitly staged actual-chart/action/source and exterior bounds named below. The bare coupling range is constructive but extremely small. No terminal beta_0, no simultaneous running, and no B08 completion is implied.

Inputs: [original PR81 finite thermal row model, 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L42-L128), [original Wilson and Ward source convention, PR158 9e1e1902](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L56), [original leading normalization](ward_gaussian_leading_match.md), [real compact vacuum comparison](ward_vacuum_measure_matching.md), [original finite-g source ledger](ward_N42_full_source_symbolic_threshold.md), [leaf and cofactor bounds](ward_central_six_channel_insertion_remainder.md), and [actual exterior gauge bound](ward_global_tree_haar_upper.md).

Let N=42, t=14, V=N⁴, n=6V, d=9(V−1), D0=d+6, L=log(1/g), R_c=10^(−11), r_*=R_c/4. The target real mass strip is J=[−1/2592,0]. The actual scaled channels are \(C_j=\mathcal N_j/Z\) with \(a_j(m)\) their PR81 leading values. For c use \(N^4/g^2\) and for the time-differenced tau,s use \(N^5/g^2\), with both shifted current rows retained. Let \(\mathcal D(c)=c_1\tau_2-c_2\tau_1\), \(\mathcal H(c)=s_2\tau_1-s_1\tau_2\). The original Ward mass is \(F=\mathcal H(C)/(N\mathcal D(C))\).

## Leading mass jet, on the full continuous strip

The executable outward evaluation differentiates each finite leading pole term by real interval automatic differentiation, including algebraic pole square roots, integer powers, both time images, the exact three-time evaluations, and the original harmonic diagonal. Every spatial orbit enters. The base trigonometric bounds are the earlier Machin rational π and explicit Taylor enclosures; this uses no finite differencing or replacement of the physical source. Run:

OPENBLAS_NUM_THREADS=1 python3 -I -B ward_N42_mass_slope_interval.py

Observed over the **whole** mass interval J, in one single interval box, using 30 decimal digits for the directed interval arithmetic:

- \(\mathcal D(a)\in[7957.9085\ldots,8395.2193\ldots]\), \(|\mathcal H(a)|<740.8\).
- \(|\mathcal D(a)'|<27503\) and \(\mathcal H(a)'>290000\).
- \(\max_j|a_j'|<2000\); independent existing value cap \(\max_j|a_j|<203\).
- The direct leading quotient derivative is already >0.773 on the interval. The finite-g comparison below uses the separate H and D jets.

The zero-order interval agrees with the full-probe leading model and its named endpoint H signs; the derivative check is a new computation of the same rational/square-root finite model.

## Holomorphic bare remainder rather than a derivative of a real O-bound

Small errors on the real mass strip alone do not bound its derivative. Use the actual complex mass halo \(z=m+w\), \(m\in J,\ |w|\le \rho=1/84\). This is a mathematical continuation of the same finite-dimensional polynomial integrals; it is not a new physical mass prescription. The free thermal Wilson mode has singular gap >1/21 at real m; the complex scalar perturbation shrinks it by at most \(\rho\). Thus throughout this halo \(\|D_0(z)^{-1}\|<28\) and \(|P_0(z)|\ge28^{-n}\), with \(P_0(z)\) the original oriented central Pfaffian polynomial. On arbitrary links \(\|D_W(U,z)\|\le |4+z|+4<9\) by the original paired shifts. All source minors and the vacuum are holomorphic polynomials in z. A leading \(a_j(z)\) obtained from the free complete cofactor divided by \(P_0(z)\) has no pole in the halo and agrees with the same source formula on its real part. In particular one does **not** assume the full complex compact integral nonzero.

Write the raw analytic remainders in common denominator units, not using complex normalized expectations:

$$
 E_Z(z)=\frac{Z(z,g)}{K_N P_0(z)g^{D0}L}-1,\qquad
 E_j(z)=\frac{\mathcal N_j(z,g)}{K_NP_0(z)g^{D0}L}-a_j(z).
$$

Here K_N is the original exact angular/radial vacuum factor. The same staged estimates give uniform absolute bounds \(C_v^c/L\) and \(C_s^c/L\) on these analytic functions, with the following conservative constants:

$$
 C_v^c=310+252^n C_{\rm co}/K_N,\qquad
 C_s^c=2\cdot 10^{70}N^8 252^n
        +24\cdot2^{D0}C_{\rm co}N^8 252^n/K_N.
$$

For clarity the rechecking of the real ledger on complex mass is as follows:

1. **Vacuum:** no phase argument is needed on the halo. The source action and Haar are unchanged. In the central ratio, expand the analytic branch of \(\frac12\operatorname{Tr}\log(I+D_0(z)^{-1}(D_W-D_0))\), justified uniformly by the same near-identity operator norm. The linear color trace remains exactly zero even for complex z. The quadratic bound becomes \(301728 V R^2\) (use the free inverse norm 28 instead of 21, such that the two operator constants are 112 and 224). In the Haar-plus-Pfaffian Gaussian ledger this still gives price <2e−7 and absolute central ratio <2, so the same unlogged central constant 310 holds by absolute comparison. Exterior normalization uses \(9^n/|P_0(z)|\le252^n\), with no sign asserted.
2. **Retained central annulus sources:** exact original clover Taylor depends on gauge variables only. The cofactor estimate uses complex skew polynomial degree and its Cauchy circle, not positivity or a pointwise inverse. At complex z the same real-link interpolation operator cap <9 is valid and \(|P_0(z)|\ge28^{-n}\) changes 189^n to \(A=252^n\). All main source/Haar/action/normal-model terms in the staged source ledger are absolute bounds; their coefficients are unchanged when paid in units \(N^8A\). The original shape moment estimate \(\mathbb E(1+\|v\|+\|y\|)^8<10^{45}\) is mass-independent.
3. **Actual omitted source pieces:** if an earlier bound is phrased with positive real \(P_m\), replace it here by a direct modulus estimate. On the full central chart \(|F_p|/g\le5(\|v\|+\|y\|)\) in annular units, so after absolute cofactor contraction, \(N^{q_i}|A_i|/(g^2|P_0(z)|)\le3600N^8A (1+\|v\|+\|y\|)^2\) there. The outer r interval integrates to <2 and the excluded Y strip pays the additional Gaussian moment and radial factor <1. With density ratio <2 and full model mass ratio <4, both cost together less than \(10^{51} N^8 A\) per unlogged central unit \(J_0Gg^{D0}\). Inside r<sqrt(g), true perpendicular geometry gives \(rz_\perp/g\le\sqrt3\), so \(|F_p|/g\le10(1+\|y\|)\) (here z_\perp is a **gauge** variable, unrelated to the complex mass). The crude four-constant-ball core bound \(32V^3/81<10^{20}\), and \(\mathbb E(1+\|y\|)^2<10^{10}\) on the full Gaussian, give core cost <\(10^{35}N^8A\). These crude replacements are still below the retained central coefficient \(10^{70}N^8A\). Relative Gaussian mass/angles and both actual shifted sinks remain unchanged.
4. **Exterior sources:** the absolute clover-local quadratic source bound \(|A_j|\lesssim S_W \|{\rm cofactor}\|\) applies to complex z by the same minor bound, and exact Wilson power \(S_W e^{-S_W/g^2}\le(2/e)g^2 e^{-S_W/(2g^2)}\) pays its g^(-2). This is the original entire-chart complement bound at the tilted g. No physical pointwise real inverse or sign is used.

This verifies a **uniform analytic comparison on a full disk around every m in J**, not a formal derivative of a real asymptotic statement. The leading match on the halo follows by analytic continuation of the finite original free contraction. Its central normalization \(K_NP_0(z)\) is never replaced by its value at a different mass.

## Explicit finite-g monotonicity and uniqueness

Use the named interval

$$
 0<g\le g_1:=\min\{r_*^2,\exp[-10^5\max(C_v^c,C_s^c)]\}.
$$

Then \(|E_Z|,|E_j|\le e=10^{-5}\) on every disk, and Cauchy gives |E_Z'|,|E_j'|≤84e on the real center of each. In particular the true original signed real Z is positive. Differentiate the real quotient \(C_j=(a_j+E_j)/(1+E_Z)\). The exact elementary budgets are

$$
 |C_j-a_j|\le 204 e/(1-e)<0.003,\qquad
 |C_j'-a_j'|
 \le \frac{84e+2000e}{1-e}
       +\frac{(203+e)84e}{(1-e)^2}<1/5 .
$$

Thus \(|C_j|<204\), the determinant or numerator value perturbation is <2.437, and either corresponding first mass derivative perturbation is \(<4[(1/5)204+2000(0.003)]=187.2\) in the weak non-strict budget (the component inequalities themselves are strict). Consequently on the **actual** real fixed-bare interval,

$$
 7955<\mathcal D(C)<8398,\quad
 |\mathcal H(C)|<744,\quad
 |\mathcal D(C)'|<27700,\quad
 \mathcal H(C)'>289800 .
$$

The original normalized physical mass therefore has true finite-bare lower slope

$$
 F_m
 >\frac{289800}{42\cdot8398}
     -\frac{744\cdot27700}{42\cdot7955^2}
 > 4/5 .
$$

The full-probe prior outward endpoint values satisfy H leading <−41 at −1/2592 and >91 at 0. The finite value perturbation <2.437 retains their signs, and positive denominator retains the physical mass signs. Continuity plus \(F_m>4/5\) now establishes a **unique transverse original fixed-bare root in J** for every g in the displayed named interval. No derivative of a terminal output was used; the terminal-coupling bracketing and fixed-output cross correction are still missing. A claim about practical g or uniform large N would be a different theorem.

Run additionally: python3 -I -B ward_N42_mass_slope_budget_fixture.py

This checks the complex-halo safety inequalities and exact rational error propagation but does not substitute for any independently unaccepted actual-chart/source lemma.
