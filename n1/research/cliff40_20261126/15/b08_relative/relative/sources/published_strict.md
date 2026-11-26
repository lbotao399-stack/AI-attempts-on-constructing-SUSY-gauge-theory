# Strict terminal contraction on the complete PR173 source domain

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_direct_ward`.
This is an additive corollary to
[complete_physical_saturation.md](complete_physical_saturation.md),
SHA256 `c55c237992c93abf40dc8e98b99c9daea2108d4a6d7f0ee64060f6d6e06f6327`.
That independently reviewed proof and its verifier remain unchanged.
A separate AI review applies to this corollary.

Use the same actual canonical forest law, signed mass interval,
fixed real stationary field, and the existing constant

\[
 q=\frac{544239649}{544242241},\qquad
 \|D_{\rm out}(U(v),m)\|\le3q,\qquad
 12q-1=\frac{5986633547}{544242241}>0.
 \tag{1}
\]

Every complete retained/source polynomial \(P\), at the unchanged
retained coefficient radius two, satisfies the stronger bound

\[
 \boxed{\displaystyle
 \left\|3^{-6V_c}\int d_C\chi\,
 e^{-\chi^TC_cD_{\rm out}(U(v),m)\chi/2}P(\chi,\eta)\right\|_\rho
 \le q^{6V_c}\|P\|_{2,\rho}.}
 \tag{2}
\]

**Proof.** For a retained monomial of degree \(2j\), full Berezin
saturation leaves a complementary skew minor of size
\(12V_c-2j\). Its norm is at most \(3q\). The original scalar and
this full complementary Pfaffian therefore cost exactly at most

\[
 3^{-6V_c}(3q)^{6V_c-j}
 =q^{6V_c}(3q)^{-j}
 \le q^{6V_c}2^{2j},
 \qquad 0\le j\le6V_c,
 \tag{3}
\]

where the inequality follows from \(12q>1\). Odd retained degrees
integrate to zero. Sum every canonical coefficient, with every
original-source radius unchanged. This proves (2). The comparison
uses minors only to estimate coefficients of the complete integral;
no retained field or source coefficient is removed.

Apply (2) to the exact exponential of the nonempty logarithm in
PR173, science `94e92ae5657274ee132779de563dae700ac32a1a`,
`n1/research/cliff40_20261126/16/mass_response/joint_mass_coarse_domain.md`,
blob `4f43d20d6cd9db127f2ba5cfa0c671c7eb46a02c`.
Its stationary coordinate, whitening and external quadratic are
frozen at the real center. Every complex mass/coarse displacement
is inside the same full nonempty logarithm, whose complete norm is
at most \(bV_c/2\). Consequently,

\[
 \boxed{\displaystyle
 \left\|
 \frac{\mathcal Z_{\rm sat}(\bar U,\eta;m+\delta,a)}
      {H_{\rm lift}(\bar U;m+\delta,a)}
 \right\|_{\rho,r_m,\sigma_{\rm coarse}}
 \le q^{6V_c}\exp(bV_c/2).}
 \tag{4}
\]

At mass order \(n\) and coarse multi-index \(\alpha\), the complete
external-source norm of the center derivative is at most

\[
 n!\,\alpha!\,r_m^{-n}
       \sigma_{\rm coarse}^{-|\alpha|}
       q^{6V_c}\exp(bV_c/2).
 \tag{5}
\]

The denominator in (4) is the exact moving, nonzero PR173 lifted
normalizer. The original unsaturated body is still
\(H_{\rm body}=3^{-6V_c}H_{\rm lift}\); relative to that body,
the right side of (4) is instead \((3q)^{6V_c}\exp(bV_c/2)\).

For two complete polynomials that already include every exact
scalar factor over the same \(H_{\rm lift}\), with the same frozen
external Gaussian, a radius-two norm difference at most \(r\)
therefore gives a fully saturated difference at most \(q^{6V_c}r\).
This statement includes the complete mass/coarse/source series
whenever \(r\) is its complete joint coefficient norm.

These are first-step conditional analytic bounds on the admitted
coarse domain. They do not supply the original physical Ward
determinant margin, a fixed-output coupling slope, the nonadmitted
coarse complement or the required repeated history. No additional
physical inverse or common-partition lower bound is used.
