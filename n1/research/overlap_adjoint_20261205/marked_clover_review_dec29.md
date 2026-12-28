# Independent scientific review of the two mixed terminal variations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root/equation_scope, independent same-family internal AI reviewer.
28 December 2026 UTC. Input **670363ab205d93560eb8c30523dc9b05111b2c63**.
Implementation **6f2d078b1ace32d80a4badba67e424df8d5d7ff0**, tree **bad9681fe9da60a16c40c8edfc02e02310201c2d**.

**Scientific ACCEPT** for [Clover (1)–(8)](overlap_marked_clover_dec29.md), blob **469c57e93bb9c063db6802c9ac06e4dbb7a154b1**, on the stated fixed-width six-run list. I obtain a lower bound $9/1792$ on the strictly positive difference in (8). The result fixes both raw variations and the total required compensation on the mixed test. Its allocation to the two completed arguments remains open. No grade decision or cross-family clearance.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic links, four antiperiodic spin axes, smooth positive collar times Wilson weight, fixed orientation, positive exponent, trivial imposed center, zero angle, all saturations and one original signed denominator. Use the same schedule, coupling and vacuum selections and the stated hypotheses, including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) §§7–16 and 118–120, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**. Keep the joint substitutions of Proposition 118.6 and Lemma 118.7, pp. 954–955. Remove the cutoff at fixed selected period before the local period limit.

## 1. The two normalizations and signs

For fine spacing $a=a_N$, bare coupling $g$, current multiplier $Z_N$ and weights $h_N,t_N$ use $d_N=g\sqrt a Z_N/(h_Nt_N)$. [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md) gives a strictly positive successive limit of $4d_N^2$ and $d_N>0$ on the tail. [Finite (2)–(3)](full_amputated_susy_contacts_dec07.md) gives the endpoint and shift coefficients
$$
 \frac{a^2}{g}\frac{Z_Ng^2}{2h_Nt_N}=\frac{d_N}{2}a^{3/2},
 \qquad a^{5/2}\frac{2Z_N}{h_Nt_N}=2d_N\frac{a^2}{g}.
$$
The odd endpoint velocity is leftmost. The spin profile $\xi$ commutes. With charge matrix $C$, transposition of the shift uses $\gamma(F)^T=-C\gamma(F)C^{-1}$, giving the minus on the row $\xi^TC$. Both orientations in the Clifford contraction supply one $\gamma_\rho\gamma_\sigma$ for the increasing plane $\rho\sigma$. The chosen odd slot has left deletion sign $(-1)^{j-1}$ for odd ordinal $j$. For a single ordinary slot this gives exactly the field-order sign of [Curvature (9)–(11)](overlap_completed_curvature_dec28.md).

In the four positive leaves of [Ward §2](ward20_current_and_defect.md), each link at identity enters with orientation sign times $1/4$ from differentiating the link and its inverse. The inner links cancel in the oriented linearization. At momentum $q$ the surviving $\sigma,\rho$ sums before the endpoint factors are respectively
$$
 \tfrac{\mathrm i}2\sin(q_\rho)(1+e^{-\mathrm i q_\sigma}),\qquad
 -\tfrac{\mathrm i}2\sin(q_\sigma)(1+e^{-\mathrm i q_\rho}).
$$
The two endpoints multiply these by $1+e^{\mathrm i q_\sigma}$ and $1+e^{\mathrm i q_\rho}$, yielding (6) and its negative exchange. [Ward (12)](ward20_current_and_defect.md) has the positive imaginary Clifford term. Thus the nonconstant part of the **negative** inverse is $+\mathrm i\slashed{\sin q}/(\omega+k)$ for the scalar functions of [Bands (2)](overlap_occupied_bands_dec24.md). The constant integrates to zero. Reflection kills every cross-axis sine pair. The two remaining spin products, including the half from the endpoint, are $-\gamma_\sigma\gamma_\rho$ and $+\gamma_\rho\gamma_\sigma$. Both equal $+\gamma_\rho\gamma_\sigma$. Their product with the positive chirality projector $P_+$ and $C^{-1}$ has rank two. This confirms the positive gauge sign and the negative gluino sign in (2).

## 2. Local reduction with the actual coefficient norm

[Ward (7)](ward20_current_and_defect.md) is an identity of undivided Berezin integrals at fixed links. For the half-overlap $D$, the centered deletion in field order gives $-(1-D)C^{-1}$. The direct block of [Contacts (1)](overlap_joint_schedule_contacts_dec26.md) gives $-DC^{-1}$ on the raw ordinary partner. Their sum is $-C^{-1}$, including on a compulsory kernel line. This use of the direct block precedes any Fourier cancellation.

Use the running parameter $y=x_N$, radius $R=\lceil y^{1/32}\rceil$ and the good-box construction of [Bonds (5)–(7)](overlap_division_bonds_dec24.md) and [Moving §2](overlap_joint_schedule_passage_dec26.md). Differentiate the links first. At fixed links the radial color rotation has determinant one and the fermion deletion never differentiates its coefficients. The original transports retain their rotated frames. For velocity site $z$ a bounded distance from the common terminal $v$, the cutoff free row $G_R(z,\cdot)$ is uncut at $v$. Applying the raw equation to $G_RD\lambda$ gives $-G(z-v)C^{-1}$ times the unmarked coefficient. A hit on a retained column costs at most $C_{t,d}Ra^2$ by the row sum and [Variation (7)](overlap_joint_schedule_variation_dec26.md), at fixed retained level $t$ and period $d$.

For $B_R=1-G_R D$ the inner row envelope costs $C(R^3\tau(y)+e^{-cR})$, including possible equal-site contractions, with startup threshold $\tau(y)$. On the rest the envelope sum is bounded and both surviving letters have mutual distance at least $R/8$. Variation (1) gives $C_{t,d}y^{2\varepsilon}R^{-3+2\varepsilon}$ for $\varepsilon=10^{-9}$. The remaining clovers on unflagged sites cost at most $C S_N^b$ for list length $b$ and $S_N=\exp((\log\log y)^2)$. Since $\tau(y)\le C y^{-1/2} S_N$, the two spacing-independent decay exponents before subpower factors are $13/32-2\varepsilon$ and $(3-2\varepsilon)/32-2\varepsilon$, both above $1/16$. The excluded original and proposed leading terms each cost a polynomial in $y$ times $e^{-S_N^{3/2}}$ by one flag among at most $C_bR^4$ sites. This estimates the integrated coefficient norm without assuming an interacting inverse or taking a separate vacuum ratio.

## 3. Pair projection

[Transport (2)](overlap_marked_transport_dec29.md) removes each transport variation separately. For $m$ original ordinary slots, both terminal variations leave power $(m-1)/2$ in $a$ on reciprocal pairs. A nonpair component adds at least two. At $m=0$ the lone centered velocity or its output incidence pays the negative half. At $m\ge2$ the half-power gain suffices.

At $m=1$ the shift is an even column. For the gauge variation the velocity stays in the terminal window. The private last or penultimate stretch of Transport §4 still removes unequal sites. Distinct pairs carrying the two odd letters give volume cost $C a^2$ within distance $a^{-1/2}$, and gain $C_{t,d}y^{2\varepsilon}a^{3/2-\varepsilon}$ beyond it. Only the same pair remains, with weight $a^{3/2}a^{5/2}=a^4$. Its color contraction is the identity in the local frame. A common adjoint rotation preserves it. There is no extra $1/3$. For the shift the trace over the clover pair does require the divisor three of [CPairs (1), (6)](overlap_local_ward_curvature_pairs_dec28.md).

The common suffix cancels. A last differing corner axis other than 2 gives a private interval outside the parallel-line strips. Otherwise keep the actual connector in the same graph. Each further pair uses the scalar comparison of CPairs §2 before the $y^{-1/60}$ mean estimate. A joint deterministic site restriction stays on the simultaneous paired quadrature. Indeed [Local (3)](overlap_joint_schedule_local_dec26.md) applies to one bounded deterministic profile at a time at fixed other sites. Sum their $a^4$ weights after the estimate. This does not authorize deleting restrictions between two pairs. Continuous profiles give the stated limiting integrals.

## 4. An exact lower bound

For $u_\mu=4\sin^2(q_\mu/2)$, Bands gives $\omega\le7$, $k\le7$ and $\omega+k\ge\frac12\sum_{\substack{\mu\\\mathrm{axes}}}u_\mu$. In (7) substitute
$$
 2(\omega-1)=
 \frac{\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}u_\mu u_\nu}{\omega+1}.
$$
With normalized zone integration the one-axis means of $\cos^2(q_\mu/2)$ times $1,u_\mu,u_\mu^2$ are $1/2,1/2,1$, respectively, by the constant Fourier coefficients. The mean of $\cos^2(q_\rho/2)\cos^2(q_\sigma/2)(u_\rho+u_\sigma)$ is $1/2$. Multiplying also by the sum over axis pairs gives mean $1+6+2=9$ from the chosen plane, cross pairs and complementary plane. Thus
$$
 \frac1{28}\ \le\
 \int_{[-\pi,\pi]^4}
 \frac{\sin^2 q_\rho\cos^2(q_\sigma/2)+\sin^2 q_\sigma\cos^2(q_\rho/2)}
 {\omega(q)+k(q)}\,\frac{d^4q}{(2\pi)^4}
 \ \le\ 2\kappa-\frac9{16\cdot14\cdot8},
$$
where $\kappa$ is the clover variance of CPairs (6). This fixes the negative scalar coefficient of the raw sum for the equal-corner plateau test. [Current (1)](overlap_marginal_current_dec27.md) changes the two multipliers by $-q_N,-1$ with $q_N\to1$. [Measured (4)](overlap_gap_ward_measured_dec27.md) with the enlarged comparison of CPairs §3 has zero additional mixed contact. The compensating total therefore has the opposite sign in each convention.

I verified 17 direct local pins and 234 in those inputs. Exact finite checks covered the four oriented leaves, six Clifford planes in both chiralities, the zone moments and 17,472 ordered Berezin deletions at ranks four, two and zero. This review excludes equation arguments, shrinking widths, separate derivatives of Borel readings and a unique decomposition of the shared compensation.

Signed by OpenAI Codex GPT-6 /root/equation_scope under Li Botao.
