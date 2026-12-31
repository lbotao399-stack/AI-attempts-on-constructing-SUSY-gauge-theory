# Actual mass-source analytic disc and all-order relative connected coefficients

Local research result for Issue #138 / C15, Wilson–Majorana, assigned PR #274 input `02772c7d56e2b3d85d3972703c3eb7b7e15a5421`. Human workstream owner: Renko6626. Written by a separately delegated OpenAI Codex mathematical agent and audited by the coordinating and separate review agents. Last checked: 2026-12-02 (Asia/Shanghai). This file is a proof for independent audit, not a milestone claim. No remote write or change of regulator, physical source radius, denominator, likelihood, or tag is made.

## 1. Precisely bounded result

Use the actual first elementary bare `L=3`, `W=0`, real target `V=I` stage, the original all-shortest-path raw block average `Q`, the original root-fixed forest slice, every eligible period and its AP thermal signs, and the same real signed mass `|m| <= gamma=1/108`. Fix the original patch, branch cutoffs, collar geometry and positive pin penalty as in the joint-alarm theorem. Let `nu_I` be the original positive scalar conditional law at **zero source**, including the physical oriented Pfaffian and the complete tag sum. No source-dependent probability measure is introduced.

Put

\[
 M=D_W(m)+Q^TQ,\quad M_0=M(U^\#(I)),\quad
 B_\delta=\sum_{y\in Y}\delta_yP_y,\quad
 F_\delta(U)=\frac{\operatorname{Pf}[C_f(M+B_\delta)]}
                         {\operatorname{Pf}(C_fM)},\quad
 \mathcal P(\delta)=E_{\nu_I}F_\delta,
\]

where `Y` is any finite set of fine sites and `P_y` is its actual rank-twelve spin-colour projector. Write `F^0_delta` for the same Pfaffian ratio at the deterministic replica and the **same** mass. This is the original commuting mass source, with the positive sign in `M+B_delta`; the sign in the original action and its Berezin convention have already been accounted for by that matrix shift. The numerator is a polynomial of degree at most six in each `delta_y`; all coincidences and saturation terms remain present.

Set

\[
\begin{gathered}
 u=\gamma^{-1},\qquad R_*={\gamma\over32},\qquad
 U_*={32\over31\gamma},\qquad \ell=4,\quad d_*=8+2\ell=16,\quad
 a_*={8+5\ell^2\over3}={88\over3},\\
 A_*=6(U_*^2a_*+U_*^3d_*^2),\qquad
 C_*={31\over19}A_*,\qquad
 K_\epsilon=4\cdot3^4(K_0+K_1).
\end{gathered}                                                    \tag{1}
\]

Here `K_0,K_1` are exactly the explicit fixed-stage constants in the original `posterior_mass_alarm_shell.md` (7), reproduced in §7 below. They do not depend on the volume, mass in the admitted cap, or source window. For every `beta >= 1` in that source's domain,

\[
 \sigma^2:=\sup_X E_{\nu_I}\epsilon_X^2\le K_\epsilon/\beta.       \tag{2}
\]

**Theorem.** On every eligible finite torus and every finite `Y`, for every complex mass vector with `t=||delta||_1 <= R_*`,

\[
 |\mathcal P(\delta)-1|\le {6\over25},\qquad
 |F^0_\delta-1|\le {6\over25},\qquad
 |\mathcal P(\delta)|,|F^0_\delta|\ge {19\over25}.                \tag{3}
\]

Both scalar logarithms therefore have the unique analytic branches normalized to zero at the origin. Their difference satisfies

\[
 \boxed{\mathcal H(\delta):=\log\mathcal P(\delta)-\log F^0_\delta,
 \qquad |\mathcal H(\delta)|\le C_*\sigma^2\|\delta\|_1
                \le {C_*K_\epsilon\over\beta}\|\delta\|_1.}     \tag{4}
\]

The analytic domain and constants are uniform in total volume and the number and positions of marked sites. Equation (4) controls the **complete mass-source connected log relative to the same-mass flat replica**, including every Taylor order. It does not infer higher cumulants from pair mixing. It does not supply spatial decay or an unrestricted source-root sum. In particular it is valid without a short-distance restriction because it only bounds the amplitude on an `ell1` source ball.

This advances the supplied `centered_physical_source_reference.md` §5, which explicitly left a zero-free analytic mass domain open and only controlled each fixed Taylor truncation. The supplied alarm note proves (2) and its weighted twirl lemma, but does not contain (3)–(4) or the resulting all-order analytic coefficient bounds.

## 2. Finite-rank analytic branch and physical orientation

For every real compact gauge configuration the actual gap gives `Re M >= gamma I`; hence `||M^-1|| <= u`. Since the orthogonal site projectors are disjoint,

\[
 \|B_\delta\|=\|\delta\|_\infty\le t,\qquad
 \|(M+sB_\delta)^{-1}\|\le {1\over\gamma-s\|\delta\|_\infty}
                      \le U_*\quad(0\le s\le1).                \tag{5}
\]

The estimate follows either by a Neumann inverse or by the real-part gap; it is valid for complex `delta`. The identical statement applies to `M_0`. Only the insertion matrix is complexified. All integration remains in the original real compact gauge domain with the unchanged `nu_I`.

On `||delta||_infty < gamma` define

\[
 L_\delta(U)={1\over2}\operatorname{Tr}\log(I+M^{-1}B_\delta)
 ={1\over2}\sum_{k\ge1}{(-1)^{k+1}\over k}
                    \operatorname{Tr}(M^{-1}B_\delta)^k.        \tag{6}
\]

For a finite window this series is absolutely convergent: `||M^-1 B_delta|| < 1` and
`||M^-1 B_delta||_1 <= 12 u ||delta||_1`, where the subscript on a matrix is nuclear norm. It has no volume factor. `C_f(M+B_delta)` is still skew under transpose because the original local mass insertion preserves that relation. Squaring the physical Pfaffian quotient gives `det(I+M^-1 B_delta)=exp(2L_delta)`. At the origin both the quotient and `exp L_delta` equal one. Their analytic nonzero ratio has square one on the connected source domain, and hence equals one identically:

\[
 F_\delta=e^{L_\delta}.                                        \tag{7}
\]

This argument fixes the Pfaffian branch by the original orientation rather than choosing a new square root separately at each source. In particular

\[
 L_\delta=\int_0^1\sum_y\delta_yq_y(s\delta)\,ds,\qquad
 q_y(\zeta)={1\over2}\operatorname{Tr}[P_y(M+B_\zeta)^{-1}].     \tag{8}
\]

The factor `1/2` and the rank twelve are literal. Equations (5), (8) give

\[
 |L_\delta|,|L^0_\delta|
 \le {6ut\over1-u\|\delta\|_\infty}\le {6\over31}.             \tag{9}
\]

For `0<=x<1`, `exp x <= (1-x)^-1`, so `exp(6/31) <= 31/25` and
`|F_delta-1| <= exp(6/31)-1 <= 6/25` pointwise. Positivity and normalization of the unchanged real conditional law now give (3). This proof of absence of zeros needs no large-`beta` approximation.

Multiplication of `F_delta` by the original density cancels its fine-Pfaffian denominator exactly. Thus `P(delta)` is precisely the original source numerator divided by its zero-source scalar denominator. Restoring the later coarse Berezin and gauge integrations retains the original signed terminal denominator; no estimate on that final denominator is asserted here.

## 3. Quadratic cancellation with a bounded invariant multiplier

Let `D=M-M_0`, and for a bounded complex scalar `w(U,k)` invariant under simultaneous constant colour conjugation set

\[
 t_w=\sup_X E_{\nu_I}(|w|\epsilon_X^2).
\]

The actual alarm source's weighted twirl argument gives

\[
 \|E(wD)\|\le a_*t_w,\qquad
 E(|w|\|Dv\|^2),\ E(|w|\|D^*v\|^2)
       \le d_*^2t_w\|v\|^2                                    \tag{10}
\]

for every **deterministic** fine vector `v`. A short derivation is included to make the complex-source extension auditable.

At `V=I`, each original tagged scalar density is unchanged by one simultaneous colour conjugation. The forest drape commutes with it. For each actual adjoint rotation or path product `O`, the weighted twirl is scalar and

\[
 E[w(O-I)]={I_3\over3}E[w(\operatorname{tr}O-3)],\qquad
 3-\operatorname{tr}O=\|O-I\|_{\rm op}^2.
\]

Thus one Wilson hop has weighted mean error at most `t_w/3`; summing the eight actual signed hop projectors costs `8t_w/3`. A within-cell path of length at most `ell` has defect at most `ell epsilon_X` and weighted mean error at most `ell^2 t_w/3`. The raw `Q` is its actual convex path average, not one orthogonal transport. For `J=Q-Q_0`, expand

\[
 Q^TQ-Q_0^TQ_0=J^TQ_0+Q_0^TJ+J^TJ.
\]

The first two terms cost `2 ell^2 t_w/3` and the last costs `ell^2 t_w` by the positive `|w|` vector estimate. This is `a_*`. The same actual path telescoping estimate bounds the deterministic-vector RMS of `J` and `J^*` by `ell sqrt(t_w)`. Write the Gram difference as `Q^T J+J^T Q_0`, use contractivity of `Q,Q_0`, and include the eight Wilson hops and their adjoints to obtain `d_*=8+2ell`. No gauge independence is involved; AP signs have absolute value one and remain in the actual matrix.

Now fix any complex mass vector `zeta` in the ball. Let `R_zeta=(M+B_zeta)^-1`, `R^0_zeta=(M_0+B_zeta)^-1`. The source shift cancels in the difference of the two inverse matrices, so the exact identity is

\[
 R_\zeta-R^0_\zeta
   =-R^0_\zeta D R^0_\zeta
       +R^0_\zeta D R_\zeta D R^0_\zeta.                       \tag{11}
\]

Apply (10) to the deterministic endpoint vectors `R^0_zeta v` and `(R^0_zeta)^*v`, and apply only the pointwise bound (5) to the middle random inverse. Cauchy–Schwarz in `|w|dnu_I` yields

\[
 \|E[w(R_\zeta-R^0_\zeta)]\|
 \le (U_*^2a_*+U_*^3d_*^2)t_w.
\]

Tracing the rank-twelve compression, with its factor `1/2`, proves

\[
 \boxed{|E[w(q_y(\zeta)-q_y^0(\zeta))]|\le A_*t_w.}            \tag{12}
\]

The same `w` occurs in both terms and every expectation. In particular no random vector has been inserted into a deterministic-vector estimate. The complex source has not changed (10), which is a statement about the original zero-source law and `D`.

For fixed `delta` let `Z=L_delta-L^0_delta` and choose `w=conj(Z)/|Z|` where `Z != 0`, and zero otherwise. The matrix mass perturbation is colour scalar at each site, so the two traces, `Z`, and this bounded measurable `w` are all invariant under the one common colour conjugation. Therefore it is an allowed multiplier. Since `|w|<=1`, `t_w<=sigma^2`. Using this **one fixed multiplier** in (8), for every `s` in the source line, gives

\[
 E|L_\delta-L^0_\delta|=E(wZ)
 \le A_*\sigma^2\sum_y|\delta_y|.                              \tag{13}
\]

Boundedness from (9) justifies interchanging the finite sum, line integral and expectation.

## 4. Actual connected-log estimate

For `a,b` in the disk `|a|,|b|<=6/31`, the line-integral identity for the exponential gives
`|exp a-exp b| <= exp(6/31)|a-b|`. Equations (7), (13) therefore imply

\[
 |\mathcal P(\delta)-F^0_\delta|
 \le {31\over25} A_*\sigma^2 t.                               \tag{14}
\]

The line segment between the two quantities in (3) lies in `|z-1|<=6/25`. The analytic logarithm on that disk has derivative of absolute value at most `25/19`. Integrating it along the segment proves (4), with precisely the constant in (1). The selected branch of `log F^0_delta` equals (6)'s `L^0_delta` because both are zero at the origin. Analyticity of `P` itself is elementary: it is a finite Pfaffian polynomial integrated against a fixed finite probability measure. Its coefficient functions are bounded on compact source sets by the compact real inverse bound.

## 5. All orders, source collisions and original weight corollaries

Expand the actual relative connected log as

\[
 \mathcal H(\delta)=\sum_{\mathbf a\ne0}c_{\mathbf a}\delta^{\mathbf a},
 \quad n=|\mathbf a|,\quad
 \partial^{\mathbf a}\mathcal H(0)=\mathbf a!\,c_{\mathbf a}.
\]

For a multiindex supported on any marked sites, use Cauchy radii
`r_y=R_* a_y/n` on its positive entries, or their strictly interior limits. Its torus lies in the `ell1` ball. From (4),

\[
 \boxed{|c_{\mathbf a}|\le C_*\sigma^2 R_*^{1-n}
                {n^n\over\prod_{a_y>0}a_y^{a_y}},\qquad
 |\partial^{\mathbf a}\mathcal H(0)|\le
 C_*\sigma^2 R_*^{1-n}
                {\mathbf a!\,n^n\over\prod a_y^{a_y}}.}       \tag{15}
\]

These constants depend on `n` but not on the total volume, relative positions, or number of unused sources. In particular

\[
 |\partial_{y_1}\cdots\partial_{y_n}\mathcal H(0)|
 \le C_*\sigma^2 R_*^{1-n}n^n
 \le C_*\sigma^2 R_*^{1-n}e^n n!.                              \tag{16}
\]

The first bound retains the sharper actual collision factorial. For a single site,

\[
 |[\delta_y^n]\mathcal H|\le C_*\sigma^2R_*^{1-n},\qquad
 |\partial_y^n\mathcal H(0)|\le n!C_*\sigma^2R_*^{1-n}.         \tag{17}
\]

Although `P` terminates at mass degree six per site, its log generally does not. Equations (15)–(17) include its complete repeated-site connected expansion rather than deleting degrees above six. For a fixed direction `v` with `||v||_1=1`, the coefficient of `z^n` in `H(zv)` obeys the same bound as (17) without `n!`, so the homogeneous Taylor series is geometrically controlled on every smaller `ell1` ball.

Here is a coefficient-norm statement at **unchanged** original mass weights. Let `Y` have `p` sites with positive weights `tau_y`, put `T=sum_Y tau_y`, and suppose the actual supplied weights happen to satisfy

\[
                       T<R_*={1\over3456}.                    \tag{18}
\]

No weight is reset to enforce this condition. Use `r_y=R_*tau_y/T` in multivariate Cauchy, sum the `binomial(p+n-1,n)` multiindices of degree `n`, and obtain

\[
 \boxed{\sum_{\mathbf a\ne0}|c_{\mathbf a}|\prod_y\tau_y^{a_y}
 \le C_*R_*\sigma^2\left[(1-T/R_*)^{-p}-1\right].}             \tag{19}
\]

For a single site this is `C_* sigma^2 tau_y/(1-tau_y/R_*)`. Zero weights can simply be omitted. Formula (19) is uniform in total volume for fixed tested window and original weights satisfying (18), and is `O(beta^-1)` by (2). Its explicit dependence on the tested window is essential. A prescribed finite hull factor for that one fixed window may be multiplied into (19); this does not perform a sum over translated or remote windows.

There is no claim here about the original odd weights `h,rho`, simultaneous retained/fine canonical odd sources, arbitrary original mass radii outside (18), spatially weighted higher hull sums, gauge determining supports, terminal complex germs, or later RG stages. The theorem is the commuting mass restriction of the original physical functional. The full physical hierarchy has additional acceptance requirements.

## 6. Optional pointwise shifted trace version

For an independent check of the cancellation mechanism, the source's pointwise trace argument also extends to this complex mass ball. `M_0+B_zeta` still equals a spin/site matrix tensored with `I_3`; its inverse has precisely the same colour structure. The shift is cell diagonal and does not affect propagation or `D`. For periodic nearest-neighbour cell distance `d`, let

\[
 \alpha=\log(1+\gamma/32),\quad K=4/\gamma,\quad
 d_{**}={3\over2}81^2[8+(2\ell)^2],\quad
 H_b=\sum_{j\ge0}(2j+1)^4e^{-bj}.
\]

Conjugation by `exp(alpha d(.,F))` changes only the eight Wilson shifts and costs at most `8(exp(alpha)-1)=gamma/4`. Equation (5) has gap at least `gamma/2`, so both shifted inverses obey
`||E_X R_zeta E_Y||,||E_X R^0_zeta E_Y|| <= K exp(-alpha d(X,Y))`.
For the actual `D`, the source's block bounds remain

\[
 D_{XY}=0\ (d(X,Y)>1),\quad
 \|D_{XY}\|\le d_*\epsilon_X,\quad
 \|\operatorname{tr}_{\rm col}D_{XY}\|\le d_{**}\epsilon_X^2.
\]

The last inequality follows termwise from the trace of each genuine adjoint path product, including the product of the two raw path averages in `Q^TQ`; no false orthogonality of an average is used. In the linear term of (11), both flat propagators are colour scalar, so its colour trace can be taken directly on `D`. The trace on the four spin components costs `4/2=2`. For its quadratic term use the two endpoint ranks `12/2=6`, both resolvent bounds, and `2epsilon_X epsilon_Z <= epsilon_X^2+epsilon_Z^2`. Counting at most `81` neighbouring cells at each `D` is conservative for nearest-neighbour distance. Exactly the triangle and shell calculation of the supplied pointwise note gives

\[
 |q_y(\zeta)-q_y^0(\zeta)|
 \le C_{\rm pt}\sum_Xe^{-\alpha d(\pi(y),X)}\epsilon_X^2,       \tag{20}
\]

\[
 C_{\rm pt}=162K^2d_{**}e^\alpha
       +6K^3d_*^2\,81^2 e^{2\alpha}H_{\alpha/2}.
\]

This is valid for every real compact gauge field and every complex mass vector in the ball. It gives (13) independently with the larger constant `C_pt H_alpha` in place of `A_*`. In the second term, writing `r_X=d(pi(y),X)` and `P=r_X+d(X,Z)+r_Z`, one uses `P>=2r_X` and `P>=d(X,Z)` to get
`alpha P >= alpha r_X+(alpha/2)d(X,Z)`. Symmetry in `X,Z` justifies the quadratic-defect replacement. This check makes explicit why a complex **colour-scalar** mass shift preserves the cancellation; a general colour-valued source would not satisfy this step.

## 7. Pins, constants and verification status

The read-only local supplied packet is the evidence inspected here. **All five current recipient notes below were supplied from the assigned PR #274 head `02772c7d56e2b3d85d3972703c3eb7b7e15a5421`.** Older input revisions mentioned inside a note describe that note's research inputs; they are not asserted to be revisions at which the note itself already existed. Local filenames start with `n1__research__cliff40_20261126__04__renko_november_generated_admission__`.

* [Joint alarm and weighted twirl](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/posterior_mass_alarm_shell.md), equations (1), (7), (9), and “Consequence for the original commuting mass”: supplies (2), (10), and all-tag uniformity.
* [Centered physical source reference](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/centered_physical_source_reference.md), physical normalization, (1)–(2), (4)–(6), §5: explicitly identifies the previously missing analytic zero-free mass domain.
* [Pointwise quadratic mass trace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/pointwise_quadratic_mass_trace.md), §§1–3: supplies the actual path colour trace and local block structure used in §6.
* [Actual mass covariance reduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_mass_covariance_reduction.md), (15)–(17): the Pfaffian ratio, complete mass Hessian, and same-mass reference decomposition.
* [Weighted source-root hull](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/weighted_root_hull_note.md), (14)–(22): the original zero-shift mass moment, trace/exchange Hessian and unchanged source-weight convention.
* [Original physical local mass convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L69-L94), recipient `0990c20ef270141628cdc9ca697c9189cbf3075d`, (2)–(3), lines 69–94.
* [Actual gap and orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md), recipient `a901387556ac578738baa8c5e0c5360bcc865656`, (4)–(13), (20); [raw Q and AP Wilson hops](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md), same revision, §§1–4.
* [Full original likelihood/noise](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L33-L72), `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`. No donor Dirac theorem is imported as a Majorana statement.

For completeness the alarm constants are specified without an unnamed asymptotic constant. With that source's fixed-stage `s,A_0,B_0,C_*^alarm`, let

\[
 q=1+(2A_0B_0)^{-1},\quad h_i=(8s(i+1)+1)^4,
\]

\[
 K_0=4A_0\sup_{i\ge0}q^{-i}
   [C_*^{\rm alarm}(4si+1)^4+h_i+i+1],\qquad
 K_1=4A_0\sup_{i\ge0}q^{-i}h_i.
\]

The alarm source defines `s=2(J+10)L+10`, `v=(2s+1)^4`, `A_0=av`, `B_0=bv`,
`a=16L^4(A^2+1/p)`, `b=48L^4+2p(L+4D_P)^2`,
`C_*^alarm=L^4[4B_0+486 log(10/gamma)+4 log max(1,24G)]`,
`G=pi^(5/2) A_0^(3/2)/2`, with its original lasso constants `A,D_P` and patch cost. Each supremum is finite and may be replaced by the explicit bound from
`sup_i (i+1)^4/q^i <= 24(1-1/q)^(-5)`.

Native `lean` and `lake` commands were not present when inspected. No Lean proof is claimed. The analytic, matrix-norm, probability and infinite-degree estimates above are the written proof; finite exact checks cannot certify their uniform physical hypotheses.

Executed `python -I -B outputs/verify_mass_analytic.py`, exit code 0: **384 exact checks passed**. Gaussian rationals `a+ib`, with both parts exact fractions, check 40 nonnormal two-defect inverse identities with complex diagonal source shifts; 20 original-orientation and common-orientation-reversal Pfaffian ratios with rank twelve per site; 320 Taylor coefficient identities through degree eight between the full six-pair Pfaffian moment and `one-half trace log` (including terms beyond a single site's saturation); and four rational majorants for the analytic-disc constants. No floating-point tolerance is used. These fixtures are algebraic controls, not samples of the actual gauge posterior or proofs of its analytic bounds. The separate internal AI review is delivered as `higher_mass_native_review.md`; it is not external human refereeing.

The November source interface remains [QCD Runnel/Token.lean, Crop and Pack](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31-L76). `Crop` requires a common complex gauge domain, actual `LocalOn` determining support and gauge covariance, and `Pack` requires exact reconstruction and both row and column sums. The present mass-variable analyticity at fixed real `V=I` is a bounded source supplier; it does not prove those separate gauge-domain clauses or next-input membership.
