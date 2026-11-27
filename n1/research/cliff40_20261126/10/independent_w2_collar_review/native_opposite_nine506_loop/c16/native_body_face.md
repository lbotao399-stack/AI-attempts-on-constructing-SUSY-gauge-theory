# An actual quadratic body-contrast bound for the native reset

Human operator: **Li Botao**. Author: **ChatGPT, GPT-6 Astra Pro**,
terminal_normalization agent. Date: **26 November 2026 UTC**.
Task: [Cliff40-16 / Issue 150][issue], B08 and its C16 interface.
Repository input: `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
Branch: `work/150-b08-physical-response`.
This is a bounded Wilson–Majorana result using the literal October gauge
kernel. It does not complete either frozen milestone.

## 1. Exact statement and physical input

Let \(H_{\beta_W,m}(V)\) be the actual zero-coarse-Grassmann body after
the first ratio-three Wilson fermion integration and the actual tagged
October gauge integration. The complete retained/source polynomial remains
part of that same push, as specified in Section 6. The result is

\[
 \boxed{\quad
 \operatorname{contrast}(H_{\beta_W,m},V)
 :=\log H_{\beta_W,m}(I)-\log H_{\beta_W,m}(V)
 \le \beta_{\rm noise}\,\mathrm{penalty}
                \sum_e\mathrm{price}(V_e).
 \quad}                                                     \tag{1}
\]

The sum is over every positive coarse bond. In the defining representation
of \(SU(2)\), the original definitions give
\(\mathrm{price}(V_e)=1-\operatorname{Re}\operatorname{tr}_2(V_e)/2
=\mathrm{chord}(V_e)^2/2\). Thus (1) is quadratic in the actual coarse
chords, for arbitrary compact \(V\). Its constant has no lattice-volume
factor beyond the displayed sum.

The hypotheses are the original
\(S.\mathrm{patch.Branches}\ S.\mathrm{kernel}\ SU(2)\), the fixed actual
StepData and its tags, \(\beta_{\rm noise}\ge0\), and a positive integrable
incoming body invariant under simultaneous constant \(SU(2)\) conjugation.
No mixing, independence of links or tags, smoothness across the fine
branch tests, or small-coarse-field hypothesis is needed. The theorem
is valid for any such incoming body. The concrete first Wilson body below
satisfies the positivity and invariance hypotheses throughout the original
real mass cap. A later generated body must establish its own hypotheses.

Keep the physical Wilson convention
\[
 S_g(U)=\sum_p\left(1-\tfrac12\operatorname{Re}\operatorname{tr}_2 U_p\right),
 \qquad S_W=4S_g,\qquad \beta_W=4/g^2.
\]
The kernel parameter \(\beta_{\rm noise}\) is exactly the argument of
`StepData.noise`. No equality with \(\beta_W\), or with an extracted
output coupling, is inferred. If an actual history sets those parameters
equal, substitute that equality in every formula.

For the concrete \(48\to16\) block put \(V_f=48^4\), \(V_c=16^4\), and keep
the actual centered fermion map \(Q(U)\). With the original charge matrix
\(C\), the exact first lifted operator and scalar are
\[
 \begin{split}
 L(U,m)&=D_W(U,m)+Q(U)^\dagger Q(U),\\
 P_L(U,m)&=3^{-6V_c}\frac{\operatorname{Pf}(CL(U,m))}
                                      {\operatorname{Pf}(C)},\\
 H_{\beta_W,m}(V)&=\sum_t\int dU\,
 e^{-\beta_W S_g(U)}P_L(U,m)\,
 S.\mathrm{likelihood}(U,t)\,
 S.\mathrm{noise}_{\beta_{\rm noise}}
                  (S.\mathrm{prediction}(U,t),V).             \tag{2}
 \end{split}
\]
Here \(dU\) is the original product **probability Haar** measure. The
quotient by \(\operatorname{Pf}(C)\) records the inherited charge-normalized
Berezin orientation. A raw-Berezin convention retains that same common
constant in both evaluations before their ratio.

The [period-48 physical proof, equations (29) and (36)][first] gives
the gap and scalar formula. The [actual first-body proof in PR163][axis]
derives their positive Pfaffian orientation and floor. Together they give,
for every compact fine \(U\) and \(|m|\le1/2592\),
\[
 \operatorname{Re}L(U,m)\ge1/2592,\qquad
 P_L(U,m)\ge3^{-6V_c}2592^{-6V_f}>0.                           \tag{3}
\]
Its sign is the charge-compatible real homotopy sign, not an inference
from determinant positivity alone. We import that result with its
centered \(Q\), full spin/color space and thermal seam. We do not identify
\(L\) with a later effective matrix.

For brevity only, use the already employed kernel coefficient
\(k=\beta_{\rm noise}\,\mathrm{penalty}\). The actual noise is
\[
 S.\mathrm{noise}_{\beta_{\rm noise}}(Q,V)
   =S.\mathrm{penaltyZ}(\beta_{\rm noise},SU(2))^{-4V_c}
       \exp\!\left[-k\sum_e
                    \mathrm{price}(V_e Q_e^{-1})\right].      \tag{4}
\]
Every tag is retained and its likelihood is nonnegative; their sum is
one. Since \(0\le\mathrm{price}\le2\),
\[
 \begin{split}
 0<&\;3^{-6V_c}2592^{-6V_f}
       S.\mathrm{penaltyZ}^{-4V_c}e^{-8kV_c}
       \int e^{-\beta_W S_g(U)}\,dU\\
 \le&\; H_{\beta_W,m}(V)<\infty .                             \tag{5}
 \end{split}
\]
The original gauge integral and all normalizers remain in (5).
In particular the logarithms in (1) exist. This is positivity of the
first **body** before retained fermion integration. It does not assert
pointwise positivity of the full physical gauge marginal.

## 2. Global conjugation of the actual branches, tags and fermion factor

Fix one constant \(g_0\in SU(2)\), and conjugate **every** fine link by
\(g_0\), including links crossing periodic seams. The antiperiodic fermion
sign is central and unchanged. In this section a superscript \(g_0\)
denotes precisely this change of variables.

An ordered transport is conjugated by \(g_0\), since all adjacent factors
\(g_0^{-1}g_0\) cancel. Price and chord are conjugation invariant. Consequently
the literal declarations in [Patch.lean][patch] have the following
transformation laws, with the **same** site and bond tags.

1. Every axial transport is conjugated. Every `via` word with the
   conjugated frame is conjugated. Hence `score`, `usesMin`,
   `facesum`, `axialCost` and the full eligible-tag set are
   unchanged.
2. The map \(h\mapsto g_0 h g_0^{-1}\) preserves the center condition
   \(h(\mathrm{center})=I\), is a bijection on frames, and preserves the
   minimization inequality. On `usesMin`, `Branches.frame_unique`
   therefore forces the selected minimizer to transform by conjugation.
   On fallback, the actual expression
   \[
    \mathrm{axial}(U,t,\mathrm{center})^{-1}
                        \mathrm{axial}(U,t,x)
   \]
   transforms by direct multiplication. No new minimizing branch is chosen.
   The actual `frameMass`, including unused uniform tags and eligible
   cardinalities, is unchanged.
3. The connector is conjugated. Its `bondCost` is unchanged when its
   trial group element is conjugated. Conjugation is a bijection of all
   trial elements, so the **minimum value** of that cost is invariant,
   whether or not its minimizer is unique. Since `usesBest` compares
   precisely this minimum value with the fixed predictor cutoff, its
   truth value is unchanged. This establishes branch invariance before
   making any equivariance assertion about the classically selected
   `best`. On `usesBest`,
   `Branches.predictor_unique` forces the actual `best`
   to transform. On fallback the actual connector value at the unchanged
   bond tag is conjugated. `predictorMass` is unchanged on both
   branches. Thus [Block.lean][block] gives
   \[
    \begin{split}
     S.\mathrm{prediction}(U^{g_0},t)_e
       &=g_0S.\mathrm{prediction}(U,t)_e g_0^{-1},\\
     S.\mathrm{likelihood}(U^{g_0},t)
       &=S.\mathrm{likelihood}(U,t).                          \tag{6}
    \end{split}
   \]
   The Haar noise normalizer is the same scalar, not a reselected quantity.

Let \(\operatorname{Ad}(g_0)\) act at every fine and retained site on the
complete three-color space, leaving the four spinor coordinates intact.
All original centered-path transports in \(Q\), the Wilson operator, and
\(L\) transform covariantly. This real orthogonal color action has
determinant one and commutes with \(C\). The congruence identity for the
full antisymmetric matrix therefore gives
\[
 P_L(U^{g_0},m)=P_L(U,m).                                    \tag{7}
\]
The Wilson plaquette action and product Haar measure are invariant too.
This proves invariance of the complete tagged probability at \(V=I\):
\[
 d\nu_I^{\rm tag}(U,t)=
 \frac{e^{-\beta_W S_g(U)}P_L(U,m)
        S.\mathrm{likelihood}(U,t)
        S.\mathrm{noise}_{\beta_{\rm noise}}
                       (S.\mathrm{prediction}(U,t),I)}
      {H_{\beta_W,m}(I)}\,dU.                               \tag{8}
\]
Equation (8) includes the Pfaffian, every tag weight, the noise Haar
normalizers and the actual conditional denominator. The proof uses a
change of variables in that measure, not an average of a different gauge
law.

## 3. Exact cancellation and the quadratic inequality

Write \(\tau(M)=\operatorname{Re}\operatorname{tr}_2(M)/2\), as in the
native stripe source, and in (8) abbreviate the prediction at bond \(e\)
by \(Q_e\). For every traceless anti-Hermitian \(A\),
\[
 \mathbb E_I^{\rm tag}\tau(AQ_e^{-1})=0.                     \tag{9}
\]
For \(A\ne0\), there exists \(g_0\in SU(2)\) with
\(g_0^{-1}Ag_0=-A\): its adjoint action is a half-turn about an axis
orthogonal to \(A\) in the full Lie algebra. Invariance of (8) and cyclicity
of the trace change the expectation in (9) into its negative. The
\(A=0\) case is immediate. No color direction is removed from the law.

For each compact \(V_e\), the \(SU(2)\) characteristic equation gives
\(V_e-\tau(V_e)I\) traceless and anti-Hermitian. Therefore (9) implies
\[
 \mathbb E_I^{\rm tag}\tau((V_e-I)Q_e^{-1})
   =(\tau(V_e)-1)\mathbb E_I^{\rm tag}\tau(Q_e^{-1})
   \ge-\mathrm{price}(V_e).                                \tag{10}
\]
The last inequality uses
\(-1\le\tau(Q_e^{-1})\le1\) and \(\mathrm{price}(V_e)\ge0\).

Divide (2) at \(V\) by its value at \(I\), using the same tagged law (8):
\[
 \frac{H_{\beta_W,m}(V)}{H_{\beta_W,m}(I)}
   =\mathbb E_I^{\rm tag}
      \exp\!\left[k\sum_e\tau((V_e-I)Q_e^{-1})\right].        \tag{11}
\]
The \(U\)-dependent Pfaffian stays **inside** this expectation. The common
noise normalization cancels only through its exact ratio in (11).
The exponential is bounded on the full compact/tag space, so Jensen's
inequality applies to this positive probability without a convergence
qualification. Equations (10)--(11) give
\[
 \log\frac{H_{\beta_W,m}(V)}{H_{\beta_W,m}(I)}
 \ge k\sum_e(\tau(V_e)-1)\mathbb E_I^{\rm tag}\tau(Q_e^{-1})
 \ge-k\sum_e\mathrm{price}(V_e),                            \tag{12}
\]
which proves (1). In particular
\[
 H_{\beta_W,m}(V)\ge
 H_{\beta_W,m}(I)\exp[-k\sum_e\mathrm{price}(V_e)] .          \tag{13}
\]
There is no claim that the contrast is nonnegative, or that \(I\) maximizes
the actual body.

## 4. The actual native stripe and a one-sided reset face

Use exactly `Probe.lean`'s stripe: direction-0 links equal \(u\) on
even \(x_1\), with all other links equal to \(I\), on an even coarse
period. Let \(h=\mathrm{chord}(u)>0\) be the amplitude chosen by that
source's `sensor`, with its original path, Clip and BudgetPoint.
There are \(V_c/2\) changed bonds. Consequently
\[
 \sum_e\mathrm{price}(V_e)=\frac{V_ch^2}{4}.                 \tag{14}
\]
At period 16 the count is \(32768\), \(V_c=65536\), and (14) is
\(16384h^2\). Every one of the \(65536\) plaquettes in the \((0,1)\)
orientation has chord \(h\); the other five plane families are unchanged.

The [source sensor theorem][probe], on its stated bounds, gives the actual
kinetic leg, including its prescribed cubic/quartic path channels,
\[
 \ell=\mathrm{kinetic}(D,\mathrm{Clip},P,V)
       \ge \mathrm{Clip.direct}\frac{V_ch^2}{4}>0.
\]
This is a source theorem for its **chosen** amplitude and data, not an
identification of \(\ell\) with the Wilson action. Combining it with (1)
gives the new period-independent scalar bound
\[
 \boxed{\quad
 \frac{\operatorname{contrast}(H_{\beta_W,m},V)}{\ell}
 \le \frac{\beta_{\rm noise}\,\mathrm{penalty}}
            {\mathrm{Clip.direct}} .
 \quad}                                                     \tag{15}
\]
For a general invariant incoming positive body the same inequality holds.
For the concrete first Wilson body it holds uniformly over
\(|m|\le1/2592\), all \(\beta_W>0\), and all \(\beta_{\rm noise}\ge0\).
It requires no numerical value of the unknown Ward root.

For the precise [native reset][reset], keep
\[
 \begin{split}
 F^\beta(x,d)&=(b(x)+d)\ell+\mathrm{background}(V)
                 +\mathrm{add}(V,x,d)
                 -\operatorname{contrast}(H_x,V),\\
 B(x)&=b(x)+d_*(x),\qquad F^\beta(x,d_*(x))=0.               \tag{16}
 \end{split}
\]
Here \(b,\mathrm{background},\mathrm{add},\ell\) are the actual original
template data. The incoming parameter \(x\) may carry the bare mass and
coupling. They are not replaced by a plaquette-only extraction.

Suppose the existing reset hypotheses provide a root in the correction
interval and a strictly positive monotone gain there, and the target
correction \(T-b(x)\) lies in that same interval. Then the following
**one-sided physical supplier** is sufficient:
\[
 \begin{split}
 F^\beta(x,T-b(x))
 &\ge \ell\left(T-\frac{k(x)}{\mathrm{Clip.direct}}\right)
       +\mathrm{background}(V)
       +\mathrm{add}(V,x,T-b(x))\\
 &\ge \varepsilon>0
 \quad\Longrightarrow\quad B(x)<T .                       \tag{17}
 \end{split}
\]
If the last inequality holds uniformly on an incoming mass segment or
source face, the conclusion holds on that entire segment or face.
The strictly positive number \(\varepsilon\) is the supplied residual
margin; it is not assumed to be generated by (1).

Equivalently, at an already admitted solved reset,
\[
 B(x)\le
 \frac{k(x)}{\mathrm{Clip.direct}}
 -\frac{\mathrm{background}(V)+\mathrm{add}(V,x,d_*(x))}{\ell}.
                                                               \tag{18}
\]
These formulas retain the original background and activity terms.
They supply neither their sign nor their numerical bound. A zero of two
scalar residuals still needs the separate `ShapeControl`,
full-source matching and next-input admission of [Advance.lean][advance]
and [PR169][w6]. There is no opposite coupling face, lower coupling gain,
fixed-output Ward trajectory, or B08 completion here.

## 5. Honest mass-marked first-order cancellation

Freeze the actual StepData, \(\beta_W\), \(\beta_{\rm noise}\), template
and coarse directions while differentiating the real bare mass in the
interior of the cap. The uniform lifted gap (3) permits differentiation
of all compact integrals. Since \(Q\) is mass independent and
\(\partial_mL=I\), the exact body mass score is
\[
 \partial_m\log P_L(U,m)=\tfrac12\operatorname{Tr}L(U,m)^{-1}. \tag{19}
\]
The trace is over **all** positions, spinors and colors, and is real in
the original charge-compatible family. It is invariant under the
constant conjugation used in Section 2. The same sign-changing argument
as in (9) consequently gives
\[
 \begin{split}
 \mathbb E_I^{\rm tag}
     [(\partial_m\log P_L)\tau(AQ_e^{-1})]&=0,\\
 \partial_m\mathbb E_I^{\rm tag}\tau(AQ_e^{-1})
 &=\mathbb E_I^{\rm tag}
     [(\partial_m\log P_L)\tau(AQ_e^{-1})]
    -\mathbb E_I^{\rm tag}(\partial_m\log P_L)
       \mathbb E_I^{\rm tag}\tau(AQ_e^{-1})=0.               \tag{20}
 \end{split}
\]
Both the unnormalized mark and the actual denominator term have been
retained. For any complete finite coarse direction \(A\), (20) yields
\[
 \partial_m D_A\log H_{\beta_W,m}(I)=0,
 \qquad D_A\log H_{\beta_W,m}(I)=0.                          \tag{21}
\]
This is an exact cancellation, not a bound that contains the fine
volume. It does **not** imply that the nonflat stripe contrast is mass
independent or that its second coarse derivative has a uniform mass
bound. The latter contains genuine same-law connected responses.
If StepData, the kernel parameter, source coordinates or template are
changed with \(m\), their actual derivatives must be included before
applying an input-mass formula.

## 6. Full retained fields and original sources are unchanged

The complete parent at fixed \(U\), in the original source ordering, is
\[
 \begin{split}
 P_L(U,m)\exp\bigl[
  -\tfrac12\chi^TC(3-3QL^{-1}Q^\dagger)\chi
  +\sqrt3\,\eta^TL^{-1}Q^\dagger\chi
  -\tfrac12\eta^TL^{-1}C^{-1}\eta
 \bigr].                                                   \tag{22}
 \end{split}
\]
The arbitrary original source-row family is inserted by its prescribed
linear map into \(\eta\); both original Ward contractions, all shifted
current rows and their contact terms remain. The density (2) is exactly
the joint scalar coefficient used by the body–soul factorization of
this complete expression, not a replacement physical gauge law.
After gauge integration, every induced higher retained/source degree
of (22) remains present.

Under global conjugation, transform \(\chi,\eta\) and every original
gauge-dependent row covariantly along with the full fine field. Each of
the three bilinear forms in (22) is unchanged, including the contact.
The Berezin top form is unchanged because the full adjoint color
transformation has determinant one. This is an exact equality of the
whole source polynomial with transformed external arguments. We do not
average away colored source coefficients or keep a selected color,
spinor, momentum, fermion degree or holonomy sector.

For an additional complete interaction factor, the same body theorem
applies only when its actual scalar body is positive and invariant and
is included in (2). Its entire shifted source factor remains in the
parent. No smallness, positivity or generated-history estimate for an
arbitrary such interaction is supplied here.

## 7. Novelty, finite checks and the first remaining estimate

[PR163's native stripe note][stripe] already retains the exact tagged
likelihood, proves the unconditional linear chord bound and identifies
the missing odd first moment. Its bound permits neither discarding
that moment without a proof nor treating the original kinetic leg as
the Wilson action. The new work is Sections 2--3: the actual Branches,
tag and full Pfaffian equivariance establishes precisely that moment
cancellation. It yields the quadratic bound (15), the one-sided residual
supplier (17), and the mass-marked cancellation (20)--(21).
The general finite-endpoint tanh bound and normalized cumulant formulas
were already proved in [the conditional-gauge response source][response];
they are not claimed as new here.

The exact verifier checks full \(2\times2\) group/transport identities,
all twelve spin/color source coordinates in a finite Majorana covariance
fixture, the complete 4096 source-subset coefficient table in that
fixture, the \(16^4\) stripe counts, and the reset face algebra.
It also retains negative controls: breaking conjugation invariance
invalidates the quadratic upper bound; conjugation-invariant kernels
can give either sign of the contrast; and the wrong residual sign
reverses the face conclusion. These finite examples are algebra
fixtures, not evaluations or simulations of the physical compact
Wilson integral.

The actual equivariance, Jensen argument and all-period bound are
proved analytically above. No Lean build or formal theorem declaration
is claimed. A concrete B08 advance still needs compatible actual
StepData/template admission, the background/activity price in (17),
the opposite coupling face, and full matching to the original Ward
mass on the same history. Its running-period physical mass and source
bounds are separate from the fixed-period root already proved.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150
[first]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md
[patch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean
[block]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean
[probe]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Probe.lean
[reset]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Reset.lean
[advance]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Advance.lean
[stripe]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8d327f12e7cda01c2be73b72d1013fe9f0e835a4/n1/research/shaoyang-verified-evidence-20261126/B08/ward_B08_native_stripe_contrast.md
[axis]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8d327f12e7cda01c2be73b72d1013fe9f0e835a4/n1/research/shaoyang-verified-evidence-20261126/B08/ward_B08_n48_stepdata_axis_response.md
[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md
[w6]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6cc8edebc458bf817b5332e6231cea9f8f771eb0/n1/research/october_route_20261125/w6_two_parameter_shooting/README.md

