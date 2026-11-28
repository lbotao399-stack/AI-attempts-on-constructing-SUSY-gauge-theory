# Original electric response and complete residual conditioning

28 November 2026, UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/physical_current`. Task: Issue 149, Wilson–Majorana
B08.2.2.2, PR 166. Input: `f368a97fba6afa57ba472e898fe71144a4a1aa5d`.
This note does not change the score, acceptance, current, probe, action,
physical normalization, or mass prescription.

## 1. Exact scope and imported identities

Use the original compact Wilson action, one complete adjoint Majorana field,
the original signed Pfaffian with its positive physical thermal partition,
all four clover leaves in every plane, all four spinor outputs, and the
spatially summed sink paired with the original point probe. Space is periodic
and gluino time is antiperiodic. Throughout,

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
\beta=4/g^2\ge4,\quad |m|\le1/2592.
\tag{1}
\]

The original fields, scalar readouts and quotients are those of
[the original condition][original]. In particular,

\[
\begin{gathered}
S_0=\gamma_0\chi-2T_0,\qquad T_0=\gamma_0\chi^E,
\qquad \chi=\chi^E+\chi^B,\\
s_1=\partial_0^c c_2-2\tau_1,\qquad
s_2=\partial_0^c c_1-2\tau_2,\\
\delta=c_1\tau_2-c_2\tau_1,\qquad
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{\delta},\qquad
A=\frac{s_1c_2-s_2c_1}{\delta}.
\end{gathered}
\tag{2}
\]

The last two quotients are used only after proving \(\delta\ne0\).
Their reality follows from the full-spinor conjugation argument in
[the complete coupled-response theorem, section 1.1][coupled]. Every product
of amplitudes below uses independent complete integrations.

Use \(A_0\) in its existing meaning in [the coupled-response theorem,
equation (21)][coupled]: an independently supplied real coefficient of the
original mixing current. At a given parameter it can be any finite real
number. It is not defined by the last quotient in (2). The two expressions
\(s_i+A_0\tau_i\) are the complete original readouts of
\((\partial_0^cS_0)+A_0\partial_0^cT_0\), with the unchanged probe.
They contain all original electric and magnetic terms. The original Ward
identity also writes them as \(-b_i-mc_i+A_0\tau_i\); thus using them
does not discard the cubic Ward defect.

The nonnegative quantity
\(c_1\partial_0^cc_1-c_2\partial_0^cc_2\) and the zero-residual identity
\((2-A)\delta=c_1\partial_0^cc_1-c_2\partial_0^cc_2\) were already proved in
[the discrete Wronskian theorem, equations (16) and (20b)][wronskian].
They are imported here. The new conclusions are the parity-exact electric
enclosure, its nonzero-residual extension, and the explicit application of
the already proved complete coefficient and first-response budgets.

## 2. A parity-exact enclosure for the actual mixed electric response

The complete spectral representation in [the Wronskian theorem,
equations (11)–(14)][wronskian] gives

\[
c_2(t)=\sum_j b_j\cosh[(N/2-t)E_j],\qquad
-\partial_0^cc_2(t)=\sum_j b_j\sinh E_j\sinh[(N/2-t)E_j],
\quad b_j\ge0,\ E_j\ge0.
\tag{3}
\]

All transitions, equal-energy contributions and reverse thermal orientations
remain. The discrete factor is \(\sinh E_j\). In this section \(b_j\)
has its published spectral-coefficient meaning; it is distinct from the
unindexed transfer-moment quantity used in section 4.

Use \(h=N/2-t\) and \(d=N/2-\lfloor N/2\rfloor\), exactly as in
[the two-time theorem][twotime]. For \(0\le d<h\) and \(E\ge0\),
the monotonicity of \(\sinh(vE)/v\) gives

\[
\begin{aligned}
\cosh(hE)-\cosh(dE)
&=\int_d^h E\sinh(vE)\,dv\\
&\le\frac{h^2-d^2}{2h}\,E\sinh(hE)\\
&\le\frac{h^2-d^2}{2h}\,\sinh E\sinh(hE).
\end{aligned}
\tag{4}
\]

For the monotonicity, differentiation has numerator
\(vE\cosh(vE)-\sinh(vE)\); its derivative in \(vE\) is
\((vE)\sinh(vE)\ge0\), and its value at zero is zero.
The last step in (4) is \(E\le\sinh E\). The elementary integral
argument is the same one used in the earlier two-time theorem; applying
it directly to \(c_2\) gives the following actual electric-response input:

\[
-\partial_0^cc_2(N/3)\ \ge\
\begin{cases}
\displaystyle\frac{12}{N}
 [c_2(N/3)-c_2(N/2)],&N\text{ even},\\[4pt]
\displaystyle\frac{12N}{N^2-9}
 [c_2(N/3)-c_2((N-1)/2)],&N\text{ odd}.
\end{cases}
\tag{5}
\]

Indeed \(h=N/6\), while \(d=0\) or \(1/2\). Summing (4) with
the complete positive weights in (3) proves (5). The coefficients in (5)
are the largest universal ones for this scalar spectral cone: the quotient
\(\sinh E\sinh(hE)/[\cosh(hE)-\cosh(dE)]\) tends to
\(2h/(h^2-d^2)\) as \(E\) decreases to zero.

Since \(\partial_0^cc_2=(s_1+A_0\tau_1)+(2-A_0)\tau_1\), (5) yields

\[
\boxed{
|\tau_1|\ge
\begin{cases}
\displaystyle
\frac{\frac{12}{N}[c_2(N/3)-c_2(N/2)]
      -|s_1+A_0\tau_1|}{2+|A_0|},&N\text{ even},\\[7pt]
\displaystyle
\frac{\frac{12N}{N^2-9}[c_2(N/3)-c_2((N-1)/2)]
      -|s_1+A_0\tau_1|}{2+|A_0|},&N\text{ odd}.
\end{cases}}
\tag{6}
\]

This inequality is unconditional on (1); its right side can be negative.
The bracketed time difference is strictly positive exactly when the complete
current occupies at least one nonzero absolute transition energy. That
condition requires only nonconservation of the actual marked current,
not two distinct absolute energies. It is not inferred from a positive
electric/magnetic Gram matrix.

The new companion [strict physical Wronskian theorem][strictness], authored
by `/root/normalization`, now supplies \([T,T_\chi]\ne0\) on the entire
original mass cap for every finite positive beta. It retains the complete
coherent current and proves the statement with an actual gauge-invariant
polynomial test section and the entire original Wilson convolution.
Consequently both parity-specific bracketed differences in (6) are strictly
positive throughout (1). This is an imported actual-model supplier. Its
positive finite value has no rate asserted in (6); the mixed electric
response still requires the displayed residual to be smaller. My disclosed
coherent/pole algebra contribution to that proof is recorded in
`strictness_algebra_check.md`; root supplies its distinct whole-proof review.

## 3. Stability of the original determinant and both original quotients

Expanding only the two original scalar readouts in (2) gives the exact
nonzero-residual identity

\[
\boxed{
(2-A_0)\delta
=c_1\partial_0^cc_1-c_2\partial_0^cc_2
 -c_1(s_2+A_0\tau_2)+c_2(s_1+A_0\tau_1).}
\tag{7}
\]

Consequently, wherever the following numerator is positive,

\[
\boxed{
|\delta|\ge
\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2
 -( |c_1|+|c_2|)\max_{i=1,2}|s_i+A_0\tau_i|}
 {2+|A_0|}>0.}
\tag{8}
\]

No sign assumption on \(2-A_0\) is needed. In fact (8) excludes
\(A_0=2\) whenever its numerator is positive. On this proved
nonzero-determinant domain, the complete algebra also gives

\[
\begin{aligned}
\mathfrak m
&=\frac{(s_2+A_0\tau_2)\tau_1
        -(s_1+A_0\tau_1)\tau_2}{\delta},\\
A-A_0
&=\frac{(s_1+A_0\tau_1)c_2
        -(s_2+A_0\tau_2)c_1}{\delta}.
\end{aligned}
\tag{9}
\]

Thus exact vanishing of both residual readouts, together with strict
Wronskian positivity, implies the original \(\mathfrak m=0\) and
\(A=A_0\). Conversely an original \(\mathfrak m=0\) with nonzero
determinant gives both residual readouts zero at its original finite A.
This equivalence keeps every finite real \(A_0\); a separately imposed
bound on \(|A_0|\) would retain only original roots satisfying that bound.
The zero-residual case is an application of the imported identity, not a
new root-existence theorem.

## 4. Actual coefficient prices and exact residual tolerances

Use the unindexed quantity b from [the polynomial full-current response
theorem, equations (2)–(3)][response]:

\[
\begin{aligned}
b&=\beta+N^{-1}\log(Z_{\rm abs}/Z_m),\\
\beta\le b
&\le\beta+\frac6{N(1+m)}
        +\frac{12N^3\max(0,-m)}{1+m}.
\end{aligned}
\tag{10}
\]

Its source supplies the complete, original-normalization bounds

\[
\begin{aligned}
\max_i\{|c_i|,|s_i|,|\tau_i|\}
&\le2^{28}N^3(b/\beta)^2,\\
\max_i\{|\partial_mc_i|,|\partial_ms_i|,|\partial_m\tau_i|\}
&\le\frac{2^{28}N^4(6N^3+1)}{1+m}(b/\beta)^2,\\
\max_i\{|\partial_\beta c_i|,|\partial_\beta s_i|,
                       |\partial_\beta\tau_i|\}
&\le2^{41}N^7(\beta+b/\beta)(b/\beta)^2.
\end{aligned}
\tag{11}
\]

Every temporal-current mark, coincident density derivative, and original
normalization derivative remains in these bounds. They are valid throughout
the signed cap (1). In particular they do not assume a positive spacetime
Pfaffian or a shallow negative-mass tube.

Substitution in (8) proves the explicit actual-model bound

\[
\boxed{
|\delta|\ge
\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2
 -2^{29}N^3(b/\beta)^2\max_i|s_i+A_0\tau_i|}
 {2+|A_0|}.}
\tag{12}
\]

Let \(\rho>0\) be a requested dimensionless tolerance for the original
quantity \(N\mathfrak m\). If the Wronskian is positive and the complete
residual obeys

\[
\boxed{
\max_i|s_i+A_0\tau_i|
\le
\frac{\rho(c_1\partial_0^cc_1-c_2\partial_0^cc_2)}
 {2^{29}N^3(b/\beta)^2[N(2+|A_0|)+\rho]},}
\tag{13}
\]

then (9) and (12) give, with no asymptotic notation,

\[
\boxed{
|\delta|\ge
\frac{N(c_1\partial_0^cc_1-c_2\partial_0^cc_2)}
 {N(2+|A_0|)+\rho},\qquad
N\max\{|\mathfrak m|,|A-A_0|\}\le\rho.}
\tag{14}
\]

The factor N required by the original mass prescription is explicit.
The same conservative coefficient budget was used for c and tau, so the
mixing error is bounded as well. Equation (13) is a sufficient tolerance,
not an assertion that the original residual meets it.

For a concrete cutoff comparison, suppose the additional, presently
unsupplied lower bound on an independently fixed search domain were

\[
c_1\partial_0^cc_1-c_2\partial_0^cc_2\ge g^4N^{-9}.
\tag{15}
\]

Then replacing the Wronskian in the right side of (13) by \(g^4N^{-9}\)
is sufficient. On the unchanged running sequence \(g_N^2=K_0/\log N\),
where \(\log N\ge K_0\) ensures (1), (10) gives the entire-cap estimate

\[
\frac b\beta\le
1+\frac{K_0(3N^4+3888)}{2591N\log N}.
\tag{16}
\]

An explicit sufficient residual tolerance in this conditional example is
therefore

\[
\boxed{
\max_i|s_i+A_0\tau_i|\le
\frac{\rho K_0^2}
 {2^{29}N^{12}(\log N)^2[N(2+|A_0|)+\rho]
 \left[1+\frac{K_0(3N^4+3888)}{2591N\log N}\right]^2}.}
\tag{17}
\]

The loss in (17) is the one obtained from the proved coefficient budgets;
no unproved upper bound of physical signal size has been substituted.
Equation (15) is explicitly conditional and is not supplied by this note.

## 5. Complete first responses without a derivative of the chosen mixing

For either original bare parameter \(p=m\) or \(p=\beta\), direct
differentiation of the full numerator gives

\[
\begin{aligned}
\delta\,\partial_p\mathfrak m
={}&\tau_1(\partial_ps_2+A_0\partial_p\tau_2)
 -\tau_2(\partial_ps_1+A_0\partial_p\tau_1)\\
&+(s_2+A_0\tau_2)\partial_p\tau_1
 -(s_1+A_0\tau_1)\partial_p\tau_2
 -\mathfrak m\,\partial_p\delta,\\[3pt]
\delta\,\partial_p A
={}&c_2(\partial_ps_1+A_0\partial_p\tau_1)
 -c_1(\partial_ps_2+A_0\partial_p\tau_2)\\
&+(s_1+A_0\tau_1)\partial_pc_2
 -(s_2+A_0\tau_2)\partial_pc_1
 +(A_0-A)\partial_p\delta.
\end{aligned}
\tag{18}
\]

Every \(A_0\) term cancels algebraically except the displayed pointwise
values. If \(A_0\) is differentiable, all \(\partial_pA_0\) terms cancel
as well. Alternatively freeze its numerical value at the point when
deriving (18). This requires no regularity of a selected mixing function.
It is an identity for the complete physical derivatives, not a derivative
with a changed reference density held fixed.

The derivative of \(\delta\) is the sum of its four original product
terms. Combining (11) and (18) bounds
\(\max\{|\partial_p\mathfrak m|,|\partial_p A|\}\) by

\[
\begin{aligned}
\frac{1}{|\delta|}\Big[&
2^{29}N^3(b/\beta)^2(1+|A_0|)
+2\max_i|s_i+A_0\tau_i|\\
&+2^{30}N^3(b/\beta)^2
                  \max\{|\mathfrak m|,|A-A_0|\}\Big]
\times
\begin{cases}
\displaystyle\frac{2^{28}N^4(6N^3+1)}{1+m}(b/\beta)^2,
   &p=m,\\[3pt]
2^{41}N^7(\beta+b/\beta)(b/\beta)^2,&p=\beta.
\end{cases}
\end{aligned}
\tag{19}
\]

There is a compact consequence of (13). Assume \(0<\rho\le1\).
Equation (2), (11), and the nonnegative Wronskian imply

\[
0\le c_1\partial_0^cc_1-c_2\partial_0^cc_2
\le6\,[2^{28}N^3(b/\beta)^2]^2.
\tag{20}
\]

Use (20) to bound the residual term in (19), and (14) for the two
quotients. The bracket in (19), divided by
\(2^{29}N^3(b/\beta)^2\), is at most

\[
1+|A_0|+\frac{3\rho}{N(2+|A_0|)+\rho}+\frac{2\rho}{N}
\le 2+|A_0|,
\tag{21}
\]

since the last two summands are at most \(7/72<1\) on (1).
Thus all complete first responses obey

\[
\boxed{
\begin{aligned}
\max\{|\partial_m\mathfrak m|,|\partial_m A|\}
&\le
\frac{2^{57}N^7(6N^3+1)(b/\beta)^4}
 {(1+m)(c_1\partial_0^cc_1-c_2\partial_0^cc_2)}
 (2+|A_0|)\left(2+|A_0|+\frac\rho N\right),\\[3pt]
\max\{|\partial_\beta\mathfrak m|,|\partial_\beta A|\}
&\le
\frac{2^{70}N^{10}(\beta+b/\beta)(b/\beta)^4}
 {c_1\partial_0^cc_1-c_2\partial_0^cc_2}
 (2+|A_0|)\left(2+|A_0|+\frac\rho N\right).
\end{aligned}}
\tag{22}
\]

In the additional conditional example (15), the first prefactor in (22)
is bounded by

\[
2^{57}\frac{2592}{2591}N^{16}(6N^3+1)
\frac{(\log N)^2}{K_0^2}
\left[1+\frac{K_0(3N^4+3888)}{2591N\log N}\right]^4,
\tag{23}
\]

and the second by

\[
\begin{aligned}
2^{70}N^{19}\frac{(\log N)^2}{K_0^2}
&\left[\frac{4\log N}{K_0}
+1+\frac{K_0(3N^4+3888)}{2591N\log N}\right]\\
&\times
\left[1+\frac{K_0(3N^4+3888)}{2591N\log N}\right]^4.
\end{aligned}
\tag{24}
\]

The common factor \((2+|A_0|)(2+|A_0|+\rho/N)\) is retained from
(22). These are cutoff-explicit upper bounds conditional on the actual
lower margin and residual. They are not slope lower bounds. A derivative
along an independently prescribed coupled path retains the usual complete
chain-rule term \((d\beta/dm)\partial_\beta\mathfrak m\); no coupling
coordinate or path is supplied here.

## 6. Remaining suppliers and the failed direct sign inference

The exact electric half-clover transfer formula retains both orders
\(\{D_i^j,vF_\kappa[\lambda^j]\}/\beta\), including the derivative of
the entire fermion density. Its thermal two-point function has an electric/
magnetic cross term with no sign established by positive Gram matrices.
The full squared-clover contact has positive kinetic traces subtracted;
it is not a lower bound for the mixed response. These are the unchanged
identities in [the temporal-clover source theorem][clover].

No claim that \(\tau_1\) or \((\tau_1,\tau_2)\) is unconditionally
nonzero follows from (6). Its residual must be controlled. No nonempty
set of successful residual candidates is obtained by merely imposing (13).
The complete residual map itself is well defined on the whole original
mass cap for every finite real independently chosen mixing value. The mass and
coupling domain must be fixed independently and its actual complete
residual and positive lower margin proved there. Equation (15), or another
quantitatively sufficient original-current lower bound, is not supplied.
The zero-residual equivalence neither proves that a root exists nor makes
root or compatible-trajectory existence a prerequisite of B08.2.2.2.

The accompanying exact verifier checks the finite algebra, parity constants,
coefficient arithmetic and stated rational spectral fixtures. It does not
compute a compact Wilson integral or certify any missing interacting
lower margin. Separate internal AI analytic review is required; no external
human review, formal proof, or milestone credit is claimed.

[original]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_critical_control/signal/sources/original_condition.md
[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_signal/determinant/physical_current_discrete_wronskian.md
[twotime]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_finite_response/signal/physical_current_two_time_bound.md
[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/response/polynomial_full_current_response.md
[coupled]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_finite_response/scope/sources/coupled_response.md
[clover]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/temporal_clover_sources.md
[strictness]: ../shape/strict_physical_wronskian.md
