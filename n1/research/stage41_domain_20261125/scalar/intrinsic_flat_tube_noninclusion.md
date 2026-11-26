# The intrinsic scalar background domain does not fit in the shrinking flat tube

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
Wilson–Majorana route; task stage41-physical-20261125, a bounded
continuation of Issue 107 under Issue 104. Scientific input: PR108 at
e381edb5441c9ff0dd4d900a9e31cf32453f075a.

This is an exact counterexample to an inclusion of background domains.
It applies after every original gauge transformation and allows every
flat reference, including noncentral toron holonomies. It does not assert
that the displayed background is the stationary image of another field.
No physical integration variable, spinor, source, kernel denominator,
scalar vacuum factor, or winding sector is removed.

## 1. The two existing domains and their dependence on the coupling

The intrinsic domain is the one in
[the complete compact component](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e381edb5441c9ff0dd4d900a9e31cf32453f075a/n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md),
equations (19)–(23). Its real coarse centers obey
\[
             \|\mathbf1-\bar U_p\|_{\rm op}
                         \le\delta_{\rm phys}
                    \quad\hbox{for every plaquette }p,
 \qquad
             \delta_{\rm phys}
                    =\frac{\theta}{C_A}\delta_{\rm pre}.
 \tag{1}
\]
Here the operator norm and fundamental SU(2) plaquette are exactly those
of the source. Its positive constants \(\delta_{\rm pre},\theta,C_A\)
are fixed before the coupling. The opening statement, equations
(17), (19)–(23), and the order of choices in Section 7 establish this
independence. The optional stabilizing-interaction reductions (56)–(57)
also use only previously fixed positive constants. The complete
coupling restriction is the separate inequality (45) of that source.
It does not insert a coupling-dependent minimum in (1).

The constants are uniform in the period and starting canonical
free-family depth. These are the uniformities of
[the actual stationary-mean theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e381edb5441c9ff0dd4d900a9e31cf32453f075a/n1/research/stage40_connected_20261124/compact/all_depth_stationary_mean.md),
equations (1), (20), (21), and (23). That file has Git blob
a61cdece1bd80c217f6f532f1fdc7458f3509e22.
The same definitions and uniformities are stated explicitly in
[PR94's global-minimum theorem, Section 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9231e7600fb85f9d1bb5622f612910ef1f317d0f/n1/research/stage45_20261124/energy_continuation/scalar/global_stationary_minimum_small_curvature.md).

The inherited domain already has \(0<\delta_{\rm phys}<1\). Indeed its
definitions give
\[
 0<\delta_{\rm phys}\le\delta_{\rm pre}\le\delta_*
       \le\frac{c}{13632\pi^2C_{\rm fin}}<1.
 \tag{2}
\]
The last inequality uses precisely the source's
\(c=(2/\pi)^{12}/722<1/722\) and \(C_{\rm fin}\ge144\).
Thus no new numerical value of the intrinsic threshold is chosen here.

The other domain is the full original-link chart used by
[PR108's complete scalar theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e381edb5441c9ff0dd4d900a9e31cf32453f075a/n1/research/stage41_physical_20261125/scalar/complete_first_output_scalar.md),
Sections 3–5, and
[PR94's actual scalar force theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9231e7600fb85f9d1bb5622f612910ef1f317d0f/n1/research/stage45_20261124/energy_continuation/scalar/actual_scalar_force_and_energy.md),
Sections 1–4. Around a chosen flat \(\bar U(0)\), retain the original
Pauli convention and every real link coordinate:
\[
        \bar U_e=\bar U_e(0)
                      \exp(iu_e^a\sigma^a/2),
            \qquad |u_e^a|\le r\quad\hbox{for all }e,a.
 \tag{3}
\]
The three Pauli matrices and their complete three tangent coordinates
are those of the cited sources. No tangent direction is selected as a
replacement for this chart. The scalar theorem uses the existing
positive constant \(r_c\) and the moving radius
\[
                         r=r_c g^{3/4}.
 \tag{4}
\]
Its actual subsequent substitution has two slots: the absolute mean
displacement and the right fine fluctuation. Each slot has radius at
most \(r\). We first test the single chart (3), then retain the full
two-slot product in Section 4.

## 2. An exact field strictly inside the intrinsic domain

At every lattice site assign all four positive link directions by
\[
\begin{split}
 \bar U_1&=\sqrt{1-\delta_{\rm phys}/4}\,\mathbf1
                    +i\sqrt{\delta_{\rm phys}/4}\,\sigma^1,\\
 \bar U_2&=\sqrt{1-\delta_{\rm phys}/4}\,\mathbf1
                    +i\sqrt{\delta_{\rm phys}/4}\,\sigma^2,\\
 \bar U_3&=\mathbf1,\qquad \bar U_4=\mathbf1.
\end{split}
 \tag{5}
\]
Negative links are the original inverses. Every matrix in (5) is
unitary with determinant one. The field is periodic at every
compatible period, including periods divisible by three. This assigns
a background in the full field space; it changes no integration
domain or field multiplicity.

All six positive plaquette planes are exactly
\[
\begin{array}{c|c}
 (1,2)&\bar U_1\bar U_2\bar U_1^{-1}\bar U_2^{-1}\\
 (1,3),(1,4),(2,3),(2,4),(3,4)&\mathbf1 .
\end{array}
 \tag{6}
\]
The full matrix product in the first row gives
\[
\begin{split}
 \frac12\operatorname{Tr}\bar U_{12}
 &=\left(1-\frac{\delta_{\rm phys}}4\right)^2
   +2\left(1-\frac{\delta_{\rm phys}}4\right)
                          \frac{\delta_{\rm phys}}4
   -\left(\frac{\delta_{\rm phys}}4\right)^2\\
 &=1-\frac{\delta_{\rm phys}^2}{8},\\
 (\bar U_{12}-\mathbf1)^\dagger(\bar U_{12}-\mathbf1)
 &=2\mathbf1-\bar U_{12}-\bar U_{12}^\dagger
                         =\frac{\delta_{\rm phys}^2}{4}\mathbf1 .
\end{split}
 \tag{7}
\]
Consequently every positively oriented plaquette has
\[
 \|\bar U_p-\mathbf1\|_{\rm op}
       =\begin{cases}
          \delta_{\rm phys}/2,&p\hbox{ in the }(1,2)\hbox{ plane},\\
          0,&p\hbox{ in any of the other five planes}.
        \end{cases}
 \tag{8}
\]
Reversing the plaquette gives its inverse. Changing a starting
corner or either signed direction gives an inverse or a unitary
conjugate of that same plaquette. Thus all 48 ordered signed
plaquette directions per site are retained: eight have chord
\(\delta_{\rm phys}/2\), and forty have chord zero. In particular
(5) lies strictly inside (1), with a positive curvature margin.

## 3. Every flat reference gives the same necessary radius bound

For a real link in (3), unitarity and the original Pauli convention give
\[
\begin{split}
 \|\bar U_e-\bar U_e(0)\|_{\rm op}
 &=\left\|\exp(iu_e^a\sigma^a/2)-\mathbf1\right\|_{\rm op}\\
 &=2\left|\sin\frac{|u_e|}{4}\right|
 \le\frac{|u_e|}{2}
 \le\frac12\sum_{a=1}^3|u_e^a|
 \le\frac{3r}{2}.
\end{split}
 \tag{9}
\]
Here \(|u_e|\) is the original Euclidean length of the complete
three-coordinate tangent vector. No small-angle replacement was made.
The same chord bound holds for the inverse link. Telescoping the four
unitary factors of a plaquette, including every boundary occurrence,
therefore gives
\[
 \|\bar U_p-\bar U_p(0)\|_{\rm op}
 \le\sum_{\text{four occurrences }e\in\partial p}
                 \|\bar U_e-\bar U_e(0)\|_{\rm op}
 \le6r .
 \tag{10}
\]
Flatness means \(\bar U_p(0)=\mathbf1\) in every elementary plane.
Equation (10) uses no assumption on winding holonomies. In particular
it holds for every noncentral flat toron and for every flat field in
an arbitrary gauge.

An arbitrary original gauge transformation of (5) conjugates each
plaquette and preserves (8). If that transformed field admitted any
chart (3) about any flat reference, (8) and (10) would imply
\[
              \frac{\delta_{\rm phys}}2\le6r,
               \qquad r\ge\frac{\delta_{\rm phys}}{12}.
 \tag{11}
\]
Thus, for \(0<r<\delta_{\rm phys}/12\), the intrinsic domain (1) is
not contained in the union of all such radius-\(r\) flat charts,
even after all gauge transformations are allowed.

This does not use a chart centered only at the identity. A flat toron
itself has its own flat chart. The obstruction in (11) is the nonzero
gauge-invariant elementary curvature in (8).

## 4. The complete two-slot substitution and the running sequence

The two real slots used by the scalar theorem have the full product
\[
 \bar U_e=\bar U_e(0)
          \exp(iu_e^a\sigma^a/2)\exp(iv_e^a\sigma^a/2),
                    \qquad |u_e^a|,|v_e^a|\le r .
 \tag{12}
\]
The original variable \(v\) is the right fine fluctuation. The two
matrices in (12) need not commute. Two-factor unitary telescoping,
followed by (9), gives
\[
 \|\bar U_e-\bar U_e(0)\|_{\rm op}\le3r,
              \qquad
 \|\bar U_p-\mathbf1\|_{\rm op}\le12r .
 \tag{13}
\]
The field (5), after any gauge transformation, therefore cannot belong
even to this larger union of two-slot products whenever
\[
              r<\frac{\delta_{\rm phys}}{24}.
 \tag{14}
\]
The actual stationary map selects particular first slots in (12).
Restricting those slots cannot enlarge the union. This observation
does not assert that (5) occurs in that stationary image; it only
states the necessary geometry of a proposed covering domain.

With (4), the exact sufficient failures of inclusion are respectively
\[
\begin{array}{c|c}
 \hbox{one complete link slot}&
   0<g<\left(\dfrac{\delta_{\rm phys}}{12r_c}\right)^{4/3}\\[2mm]
 \hbox{both original slots}&
   0<g<\left(\dfrac{\delta_{\rm phys}}{24r_c}\right)^{4/3}.
\end{array}
 \tag{15}
\]
Intersect (15) with the original positive coupling interval (45) of
the compact-component source. That intersection is nonempty because
all its constants and \(\delta_{\rm phys}\) were fixed before \(g\).
The existing restriction \(r\le\tau/2\) of the scalar theorem can be
imposed simultaneously. Here \(\tau\) is its already fixed common
two-slot analytic radius.

On the prescribed sequence \(g_N^2=K_0/\log N\), with the original
positive \(K_0\) and compatible \(N>1\), (15) becomes exactly
\[
\begin{array}{c|c}
 \hbox{one complete link slot}&
   \log N>K_0\left(\dfrac{12r_c}{\delta_{\rm phys}}\right)^{8/3}\\[2mm]
 \hbox{both original slots}&
   \log N>K_0\left(\dfrac{24r_c}{\delta_{\rm phys}}\right)^{8/3}.
\end{array}
 \tag{16}
\]
These statements retain the original coupling restriction. In
particular \(g_N\le1/4\) requires \(\log N\ge16K_0\). If both the
current and next widths must be at most \(1/4\), also retain
\(\log(N/3)\ge16K_0\). The coupling restriction (45), the scalar
condition \(r_cg_N^{3/4}\le\tau/2\), and (16) can all hold at the
same compatible periods. No order of limits replaces any inequality.

## 5. Why the existing stationary and positive-cut results do not imply inclusion

The intrinsic stationary theorem uses coordinates about the actual
curved staircase \(E\). In the existing notation \(B_C\) is the full
rooted inverse budget, \(\mathcal M_F\) is the complete force budget,
and \(\delta_*,\rho_*\) are its real curvature and complex coefficient
radii. Its proved conclusion is
\[
 U_{*,j,e}=E_e\exp(iu_{*,j,e}^a\sigma^a/2),\qquad
 \|u_{*,j}\|_{\rm root}
                 \le2B_C\mathcal M_F(\delta_*+12\rho_*).
 \tag{17}
\]
This controls the displacement from \(E\). The staircase retains
the coarse curvature and the coarse holonomies; it is not in
general flat. Equation (17) gives neither (3) nor a bound making
the fixed intrinsic domain shrink with \(g^{3/4}\).

The following exact predecessor distinctions remain in force.

| Pinned input | Proved domain and limitation used here |
|---|---|
| [PR80 composition audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0026f50474b004681839f3a75f8305cb3d27def9/n1/milestones/continuation45_20261125/c15_composition_assessment.md), blob 74b8731f12682025666623b0d323e221e29a99c2 | Its complete history Hessian input is at compatible flat histories with common width, in the nested relative coordinate norm. The audit separately retains the absolute-staircase norm comparison and the every-positive-cut requirement. |
| [PR94 global minimum](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9231e7600fb85f9d1bb5622f612910ef1f317d0f/n1/research/stage45_20261124/energy_continuation/scalar/global_stationary_minimum_small_curvature.md), equations (2)–(9) | The actual one-step canonical stationary mean is a global compact minimum on the fixed intrinsic domain. The guarded change of variables retains the full curved staircase and every forest orbit. Global minimality does not flatten that staircase. |
| [PR94 actual second-step force](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9231e7600fb85f9d1bb5622f612910ef1f317d0f/n1/research/stage45_20261124/energy_continuation/scalar/actual_second_step_force.md), equations (11)–(16) | The actual compensation has a nonzero complete cubic force and a strictly positive recentering cost. Subtracting its value alone does not produce a homogeneous quadratic fine-energy envelope. Its full-space identification and finite-width qualification remain exactly those of the source. |
| [PR102 curved precision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9dd3e380b1cff43d048212a8c84503d99237a958/n1/research/stage45_curved_history_20261124/curved_relative_precision.md), equations (17)–(24) | The positive cuts are centered at the coherent curved history, with the entire physical constant and fine-linear factor retained. The curvature threshold depends on the displayed group size and unequal-width ratio. |
| [PR102 complete stationary history](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9dd3e380b1cff43d048212a8c84503d99237a958/n1/research/stage45_curved_history_20261124/complete_grouped_stationary_map.md), equations (27)–(37), Section 7 | The complete curved canonical history has a proved local stationary map and uncut Hessian gap. It belongs to the stated intrinsic fermion domain. An arbitrary positive-cut gap at the shifted stationary point is explicitly excluded. |

For clarity, stationarity of the full action does not remove a force
created by a cut. With the original action and its cut evaluated at the
same full stationary field, the exact identity is
\[
 \nabla_u\mathcal S_j^{\rm cut}(u_{*,j})
 =-\nabla_u\bigl(\mathcal S_j-\mathcal S_j^{\rm cut}\bigr)(u_{*,j}).
 \tag{18}
\]
If its actual cut Hessian is positive, Gaussian recentering has the
nonnegative scalar cost
\[
 \frac1{2g_{\max}^2}
 \bigl[\nabla_u\mathcal S_j^{\rm cut}(u_{*,j})\bigr]^T
 \bigl[\nabla_u^2\mathcal S_j^{\rm cut}(u_{*,j})\bigr]^{-1}
 \nabla_u\mathcal S_j^{\rm cut}(u_{*,j}).
 \tag{19}
\]
Here \(g_{\max}\) is the original common history scaling of PR102;
for one step it is the original \(g\). Equation (19) is the Gaussian
quadratic completion cost, not a replacement for the complete
nonlinear stationary-action comparison. Its determinant and all
remaining nonlinear terms must also be retained. Nonnegativity of
a removed atom guarantees a nonnegative Hessian at its common zero;
it does not guarantee that sign at a displaced curved point.

## 6. Exact verification and remaining obligation

[The finite verifier](verify_intrinsic_flat_tube.py) checks the complete
SU(2) matrix identities, all signed plaquette directions, a full
period-three lattice with noncommuting site gauge transformations,
noncentral flat holonomies, the four-factor telescoping identity,
and both radius and logarithmic-threshold powers using exact arithmetic.
It does not sample or evaluate an interacting physical measure.
Its deterministic output is
[the certificate](intrinsic_flat_tube_certificate.json).

Command:

    python3 -I -B n1/research/stage41_domain_20261125/scalar/verify_intrinsic_flat_tube.py

The exact run verifies eight universal signed-link unitarity identities,
all 48 universal signed-plaquette matrix identities, and 169 independent
full complex-matrix multiplication identities. On a complete
period-three lattice it checks all 648 positive links of the curved
and flat gauge-transformed fields, all 7,776 signed plaquettes, and
all 324 noncentral flat winding loops. The curved field has exactly
648 nonzero and 3,240 identity signed plaquettes; the flat field has
3,888 identity signed plaquettes. It also checks the full formal
four-factor telescoping identity, both chord constants, 24 strict
radius-power inequalities, and 24 strict running-sequence inequalities.
Three explicit negative controls reject flattening the curved
background, identifying a noncentral flat holonomy with the identity,
and reusing the one-slot plaquette constant for two slots.

For the last control, both complete three-coordinate slots at each
of the four plaquette edges have coordinate magnitudes \(r\), with
their signs chosen so the four oriented products agree. The exact
plaquette chord is \(2\sin(2\sqrt3r)\). For \(0<r\le1/16\),
\[
 2\sin(2\sqrt3r)\ge4\sqrt3r(1-2r^2)>6r,
 \qquad
 48\left(\frac{127}{128}\right)^2>36.
 \tag{20}
\]
The sine bound follows from its alternating series at
\(0<2\sqrt3r\le\sqrt3/8<1\). Thus retaining both slots is necessary
even in an elementary exact matrix test. These finite controls do
not choose numerical values for the inherited intrinsic constants.

The analytic proof above supplies every-period and every-gauge
uniformity. The finite checks supply independent convention and
algebra controls. They do not certify membership of the actual
stationary-output graph.

Equations (11) and (14) prevent the fixed intrinsic domain from being
identified with the shrinking flat-tube domain by the existing
Hessian or implicit-function estimates. This leaves two distinct
possible proof obligations: control the entire generated scalar
interaction on the intrinsic curved domain, or justify a smaller
physical domain together with its complete complement and every
source and force budget. Neither alternative follows from this
counterexample. B08, C14, C15, all original criteria, and the score
remain unchanged.
