# Integration audit: PR73, PR71 and PR80

Human operator: Li Botao. Audit: OpenAI ChatGPT, delegated agent
milestone_route_audit. Source audit: 24 November 2026 (America/Los_Angeles).
Source acquisition completed at 03:48:46 UTC. Exact commits and every source
blob are recorded in [sources_manifest.json](sources_manifest.json).

**Conclusion: the composition gives neither C15 scalar admission nor a C14
extension to the complete critical source norm.** It gives stronger auxiliary
inverse constants, sharper bounds in an already controlled physical source
algebra, and more exact necessary conditions on scalar matching. No milestone
change follows. Wilson remains at the previously verified 40/100.

| Input | Exact pin | What actually changes |
|---|---|---|
| PR73 | 666f5a0dbfa2b79e97d8958f76fa791bce7504b5 | All-depth reference gap, mass-coordinate calculation, complete mass-compensator price, smooth-spectator duality |
| PR71 | 3aae42f8deee92525c2a2a6a4c19f953234942a4 | Exact nonlinear axial minimum at fixed depth/volume; complete sixth-order response and failure of the quartic repair |
| PR80 | 787fb8827a36e69d3ba0f25cefe5a3112d5ce82f | Exact full source Gram matrix, better canonical constants, physical coincident-scalar operator obstruction |
| Canonical input class | a573a6a4aab8412655530317e6e4fae2dac7e617 | Fixed complete GOOD and global norms; their physical output membership remains unproved |

The cited results have separately attributed internal AI reviews. This file is
a new composition audit, not an external referee report or a new milestone
acceptance. Its elementary arithmetic is replayed by
[verify_composition_arithmetic.py](verify_composition_arithmetic.py).

## 1. The remaining scalar coefficient is explicitly nonuniform

Use the original PR71 notation: \(A_1\) is the complete compact classical
minimum, \(S_1^++\Delta S_1\) its positive quartic-repaired trial reference, and
\(t\) the amplitude of the terminal profile \((1,-1)\). Actions here are divided
by the number of transverse terminal sites. The fixed damping parameter is the
original \(\ell\ge1/c>1\).

The actual minimized coefficient, including every cubic displacement, is

\[
[t^6]A_1=\frac{39747622863}{3379315417784390}.
\]

The actual trial reference has

\[
[t^6](S_1^++\Delta S_1)
=\frac{2283437056}{200533921}\ell+
 \frac{698096537}{2005339210}.
\]

Therefore its exact classical compensator satisfies

\[
\begin{aligned}
[t^6]\frac{S_1^++\Delta S_1-A_1}{g^2}
&=\frac1{g^2}
\left[
 \frac{2283437056}{200533921}\ell+
 \frac{698096537}{2005339210}
 -\frac{39747622863}{3379315417784390}
\right]\\
&\ge
\frac{3965590897309056}{337931541778439\,g^2}>0.
\end{aligned}
\]

At any fixed positive permitted amplitude radius, the weighted absolute
coefficient norm of this pullback has the displayed coefficient times the
sixth power of that radius as a lower bound. It diverges as \(g\downarrow0\).
A complete norm controlling that fixed finite-volume pullback cannot remain
bounded. This is an exact statement about the classical mismatch. We do not
interchange Taylor extraction with the physical weak-coupling limit.

For the physical scalar density, the pinned
[variational history theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/gauge_running/variational_history.md), equation (2),
gives the fixed-volume first-step limit, uniformly in
\(|m|\le1/2592\),

\[
-g^2\log
\frac{\rho_1(V,0,0)}{c_1^{6V_1}K_0^{4V_1}}
\longrightarrow A_1(V).
\]

Its explicit error bound is \(C V_0g^2[1+\log(1/g)]\).
At fixed terminal amplitudes this already forces exact classical matching if
the unscaled scalar residual is uniformly bounded. A fixed nonzero classical
difference survives multiplication of that proposed residual by \(g^2\).
No inference about derivatives of the finite-coupling density is needed.

Even arbitrary coupling-dependent single-plaquette class functions and one
common stiffness do not repair this reference for fixed damping. On the two
normalized unit-flux profiles in PR71, the difference of actual-minus-reference
sixth coefficients is

\[
-\frac{7104764066755}{841100226985984}\ell
-\frac{2745244749468437684880229}
       {10032110808596950000418684928}<0.
\]

Every single-plaquette class function cancels from this comparison. The
quadratic differences agree and equal \(-207/7616\); the quartic differences
agree. Thus the actual/reference ratio is nonconstant near zero. The physical
Laplace limit at two fixed amplitudes cannot give one common rescaled
stiffness. This conclusion retains the original qualification that damping is
fixed; it makes no assertion for an unanalysed coupling-dependent damping.

PR73's stronger fermion inverse and PR80's source Gram matrix change neither
the original compact gauge action nor these sixth coefficients. The physical
Laplace theorem already retains the full Majorana determinant. An improvement
of its bounds cannot remove the displayed classical difference.

Sources: [PR71 nonlinear theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3aae42f8deee92525c2a2a6a4c19f953234942a4/n1/research/c15_axis_quartic_20261125/nonlinear_axis_reduction.md);
[PR71 sixth response, equations (3),(5)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3aae42f8deee92525c2a2a6a4c19f953234942a4/n1/research/c15_axis_quartic_20261125/sixth_order_response.md);
[physical Laplace proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/gauge_running/variational_history.md).

## 2. A larger auxiliary inverse domain is not a larger admitted interaction class

PR73 proves, for the unchanged all-depth stabilized reference,

\[
\operatorname{Re}(D_j^++m+Q_3^\dagger Q_3)\ge\frac1{216}I,
\qquad
\|(D_j^++m+Q_3^\dagger Q_3)^{-1}\|\le216,
\qquad |m|\le\frac1{216}.
\]

The same original complex-link polydisc gives inverse norm at most \(432\).
The later reference retains its original curvature potential and its exact
opposite physical quadratic. The mass here is the scalar assigned to the
current auxiliary reference. It is not the microscopic bare mass transported
through all blocks.

The original complete input norm instead charges a scalar mass recentering
exactly

\[
\left\|\frac m2\sum_x\lambda(x)^TC\lambda(x)\right\|_{
\mathrm{GOOD},1024a}
=
\left\|\frac m2\sum_x\lambda(x)^TC\lambda(x)\right\|_{
\mathrm{global},1024a}
=6|m|h_{\mathrm{fine}}^2e^{1024a}.
\]

Here \(a\) is the fixed support exponent of the input norm, not the lattice
spacing. The complete exponential separately has the exact one-site norm
\((1+|m|h_{\mathrm{fine}}^2)^6\).

A useful direct composition of the actual constants is obtained from canonical
equation (12):

\[
\Lambda\ge1,\qquad
h_{\mathrm{fine}}
=\sqrt{2\Lambda}+\Lambda(432\sqrt3+1)+1
>432\sqrt3.
\]

For recentering from zero by the enlarged auxiliary-gap endpoint, the compensator alone therefore costs

\[
|m|=\frac1{216}
\quad\Longrightarrow\quad
6|m|h_{\mathrm{fine}}^2e^{1024a}
>
\frac{3\cdot432^2}{36}
=15552,
\]

whereas the complete GOOD allowance is at most
\(\epsilon_{\mathrm P}/27\le1/27\).
The strict lower bound divided by this maximal allowance is \(419904\).
Thus a recentering of this size does not fit the unchanged compensated-input
budget. This is not a restriction on a physical mass that is already placed
inside the chosen reference with no such recentering interaction.

The actual sufficient singleton condition remains

\[
|m|\le
\frac{\epsilon_{\mathrm P}}
     {162h_{\mathrm{fine}}^2e^{1024a}}
<
\frac1{90699264}.
\]

This last numerical bound is only a coarse upper bound on the old component's
sufficient mass allowance; it is not a necessary bound on the physical mass.
A scalar mass may tend to zero and eventually meet the actual condition.
Other generated terms, the curvature compensator and every source term must
still share the same GOOD and global budgets. They cannot each spend the
entire allowance. The scalar gauge compensator in section 1 remains an
additional obstruction.

Recomputing the complete inverse/support construction using the improved
accretivity may improve \(h_{\mathrm{fine}}\) and the input constants. PR73
explicitly does not perform that recomputation. It would still not cancel
the sixth-order physical gauge mismatch.

Sources: [PR73 all-depth gap](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/closure/all_depth_reference_gap.md), equations (14)–(17);
[PR73 mass calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/mass/critical_mass_precision.md), equations (16)–(18);
[canonical complete input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a573a6a4aab8412655530317e6e4fae2dac7e617/n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md), equations (12)–(14).

## 3. Exact mass transport still requires shrinking microscopic precision

On the allowed flat thermal background in PR73, the exact repeated mass
channel is

\[
D_b(0;m)=\frac{2bm}{2+(b-1)m}.
\]

Using the old terminal tolerance gives exactly

\[
|D_b(0;m)|\le\frac1{2592}
\iff
-\frac2{5185b-1}\le m\le\frac2{5183b+1}.
\]

As an elementary comparison, replacing the tolerance in this one channel by
the new number \(1/216\) gives

\[
|D_b(0;m)|\le\frac1{216}
\iff
-\frac2{433b-1}\le m\le\frac2{431b+1}.
\]

At the two endpoints substitution gives respectively \(-1/216\) and
\(1/216\). On the other side of the reference pole
\(m=-2/(b-1)\), the same rational function is greater than \(2\), so no
second interval is missed.

This comparison is a necessary constant-channel diagnostic if one attempts to
put that entire difference into the expanded current-reference tolerance.
It is not a proof that the complete blocked mass dependence is a scalar
shift, nor that every momentum or interaction lies in the reference domain.

At fixed terminal physical resolution, both endpoint magnitudes still tend
to zero with \(b\to\infty\). The massless requirement is unchanged:

\[
D_b(0;m)\longrightarrow0
\iff bm\longrightarrow0
\iff m/a\longrightarrow0,
\]

where the final \(a\) now means the original physical spacing, as in PR73's
mass theorem. In particular, for fixed positive \(C,K\) and fixed positive
integer \(p\),

\[
\frac{C(433b-1)}2
\left(\frac K{\log N}\right)^p\longrightarrow\infty,
\qquad b=RN/\ell.
\]

A fixed-order mass upper bound of that form does not imply the new endpoint
condition either. This statement is about the insufficiency of the bound, not
a lower bound on the actual interacting remainder.

Source: [PR73 mass theorem, sections 2–6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/mass/critical_mass_precision.md).
The new \(433,431\) endpoint arithmetic is checked in the accompanying replay.

## 4. The source Gram result and smooth-spectator obstruction are compatible

PR80 gives the exact full coefficient Gram matrix

\[
\begin{pmatrix}M&0\\0&M^T\end{pmatrix},\qquad
M^{-1}=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),
\]

and therefore

\[
\|\widehat{h\lambda}\|\le\frac{\|h\|_2}{\sqrt{m+1}},
\qquad m>-1.
\]

Its spacetime physical-smearing estimate is

\[
\frac a{\sqrt{m+1}}
\sum_t\sup_{U_t}
\left(a^3\sum_x\|f(t,x;U_t)\|^2\right)^{1/2}.
\]

This uses gauge-invariant insertions on each slice, coefficients depending
only on that slice's spatial links, and the same physical thermal Hilbert
space. The mass interval already contains every compact subinterval of
\(m>-1\). If the actual microscopic mass happens to satisfy
\(|m|\le1/216\), its linear constant is at most \(\sqrt{216/215}\)
without invoking PR73. PR73's current-reference mass is not automatically
that microscopic mass.

For the full gauge-spectator class, PR73 proves the different exact equality

\[
\sup_{\substack{O\ \mathrm{smooth,\ real,\ gauge\ invariant}\\
                \|O\|_\infty\le1}}
|\langle O\rangle_m|
=\frac{Z_{\mathrm{abs}}(m)}{Z_m}.
\]

The witnesses \(O_\epsilon=w_m/\sqrt{w_m^2+\epsilon^2}\) are generally
functions of the whole history. PR80 supplies no decomposition of them into
physical slice operators with a uniform sum of operator norms. The equality
neither proves that the actual partition ratio diverges nor contradicts the
physical transfer estimate; it identifies the separate missing comparison.

The retained source problem is stronger in another direction:

\[
G(V,\chi,\eta)
=e^{\chi^TC\chi/(2c_j)}
 \frac{\rho_j(V,\chi,\eta)}{\rho_j(V,0,0)}.
\]

Its norm sums all original/terminal mixed coefficients with absolute values
and takes a separate supremum over the prescribed terminal gauge field.
A gauge-integrated physical thermal expectation does not bound that quotient.
The terminal pin need not factor into slice-local physical insertions; charged
intermediate sectors and full gauge-history dressing remain unhandled.

There is also a complete physical composite already outside a uniform
bounded-operator extension. PR80 proves

\[
\left\|\widehat{a^3\sum_x
 \lambda_{\mathrm{phys}}(x)^TC\lambda_{\mathrm{phys}}(x)/2}
\right\|_{\mathrm{physical}}
\ge\frac{6V_s}{m+7}.
\]

Any gauge-invariant scalar identity subtraction leaves the norm at least
\(3V_s/(m+7)\). Thus fixed spatial smearing cannot make this whole bare
coincident composite uniformly bounded when \(V_s=(R/a)^3\). Energy-domain
or distributional renormalization remains possible but requires a new theorem.

Sources: [PR80 proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/787fb8827a36e69d3ba0f25cefe5a3112d5ce82f/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md), equations (4),(7),(11),(14);
[PR73 smooth duality proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/sources/smooth_spectator_normalization.md);
[actual retained source norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/270710e6ce458e376997b17bdf79bb1b84af8bbe/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_contact_norm.md).

## 5. Which result changes the first missing estimate?

| Missing estimate | New result supplied | Still required |
|---|---|---|
| Full physical scalar matching | PR71 determines the full nonlinear classical action on one-axis fields at fixed depth and volume | A complete gauge-covariant nonlinear reference or integration argument paying the entire mismatch, with the required uniform complete support bounds |
| Auxiliary fermion inverse | PR73 closes the stronger all-depth reference-gap calculation | Recomputed complete coefficient/support constants, then admission of the actual generated compensated interaction |
| Physical normalized source hierarchy | PR80 sharpens the existing slice-local physical source theorem | Whole-history and terminal-conditioned bounds, charged-sector comparisons, and renormalized composite estimates at the actual critical mass |
| Microscopic tuning accuracy | PR73 supplies exact free mass transport and compensator norms | Identification of the interacting relevant mass coordinate and its physical-scale precision |

For C15 the requested conclusion remains, for the complete generated
interaction including scalar and every source degree,

\[
\|\text{complete compensated physical output}\|_{\mathrm{GOOD},1024a}
\le\epsilon_{\mathrm P}/27,
\qquad
\|\text{complete compensated physical output}\|_{\mathrm{global},1024a}
\le B_V,
\]

with the originally required scale-uniform constants and source-radius
transport. None of the three contributions proves these inequalities.
The sixth coefficient above is a concrete failure of the currently repaired
scalar reference to provide them through a uniformly small residual.

PR71 advances the first missing scalar calculation from a quadratic/quartic
test to an exact nonlinear axial formula and a verified sixth-order failure.
PR73 and PR80 improve prerequisites and identify interfaces. No composition
supplies a reviewed C14 or C15 closure, and no points are earned by this audit.
