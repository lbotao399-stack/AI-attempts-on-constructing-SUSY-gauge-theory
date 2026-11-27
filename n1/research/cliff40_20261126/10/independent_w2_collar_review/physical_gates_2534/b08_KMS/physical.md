# Exact reflection and the full physical Ward spectral determinant

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, mass agent /root/mass.
Task stage41-physical-20261125,
[Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107),
under Issue 104; Wilson–Majorana criterion B08.
Canonical input: 2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb.

This note proves identities in the actual compact Wilson integral and its
complete physical transfer. It does not prove the determinant sign or an
interacting mass trajectory at the prescribed separation $t=N/3$.
No fields, source degrees, contact terms or states are removed.

## 1. Pinned definitions and complete spinor contractions

The original Ward condition and its author attribution are those of
[PR75, README, at 437bce05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
by Claude Code, claude-fable-5-2, under Li Botao; its Git blob is
9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba.
The complete local current and Wilson action are
[current_and_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
blob 05529a8a27a14f7d99d927dc5f1daac5a51e85f5.
The newly available physical transfer insertions are
[PR105, README](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b4a66ceb81c213c5c6a01308e2c49afa52611745/n1/research/wilson_physical_flux_current/README.md),
blob 6b5094ecba3c8197d373a0512f3412a8f6254114, and its
[current review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b4a66ceb81c213c5c6a01308e2c49afa52611745/n1/research/wilson_physical_flux_current/current_review.md),
blob a9f846c6c9024805c4ebe89c2d0fe30ca42f233d.

Retain periodic compact links, periodic spatial spin and antiperiodic
temporal spin, one adjoint Majorana field, Wilson parameter one, all
four clover leaves in each of the six planes, and the original oriented
Berezin measure. The original four-component spinors satisfy

\[
\chi=\chi^E+\chi^B,\qquad
T_0=\gamma_0\chi^E,\qquad
S_0=\gamma_0\chi-2T_0.
\tag{1}
\]

These are pointwise identities of the original fields. In particular,
$\gamma_0$ anticommutes with each spatial $\gamma_i$, commutes with each
spatial bivector, and has square one.

For the original probe $O_\beta=\chi_\beta(0)$ and complete spatial
slice sum $\Phi_t$, keep

\[
\mathcal G^\Phi_{\alpha\beta}(t)
=\langle\Phi_{t,\alpha}O_\beta\rangle_m,\qquad
\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G),\qquad
\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G).
\tag{2}
\]

The original six amplitudes are $c_i=\ell_i(\mathcal G^\chi)$,
$\tau_i=\ell_i(\mathcal G^{\partial_0^cT_0})$ and
$s_i=\ell_i(\mathcal G^{\partial_0^cS_0})$. The central difference is
exactly one half of the forward minus backward shift. Hats and $P$
retain PR75's meaning:

\[
\delta=c_1\tau_2-c_2\tau_1,\qquad
\widehat\delta=Z_N(m)^2\delta,\qquad
\frac{P}{Z_N(m)^2}=s_2\tau_1-s_1\tau_2.
\tag{3}
\]

Left multiplication of the sink spinor in (2) gives, without any
transpose of that spinor,

\[
\begin{aligned}
\tau_1(t)&=\partial_0^c\ell_2(\mathcal G^{\chi^E})(t),&
\tau_2(t)&=\partial_0^c\ell_1(\mathcal G^{\chi^E})(t),\\
s_1(t)&=\partial_0^c c_2(t)-2\tau_1(t),&
s_2(t)&=\partial_0^c c_1(t)-2\tau_2(t).
\end{aligned}
\tag{4}
\]

Consequently the original determinants are exactly

\[
\begin{aligned}
\delta(t)
&=c_1(t)\partial_0^c\ell_1(\mathcal G^{\chi^E})(t)
 -c_2(t)\partial_0^c\ell_2(\mathcal G^{\chi^E})(t),\\
\frac{P(t)}{Z_N(m)^2}
&=\bigl(\partial_0^c c_1(t)\bigr)\tau_1(t)
 -\bigl(\partial_0^c c_2(t)\bigr)\tau_2(t).
\end{aligned}
\tag{5}
\]

Every mixed electric–magnetic term remains in the full $\chi$ sink and
probe. Equations (1)–(5) do not replace either by an electric source.

## 2. Exact time reflection of the compact regulator

Use the inherited Euclidean $\gamma_5=\gamma_0\gamma_1\gamma_2\gamma_3$.
The charge-conjugation identities give

\[
\begin{gathered}
(i\gamma_0\gamma_5)^2=I,\qquad
(i\gamma_0\gamma_5)^{-1}\gamma_0(i\gamma_0\gamma_5)=-\gamma_0,\qquad
(i\gamma_0\gamma_5)^{-1}\gamma_i(i\gamma_0\gamma_5)=\gamma_i,\\
(i\gamma_0\gamma_5)^TC(i\gamma_0\gamma_5)=C,\qquad
(i\gamma_0\gamma_5)^TC\gamma_0(i\gamma_0\gamma_5)=-C\gamma_0,\qquad
\det(i\gamma_0\gamma_5)=1.
\end{gathered}
\tag{6}
\]

For the last two statements, $\gamma_\mu^TC=-C\gamma_\mu$ implies
$\gamma_5^TC=C\gamma_5$ and
$(\gamma_0\gamma_5)^TC=C\gamma_0\gamma_5$.
The square of $\gamma_0\gamma_5$ is $-I$, so the factor $i$ in
(6) is essential for the mass bilinear. The matrix
$i\gamma_0\gamma_5$ has two eigenvalues of each sign, since it squares
to one and has zero trace. This proves its determinant statement.

Reflect the actual link and gluino variables by

\[
\begin{aligned}
U_0(t,\boldsymbol x)&\longmapsto
 U_0(-t-1,\boldsymbol x)^\dagger,\\
U_i(t,\boldsymbol x)&\longmapsto U_i(-t,\boldsymbol x),\\
\lambda(t,\boldsymbol x)&\longmapsto
 (i\gamma_0\gamma_5)\lambda(-t,\boldsymbol x).
\end{aligned}
\tag{7}
\]

Links are extended periodically; the gluino in (7) is extended
antiperiodically. Thus, for representatives $0\le t<N$, the factor
relating $\lambda(-t)$ to $\lambda(N-t)$ is minus one when $t>0$,
and is plus one at $t=0$. Omitting this sign reverses the conclusion
below.

Haar measure is invariant under (7). Each plaquette is carried to a
plaquette or its inverse, with its original basepoint transported by
the reflection; its fundamental trace and the full Wilson action are
unchanged. For each temporal clover, reflection interchanges the first
and second of the four listed paths after inversion, and likewise the
third and fourth. Each magnetic path retains its orientation.
Therefore, at the reflected basepoint,

\[
F_{0i}(t,\boldsymbol x)\longmapsto-F_{0i}(-t,\boldsymbol x),\qquad
F_{ij}(t,\boldsymbol x)\longmapsto F_{ij}(-t,\boldsymbol x).
\tag{8}
\]

The temporal covariant forward shift is exchanged with its backward
shift. The spatial shifts keep their directions. The spin identities
in (6), including the temporal seam sign in (7), consequently preserve
the complete Wilson fermion action. The site permutation exchanges
blocks of twelve Majorana generators, hence has positive determinant.
Every additional temporal sign acts on all twelve generators at that
site and also has determinant one. Equation (6) gives determinant one
for the spin transformation in each of the three colors. The full
oriented Berezin measure is therefore unchanged.

Combining (6) and (8) shows that both $\chi^E$ and $\chi^B$ transform
as the full spinor in (7):

\[
\chi^E(t,\boldsymbol x)\longmapsto
 (i\gamma_0\gamma_5)\chi^E(-t,\boldsymbol x),\qquad
\chi^B(t,\boldsymbol x)\longmapsto
 (i\gamma_0\gamma_5)\chi^B(-t,\boldsymbol x).
\tag{9}
\]

This is a change of variables of the entire source polynomial. It holds
before division by a background Pfaffian and on every kernel stratum;
all source degrees and coincident source coefficients transform under
the same invertible map.

## 3. Actual midpoint cancellation, and the prescribed non-midpoint test

Apply (7) to (2), using (9) for the sink and the original full probe.
Equation (6) first gives even parity under $t\mapsto-t$ for $\ell_1$
and odd parity for $\ell_2$. Antiperiodicity of the sink then gives

\[
\begin{aligned}
\ell_1(\mathcal G^\Phi)(N-t)&=-\ell_1(\mathcal G^\Phi)(t),\\
\ell_2(\mathcal G^\Phi)(N-t)&=\phantom{-}\ell_2(\mathcal G^\Phi)(t),
\qquad \Phi=\chi,\chi^E,\chi^B .
\end{aligned}
\tag{10}
\]

The same statements hold for the unnormalized amplitudes for every
real $m$. They hold after normalization whenever $Z_N(m)\ne0$, in
particular for every $m>-1$ by the previously proved complete transfer
normalization. No Pfaffian positivity at a fixed gauge field is needed.

Taking the actual central differences in (4) gives

\[
\begin{array}{c|rrrrrr}
&c_1&c_2&\tau_1&\tau_2&s_1&s_2\\ \hline
t\mapsto N-t&-c_1&c_2&-\tau_1&\tau_2&-s_1&s_2 .
\end{array}
\tag{11}
\]

Hence

\[
\delta(N-t)=-\delta(t),\qquad P(N-t)=-P(t).
\tag{12}
\]

For even $N$ and separated midpoint supports this proves

\[
c_1(N/2)=\tau_1(N/2)=s_1(N/2)=0,\qquad
\widehat\delta(N/2)=P(N/2)=0.
\tag{13}
\]

These are exact zeros at every coupling and bare mass, not limiting
estimates. The unnormalized identities are polynomial identities in
$m$, so every mass derivative of both expressions in (13) also vanishes.
Equivalently, the original mass mark
$\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x$ is invariant under (7);
all of its coincident insertions obey the same reflection law.

The original renormalization condition remains at $t=N/3$.
For $3\mid N$ the symmetry relates that time to $2N/3$, and gives the
same quotient $P/\widehat\delta$ when its denominator is nonzero.
It supplies no sign at either time. In particular, PR105's positive
electric kinetic contact is compatible with the exact zero (13);
it cannot itself be a lower bound for the original Ward determinant.
No midpoint value is substituted into the mass prescription.

## 4. Complete transfer strips and their spectral weights

The following identity concerns $4\le t\le N-4$. Thus the original
prescription is covered for $3\mid N$, $N\ge12$, including both shifts
in its central difference.

Use the positive spatially centered transfer from the original
coherent construction on the full physical Hilbert space. Its
kinetic-centered version in PR105 is related by the full polar unitary;
both describe the same traces. Use $T_O$ for the marked transfer, as in
PR105, with this explicit convention: **each mark in this section
contains two complete time steps**. Its boundaries are one slice
before and one slice after the source center. The internal coherent
integral contains the original source polynomial; boundary gauge
multiplications are retained. A one-step representation is embedded
by adjoining all ordinary factors needed to fill those two steps.

In $T_{\Phi_\alpha}$ the sink is the complete spatial sum. In
$T_{O_\beta}$ the probe is the original point source. The former
retains all spatial sites; the latter retains all electric and magnetic
clover leaves. The two-step convention includes both electric
half-clovers, both coherent gluino rows and their actual temporal
placements. At a shared boundary a joint insertion must instead use
its complete joint coherent polynomial; it must not be replaced by
the product of separately read source operators. The separated
interval used here requires no such replacement.

The exact trace is

\[
\mathcal G^\Phi_{\alpha\beta}(t)
=\frac{1}{Z_N(m)}
\operatorname{Tr}_{\rm phys}
\left[T^{N-t-2}T_{\Phi_\alpha}T^{t-2}T_{O_\beta}\right],
\qquad \Phi=\chi,\chi^E,\chi^B.
\tag{14}
\]

Both marked strips together carry four ordinary transfer steps, so
the total temporal length in (14) is exactly $N$. The complete
spatially centered source dictionary, including its original fermionic
ordering signs, is part of the definition of $T_O$. Changing the
physical source normalization is not permitted.

The original positive transfer is injective and trace class at each
finite regulator. Following PR105's spectral notation, let $\lambda_r>0$
be its eigenvalues and $|r\rangle$ a complete orthonormal eigenbasis.
These $\lambda_r$ are transfer eigenvalues, not the Majorana fields.
Every state of the full physical Hilbert space is included. Then

\[
\mathcal G^\Phi_{\alpha\beta}(t)
=\frac1{Z_N(m)}
\sum_{r,s}\lambda_r^{N-t-2}\lambda_s^{t-2}
\langle r|T_{\Phi_\alpha}|s\rangle
\langle s|T_{O_\beta}|r\rangle.
\tag{15}
\]

The actual central difference is, without introducing inverse transfer
powers,

\[
\begin{aligned}
\partial_0^c\mathcal G^\Phi_{\alpha\beta}(t)
&=\frac1{2Z_N(m)}
\operatorname{Tr}_{\rm phys}\left[
T^{N-t-3}[T_{\Phi_\alpha},T^2]T^{t-3}T_{O_\beta}
\right]\\
&=\frac1{2Z_N(m)}
\sum_{r,s}\lambda_r^{N-t-3}\lambda_s^{t-3}
(\lambda_s^2-\lambda_r^2)
\langle r|T_{\Phi_\alpha}|s\rangle
\langle s|T_{O_\beta}|r\rangle .
\end{aligned}
\tag{16}
\]

In particular, the sign and order in this commutator are fixed by the
forward-minus-backward convention; exchanging them would reverse
every $\tau_i$ and $s_i$.

At a fixed finite lattice the exact marked kernels are bounded:
the compact link kernels and original clovers are bounded and the
complete Fock space on a slice is finite. Positive powers of the
transfer between the disjoint marks give trace-class products.
Hilbert–Schmidt Cauchy–Schwarz proves absolute convergence of (15)
and of the two separately shifted sums in (16). It also justifies
the products of these sums below. There is no spectral cutoff.

## 5. The specific signed matrix elements still needed for B08

Substitute (15)–(16) into (5). The complete original denominator is

\[
\begin{aligned}
\delta(t)
={}&\frac1{2Z_N(m)^2}
\sum_{r,s,u,v}
\lambda_r^{N-t-2}\lambda_s^{t-2}
\lambda_u^{N-t-3}\lambda_v^{t-3}
(\lambda_v^2-\lambda_u^2)\\
&\times\Bigg\{
\ell_1\!\left[
\left(\langle r|T_{\chi_\alpha}|s\rangle
      \langle s|T_{O_\beta}|r\rangle\right)_{\alpha\beta}
\right]
\ell_1\!\left[
\left(\langle u|T_{\chi^E_\alpha}|v\rangle
      \langle v|T_{O_\beta}|u\rangle\right)_{\alpha\beta}
\right]\\
&\hspace{1.1cm}-
\ell_2\!\left[
\left(\langle r|T_{\chi_\alpha}|s\rangle
      \langle s|T_{O_\beta}|r\rangle\right)_{\alpha\beta}
\right]
\ell_2\!\left[
\left(\langle u|T_{\chi^E_\alpha}|v\rangle
      \langle v|T_{O_\beta}|u\rangle\right)_{\alpha\beta}
\right]\Bigg\}.
\end{aligned}
\tag{17}
\]

Here $(\cdot)_{\alpha\beta}$ forms the full four-by-four spinor matrix;
the spinor traces are left intact. The source $O$ is still the full
$\chi$ at the origin. Both electric–electric and electric–magnetic
matrix elements occur in the second matrix in (17).

For completeness the numerator has the corresponding exact expression

\[
\begin{aligned}
\frac{P(t)}{Z_N(m)^2}
={}&\frac1{4Z_N(m)^2}
\sum_{r,s,u,v}
\lambda_r^{N-t-3}\lambda_s^{t-3}
\lambda_u^{N-t-3}\lambda_v^{t-3}
(\lambda_s^2-\lambda_r^2)(\lambda_v^2-\lambda_u^2)\\
&\times\Bigg\{
\ell_1\!\left[
\left(\langle r|T_{\chi_\alpha}|s\rangle
      \langle s|T_{O_\beta}|r\rangle\right)_{\alpha\beta}
\right]
\ell_2\!\left[
\left(\langle u|T_{\chi^E_\alpha}|v\rangle
      \langle v|T_{O_\beta}|u\rangle\right)_{\alpha\beta}
\right]\\
&\hspace{1.1cm}-
\ell_2\!\left[
\left(\langle r|T_{\chi_\alpha}|s\rangle
      \langle s|T_{O_\beta}|r\rangle\right)_{\alpha\beta}
\right]
\ell_1\!\left[
\left(\langle u|T_{\chi^E_\alpha}|v\rangle
      \langle v|T_{O_\beta}|u\rangle\right)_{\alpha\beta}
\right]\Bigg\}.
\end{aligned}
\tag{18}
\]

These identities isolate the missing physical data. Transfer positivity
makes the scalar eigenvalue weights positive before the displayed
differences. It does not assign a sign to either mixed spinor
contraction in braces. The energy differences in (16) additionally
remove transitions between equal transfer eigenvalues. A positive
kinetic anticommutator is a different quadratic expression and does
not supply these mixed commutator matrix elements.

The [ordered root in PR81](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md),
blob 8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5, calculates their required
combination after taking weak coupling at each fixed period. It does
not control (17) at the simultaneously growing period and shifted
mass interval on $g_N^2=K_0/\log N$. PR105's uniform bounded-probe
theorem also does not admit the original full $\chi/g$ probe merely
from its name: that probe is not an established uniformly bounded
time-analytic operator.

Thus the concrete unresolved task is the signed, mixed electric/full
source expression (17) and the relative complete mass response of
(18), on the unchanged admitted shifted interval at $t=N/3$.
The [complete thermal-state response](thermal_state_mass_response.md)
gives a new quantitative actual-model bound for bounded physical
tests, while explicitly retaining this source-domain limitation.

## 6. Verification boundary

The accompanying exact verifier checks the charge frame, all temporal
seam signs, literal noncommuting clover paths, the full four-component
and three-color source rows, and the complete transfer-word formulas.
It also checks the separate thermal-state differentiation formula.
Its certificate records the executed counts. Finite algebra checks
do not evaluate the interacting sum (17) or prove its sign.

No B08 completion or additional construction point is claimed.
