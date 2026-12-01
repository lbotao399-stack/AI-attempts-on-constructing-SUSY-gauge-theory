# Mass reflection does not supply the original admissible anchor

30 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/anchor_reflection`.
Input PR #239: `a3332e6d445366384854f5ca3e9ce80ce0f28ff1`,
tree `1a7a69cf1cb888d6c0a810d61f577eb3deaec0c2`.
Issue 149, task `cliff40-15`, independent Wilson–Majorana BV/QME line.

**Scope:** an anchor audit and exact consequence of the two complete
inherited reflection theorems. Zero new primary method groups, zero
diagnostic groups and zero completion credit. No original interacting
anchor, endpoint sign, determinant margin or admissible small-ratio
sequence is certified. The existing reflection calculations are not
counted again and no duplicate reflection verifier is introduced.

## 1. Exact reflection of the full original functional

Retain throughout

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{1}
\]

In this note, \(W\) means the original Wilson difference in
\(D_W(m)=K+W+m\). The source spinors and readouts retain the
definitions of [the original condition][condition]. A hat is the
complete original unnormalized gauge and Berezin integral; in
particular \(\widehat c_2=Z_Nc_2>0\) on the original mass cap.
The two products in \(P=\widehat s_2\widehat\tau_1-
\widehat s_1\widehat\tau_2\) have independent complete histories.

For even \(N\), the inherited [full source reflection][staggered]
proves the complete substitution

\[
\lambda(x)\longmapsto i(-1)^{x_0+x_1+x_2+x_3}\lambda(x),
\qquad
\big[i(-1)^{x_0+x_1+x_2+x_3}\big]^T
CD_W(m)
\big[i(-1)^{x_0+x_1+x_2+x_3}\big]
=CD_W(-8-m).
\tag{2}
\]

The two displayed site factors act as multiplication operators on
the entire lattice field.
Each original forward and backward shift, including the temporal
seam, is retained. There are twelve Majorana coordinates per site,
so the oriented Jacobian is

\[
\prod_x\big[i(-1)^{x_0+x_1+x_2+x_3}\big]^{-12}=1.
\tag{3}
\]

Consequently \(Z_N(-8-m)=Z_N(m)\), with the original full gauge
weight. Every original Pfaffian coefficient and source polynomial
is transformed, including its value on singular charts.

The complete linear clover sources transform as

\[
\begin{aligned}
\chi(t,\vec x)&\longmapsto
i(-1)^{t+x_1+x_2+x_3}\chi(t,\vec x),\\
S_0(t,\vec x)&\longmapsto
i(-1)^{t+x_1+x_2+x_3}S_0(t,\vec x),\\
T_0(t,\vec x)&\longmapsto
i(-1)^{t+x_1+x_2+x_3}T_0(t,\vec x).
\end{aligned}
\tag{4}
\]

The probe at the origin supplies another factor \(i\). The
centered difference at \(t+1\) and \(t-1\) supplies the same
additional minus sign at both boundary pieces. Since the multiplier
in (4) is scalar, neither original gamma-zero readout is removed.
Write the full modified spatial sum explicitly as a qualifier on
the original readouts; it is not a replacement in the physical
condition. The exact identities are

\[
\begin{aligned}
\widehat c_i(-8-m)
 &=-(-1)^t
 \left.\widehat c_i(m)\right|_{\sum_{\vec x}(-1)^{x_1+x_2+x_3}},\\
\widehat s_i(-8-m)
 &=(-1)^t
 \left.\widehat s_i(m)\right|_{\sum_{\vec x}(-1)^{x_1+x_2+x_3}},\\
\widehat\tau_i(-8-m)
 &=(-1)^t
 \left.\widehat\tau_i(m)\right|_{\sum_{\vec x}(-1)^{x_1+x_2+x_3}},
 \qquad i=1,2,\\
P(-8-m)
 &=\left.P(m)\right|_{\sum_{\vec x}(-1)^{x_1+x_2+x_3}},\\
\widehat\delta(-8-m)
 &=-\left.\widehat\delta(m)\right|_{\sum_{\vec x}(-1)^{x_1+x_2+x_3}}.
\end{aligned}
\tag{5}
\]

In the last two lines each complete sink sum in each independent
factor has the displayed staggered weight. The probe is still the
complete probe at the origin. Therefore, wherever both displayed
current denominators are nonzero,

\[
\boxed{
\frac{P(-8-m)}{[Z_N(-8-m)c_2(-8-m)]^2}
=
\left.
\frac{P(m)}{[Z_N(m)c_2(m)]^2}
\right|_{\sum_{\vec x}(-1)^{x_1+x_2+x_3}}.
}
\tag{6}
\]

The denominator on the right is the complete staggered-current
readout, not the original actual \(c_2\). The inherited positive
original-current theorem supplies no nonzero bound for that
different readout. The numerator sign in (6) is unchanged. In
particular even at the reflection's fixed mass there is no
oddness equation forcing the original numerator to vanish.

The exact cap image and fixed point are

\[
\begin{aligned}
-8-[-1/2592,1/2592]
 &=[-20737/2592,-20735/2592],\\
[-20737/2592,-20735/2592]\cap[-1/2592,1/2592]
 &=\varnothing,\\
-8-m=m&\quad\Longleftrightarrow\quad m=-4.
\end{aligned}
\tag{7}
\]

At \(N=36\), \(t=12\), so the signs in (5) are explicitly
\(-1\) for both current readouts and \(+1\) for both response
rows. The source momentum is \((\pi,\pi,\pi)\), not zero.
Translations, coordinate reflections and spatial permutations do
not turn that momentum into zero. The SU(2) center acts trivially
on the adjoint field and does not remove the alternating source
factor.

For odd \(N\), multiplication by the sign in (2) changes each
periodic spatial spin boundary to antiperiodic and the original
antiperiodic temporal boundary to periodic. The transformation then
relates different spin structures. It is not an identity between
two masses of the original odd-period thermal functional. Keeping
even and odd admitted histories therefore does not repair (7).

## 2. The transformations cannot be composed into a cap anchor

The inherited [axial reflection with its full insertion][axial]
uses \(\lambda\mapsto i\gamma_5\lambda\), has unit oriented
Jacobian and preserves the original spin boundaries. Applying
it, the even-period staggering, and their composition to the
full quadratic form gives exactly

| Field substitution | Quadratic operator after extracting the original \(C\) |
|---|---|
| \(\lambda(x)\) | \(K+W+m\) |
| \(i\gamma_5\lambda(x)\) | \(K-W-m\) |
| \(i(-1)^{x_0+x_1+x_2+x_3}\lambda(x)\) | \(K+W-8-m\) |
| \(-(-1)^{x_0+x_1+x_2+x_3}\gamma_5\lambda(x)\) | \(K-W+8+m\) |

The substitutions commute. Each of the first two nontrivial
substitutions squares to fermion parity, whose action on the full
even source products is the identity. Their product squares to
the identity already on the field. Only the identity and the
staggered mass reflection preserve the Wilson coefficient \(+1\).
The latter is the outside-cap, different-source map (5)–(7).

Returning the axial quadratic form to the original Wilson action
at \(-m\) gives the entire insertion

\[
e^{-\lambda^TC(K-W-m)\lambda/2}
=e^{-\lambda^TCD_W(-m)\lambda/2}
\sum_{k=0}^{6N^4}\frac{(\lambda^TCW\lambda)^k}{k!}.
\tag{8}
\]

The original full spinor sources obey

\[
\begin{aligned}
\chi(i\gamma_5\lambda)&=i\gamma_5\chi(\lambda),\\
S_0(i\gamma_5\lambda)&=-i\gamma_5S_0(\lambda),\\
T_0(i\gamma_5\lambda)&=-i\gamma_5T_0(\lambda),\\
\gamma_5^TC\gamma_5&=C,\qquad
\gamma_5^TC\gamma_0\gamma_5=-C\gamma_0.
\end{aligned}
\]

Thus the six inherited signs, with the full insertion in every
entry, are

| Original amplitude at \(m\) | Original integral at \(-m\) |
|---|---|
| \(\widehat c_1(m)\) | \(-\widehat{\ell_1(\chi_t\chi(0)^T)e^{\lambda^TCW\lambda}}(-m)\) |
| \(\widehat c_2(m)\) | \(+\widehat{\ell_2(\chi_t\chi(0)^T)e^{\lambda^TCW\lambda}}(-m)\) |
| \(\widehat s_1(m)\) | \(+\widehat{\ell_1((\partial_0^cS_0)_t\chi(0)^T)e^{\lambda^TCW\lambda}}(-m)\) |
| \(\widehat s_2(m)\) | \(-\widehat{\ell_2((\partial_0^cS_0)_t\chi(0)^T)e^{\lambda^TCW\lambda}}(-m)\) |
| \(\widehat\tau_1(m)\) | \(+\widehat{\ell_1((\partial_0^cT_0)_t\chi(0)^T)e^{\lambda^TCW\lambda}}(-m)\) |
| \(\widehat\tau_2(m)\) | \(-\widehat{\ell_2((\partial_0^cT_0)_t\chi(0)^T)e^{\lambda^TCW\lambda}}(-m)\) |

Consequently the exact normalized reflected numerator is

\[
\begin{aligned}
\frac{P(m)}{[Z_N(m)c_2(m)]^2}
={}&-\frac{
\widehat{\ell_2((\partial_0^cS_0)_t\chi(0)^T)
e^{\lambda^TCW\lambda}}(-m)
\widehat{\ell_1((\partial_0^cT_0)_t\chi(0)^T)
e^{\lambda^TCW\lambda}}(-m)
}{
\big[\widehat{\ell_2(\chi_t\chi(0)^T)
e^{\lambda^TCW\lambda}}(-m)\big]^2
}\\
&+\frac{
\widehat{\ell_1((\partial_0^cS_0)_t\chi(0)^T)
e^{\lambda^TCW\lambda}}(-m)
\widehat{\ell_2((\partial_0^cT_0)_t\chi(0)^T)
e^{\lambda^TCW\lambda}}(-m)
}{
\big[\widehat{\ell_2(\chi_t\chi(0)^T)
e^{\lambda^TCW\lambda}}(-m)\big]^2
}.
\end{aligned}
\]

The displayed divisor equals the actual divisor at \(m\).
It cannot be replaced by \([Z_N(-m)c_2(-m)]^2\) after deleting
the insertion. The source-free equality for the inserted
partition does not make that replacement.

Under the same axial substitution,
\(\lambda^TCW\lambda\mapsto-\lambda^TCW\lambda\).
Two axial substitutions cancel the two complete finite
exponentials and return the original source products. This is
an identity return; it imposes no zero on their values. The
composition with staggering still retains either the complete
Wilson insertion or the staggered source. No tested composition
returns the original sources and Wilson action while moving
between distinct masses of the original cap.

This conclusion concerns these exact transformations and their
composition. It does not rule out an anchor obtained by a new
signed estimate of the complete physical integral.

## 3. Exact mass-zero target with the original actual c2 divisor

The mass \(m=0\) is admissible. The full axial theorem gives at
that mass

\[
\begin{aligned}
\widehat{e^{\lambda^TCW\lambda}}(0)&=Z_N(0),\\
\widehat{\ell_2(\chi_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(0)&=\widehat c_2(0)>0.
\end{aligned}
\tag{9}
\]

These two equalities are complete interacting identities. They
do not sign the original response products. The original gamma-five
charge identities give opposite signs for the two gamma-zero
readouts, and the complete numerator obeys

\[
\begin{aligned}
P(0)={}&-
\widehat{\ell_2((\partial_0^cS_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(0)
\widehat{\ell_1((\partial_0^cT_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(0)\\
&+
\widehat{\ell_1((\partial_0^cS_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(0)
\widehat{\ell_2((\partial_0^cT_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(0).
\end{aligned}
\tag{10}
\]

Subtract the constant \(k=l=0\) pair in the two finite
exponentials and use the original definition of \(P\). This
gives a fully retained signed target at precisely the original
current signal:

\[
\boxed{\begin{aligned}
\frac{P(0)}{[Z_N(0)c_2(0)]^2}
={}&-\frac1{2[Z_N(0)c_2(0)]^2}
\sum_{\substack{0\le k,l\le6N^4-1\\k+l\ge1}}
\frac1{k!l!}\Bigg\{\\
&\widehat{\ell_2((\partial_0^cS_0)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(0)
\widehat{\ell_1((\partial_0^cT_0)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(0)\\
&-
\widehat{\ell_1((\partial_0^cS_0)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(0)
\widehat{\ell_2((\partial_0^cT_0)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(0)
\Bigg\}.
\end{aligned}}
\tag{11}
\]

Each hat in (11) is a separate complete original gauge and
Berezin integral at \(m=0\) and the same \(\beta_N\).
The upper degree \(6N^4-1\) follows from the full two-gluino
source degree in the original \(12N^4\)-generator algebra.
At \(N=36\) the upper degree in each history is exactly
\(10077695\). All nonconstant pairs are retained. This is a
finite identity, not a truncated approximation or an absolute
coefficient bound. Equation (9) permits the same actual divisor;
it does not cancel the signed numerator in (11).

The two-slice center operation used in the original joint-center
numerator leaves the entire adjoint Wilson matrix and
\(\lambda^TCW\lambda\) unchanged. Thus exact conditional
center integration can precede any bound on (11), retaining the
full Wilson gauge weight and both electric boundary terms. The
same observation does not evaluate the remaining signed adjoint
Haar integral.

## 4. All insertion contacts and history weights remain

For the original odd Ward derivation, the complete insertion
contact is the inherited exact formula

\[
\begin{aligned}
Q_\xi(\lambda^TCW\lambda)
={}&\frac2g\sum_x\xi_x^TC\gamma(F_x^a)(W\lambda)^a_x\\
&+\frac g2\sum_{x,\mu,a}\xi_x^TC\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}W\right)\lambda\right].
\end{aligned}
\tag{12}
\]

Both forward/backward Wilson shifts and all their seam signs
remain. Each term in (11) has the corresponding factor
\(k(\lambda^TCW\lambda)^{k-1}Q_\xi(\lambda^TCW\lambda)\)
in the differentiated history. The full cubic source and all
four-gluino and higher Pfaffian minors remain. No coincident source
map is replaced by a product of separate source maps.

The same-mass [conditional covariance][conditional] still has both
gamma-zero parity classes, both thermal arcs and all ordered
equal-eigenvalue contributions to \(c_2\). Its polynomial-history
term still contains

\[
e^{-80N^3}
\big[(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2\big]
\]

with its actual gamma-zero response and independent histories.
The reflection substitutions are not an identification of the
original physical transition measures at two cap masses. They
supply no cancellation of this weighted term, even at \(m=0\).

## 5. Anchor and uniformity disposition

No value or signed enclosure for the complete right side of (11)
has been evaluated here. Hence \(m=0\) is an admissible candidate
location for an anchor test, not a certified original numerator
anchor or a proposed critical trajectory. The original condition
explicitly excludes selecting bare \(m=0\) as the physical tuning
prescription; no such selection is made here. The reflected
cap and the source-free partition identities supply none either.
The complete [two-mass Pfaffian/resolvent identity][mass] may
transport a controlled original anchor after a sufficiently precise
complete anchor enclosure and its actual-current normalization are
established; this audit does not use it as an anchor itself. An
exact zero or an enclosure crossing zero may be sufficient when
the complete signed transport certifies opposite endpoint signs.

Any future \(N=36\) enclosure of (11) concerns only that cutoff.
An original admissible sequence still requires the same physical
sources and normalized signed control on every required sufficiently
large cutoff, with the original precision, coupling, mass-window,
selection and determinant or removable-zero clauses. The exact
reflection identities hold throughout their stated parity classes;
they do not supply those quantitative uniform estimates.

The reviewed value stays \(1011/25=40.44\). Direct Ward, the
canonical ledger and every original acceptance criterion are
unchanged. All imported files are whole inherited sources pinned
by the companion source-provenance record. No prior verifier was
rerun for this zero-group audit; the cited proofs and their
historical verification records remain unchanged.

[staggered]: ../../b08_longitudinal_control_20261128/endpoints/full_source_mass_reflection.md
[axial]: ../../b08_bv_electric_origin_20261129/endpoints/complete_mass_reflection_defect.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[conditional]: ../../b08_bv_conditional_20261130/conditional/complete_conditional_current_covariance.md
[mass]: ../../b08_bv_conditional_20261130/mass/complete_two_mass_center_resolvent.md
