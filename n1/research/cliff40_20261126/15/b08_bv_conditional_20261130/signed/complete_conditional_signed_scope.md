# Conditional source signs and the original admissible mass criterion

30 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/conditional_scope`.
Input PR #239: `68306a29bb3d471f80a9a26ea6eef71748582087`,
tree `861cfa68c2399b576c5045c969661a8b6559d950`.
Issue 149, task `cliff40-15`, independent Wilson–Majorana BV/QME line.

**Scope:** a signed acceptance and symmetry audit, with zero new primary
groups, zero diagnostic groups and zero completion credit. The adjoint,
Ward algebra and current normalization used below are inherited. Their
consequences delimit the conditional-covariance search; they are not
counted again. No physical endpoint, determinant margin or admissible
small-ratio sequence is certified.

## 1. The complete adjoint does not exchange the two signs at fixed positive gap

The original complete-source adjoint is equation (9) of the pinned
[Wronskian source][wronskian]. Its proof applies separately to the full
electric and magnetic sums: the electric clover reversal sign is paired
with its original Clifford sign before adding the planes. Thus, with
the original spinor index retained,

\[
\begin{aligned}
T_{\chi_a}^{\dagger}&=(-C\gamma_0)_{ab}T_{\chi_b},\\
T_{\chi^E_a}^{\dagger}&=(-C\gamma_0)_{ab}T_{\chi^E_b},\\
T_{\chi^B_a}^{\dagger}&=(-C\gamma_0)_{ab}T_{\chi^B_b}.
\end{aligned}
\tag{1}
\]

Repeated spinor indices in (1) are contracted over the complete
original spinor. Both temporal electric boundary pieces and the full
coherent density remain. In the original frame, the matrix
\(-C\gamma_0\) is real symmetric and satisfies

\[
(-C\gamma_0)^2=1,
\qquad
(-C\gamma_0)\gamma_0(-C\gamma_0)=-\gamma_0.
\tag{2}
\]

Take the matrix element of (1), then conjugate. Without choosing a
phase for a state or source,

\[
\begin{aligned}
\langle s|T_{\chi_a}|r\rangle
 &=(-C\gamma_0)_{ab}\langle r|T_{\chi_b}|s\rangle^*,\\
\langle s|T_{\chi^E_a}|r\rangle
 &=(-C\gamma_0)_{ab}\langle r|T_{\chi^E_b}|s\rangle^*.
\end{aligned}
\tag{3}
\]

Equations (2)–(3) give the complete contractions

\[
\begin{aligned}
\|\langle s|T_\chi|r\rangle\|^2
 &=\|\langle r|T_\chi|s\rangle\|^2,\\
\langle s|T_\chi|r\rangle^\dagger\gamma_0
 \langle s|T_\chi|r\rangle
 &=-\langle r|T_\chi|s\rangle^\dagger\gamma_0
       \langle r|T_\chi|s\rangle,\\
\operatorname{Re}[\langle s|T_\chi|r\rangle^\dagger
                         \langle s|T_{\chi^E}|r\rangle]
 &=\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
                         \langle r|T_{\chi^E}|s\rangle],\\
\operatorname{Re}[\langle s|T_\chi|r\rangle^\dagger\gamma_0
                         \langle s|T_{\chi^E}|r\rangle]
 &=-\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger\gamma_0
                         \langle r|T_{\chi^E}|s\rangle].
\end{aligned}
\tag{4}
\]

The signed transfer gap reverses simultaneously:
\(E_{sr}=\log(\lambda_s/\lambda_r)=-E_{rs}\). Consequently,
on every nonzero-current unequal-eigenvalue pair,

\[
\begin{aligned}
&\coth(tE_{sr}/2)
\frac{\langle s|T_\chi|r\rangle^\dagger\gamma_0
                       \langle s|T_\chi|r\rangle}
     {\|\langle s|T_\chi|r\rangle\|^2}\\
&\hspace{24pt}=
\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
                       \langle r|T_\chi|s\rangle}
     {\|\langle r|T_\chi|s\rangle\|^2},\\
&\sinh E_{sr}\sinh(tE_{sr}/2)
 =\sinh E_{rs}\sinh(tE_{rs}/2).
\end{aligned}
\tag{5}
\]

Thus the actual derivative-current weight and both variables in its
signed electric covariance are invariant under this joint reversal.
Folding the two original arcs adds these terms. It does not supply
equal positive-gap weights for the two gamma-zero signs, or equality
of their conditional electric means. At zero gap the centered
derivative is zero, while the complete equal-eigenvalue current norm
remains in \(c_2\).

The inherited spatial parity theorem gives a complete change of basis
on every \(\{p,-p\}\) orbit. It does not strengthen (5) to a second
symmetry at fixed ordered positive gap. No claim that all possible
physical symmetries have been classified is needed: the actual
adjoint and spatial parity identities being used do not establish the
missing signed comparison.

## 2. Small gaps and zero current do not authorize a source deletion

The primary normalization is the original complete current trace,

\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}
                  T^{(N-t-2)/2}\right\|_2^2>0.
\tag{6}
\]

The complete current probability includes every ordered
equal-eigenvalue pair. Its derivative multipliers are
\(\sinh E_{rs}\) and \(\sinh E_{rs}\tanh(tE_{rs}/2)\),
with value zero at zero gap. The companion conditional calculation
must use this nonsingular normalization before invoking the secondary
derivative-current covariance.

For completeness, the latter has no compulsory positive lower gap:
for \(t\ge2\) and \(E_{rs}>0\),

\[
\sinh E_{rs}\coth(tE_{rs}/2)
\le\sinh E_{rs}\coth E_{rs}
=\cosh E_{rs}.
\tag{7}
\]

Indeed \(tE_{rs}/2\ge E_{rs}\) and \(\coth\) decreases on the
positive real axis. After multiplication by the original positive
current weights, the right side is bounded by
\([c_2(t-1)+c_2(t+1)]/[2c_2(t)]\); the retained equal-gap
part only enlarges it. This is an integrability check at the actual
current scale, not a small conditional source covariance or an
endpoint sign. No new method group is assigned to (7).

A transition with zero complete current matrix element has zero
weight in (6), and every electric/current mixed contraction there
vanishes. Its complete electric norm can nevertheless be positive.
It must therefore remain in the full electric Gram used to majorize
the conditional electric variance. The bound can be strict. Replacing
that full Gram by a current-supported electric norm would discard
source contributions required by the stated estimate.

## 3. Exact physical signs and determinant at the same mass

Retain throughout

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad
g_N^2=1/\log N,\qquad\beta_N=4\log N,
\qquad J=\lceil64\log N\rceil-2.
\tag{8}
\]

The original Ward algebra, including all Wilson, scalar, source and
cubic contacts, is

\[
\begin{aligned}
\frac{2P}{Z_N^2}
 &=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,\\
2\delta&=W+c_1b_2-c_2b_1,\\
W&=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0,
\qquad G_+=-\partial_0^cc_2>0.
\end{aligned}
\tag{9}
\]

Here \(A\) is the inherited complete electric derivative norm and
\(C\) the signed electric–magnetic derivative contraction, so that
\(\tau_1=-(A+C)\). The exact off-zero and zero-set identities are

\[
\begin{aligned}
\delta&=\frac{W(A+C)}{G_+}
       +\frac{c_1P}{Z_N^2G_+},\\
P=0&\quad\Longrightarrow\quad
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\end{aligned}
\tag{10}
\]

Thus a nonzero complete signed electric mean \((A+C)/G_+\)
excludes a common zero at that mass. Either sign is admissible. A
quantitative physical determinant margin controls the absolute value
of the complete product on the right side of (10). A vanishing conditional covariance does not
determine that mean. Positivity of \(A\), finite conditional
variances and strict but unquantified \(W>0\) do not supply the
required same-mass margin. The stronger condition \(C>0\) is not
added.

For admitted endpoints \(m_-<m_+\), one permissible orientation
of the actual opposite-sign bracket is

\[
\begin{aligned}
\left[mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2\right]_{m=m_-}&<0,\\
\left[mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2\right]_{m=m_+}&>0.
\end{aligned}
\tag{11}
\]

Both sides use the same original coupling family and, when required,
the same prescribed physical output coupling. The cap endpoints are
optional choices. Reversing both inequalities also gives an admissible
bracket; no monotonic orientation in the bare mass is imposed.
The present signed conditional analysis establishes
neither side of (11), nor a nonzero mean in (10) on the feasible zero
set.

## 4. Mass comparison retains the scalar contact and an absolute anchor

For the original full scalar insertion \(\Sigma\), the exact
unnormalized contact is

\[
\widehat s_i^\Sigma+\widehat b_i^\Sigma
        +m\widehat c_i^\Sigma=\widehat c_i.
\tag{12}
\]

The complete mass-contact source proves that its right side cancels
the bare \(W\) term in the derivative of the first equation in
(9). Conditional disintegration does not alter this operator
identity. A mass comparison must keep the scalar insertion in each
of the two independent histories, all coincident source terms and
every complementary Pfaffian coefficient, including singular charts.

A signed two-mass difference of the complete joint-center numerator
would constrain the displacement between its actual endpoint values.
It still needs an absolute signed endpoint anchor to give (11).
Comparing \(P/(Z_Nc_2)^2\) at two masses also requires the
difference of the two actual positive denominators; using one mass's
current law at the other mass is not an identity. No mass derivative
or resolvent order by itself restores the canceled positive term.

The history-exchange factor

\[
(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2
\tag{13}
\]

retains its full gamma-zero weight. At a fixed transfer gap,
\((\lambda_r-\lambda_s)^2
=4\lambda_r\lambda_s\sinh^2(E_{rs}/2)\) still depends on the
retained geometric transfer factor. Conditioning on gap and parity
does not identify that factor across the two histories. The equation
\(P=0\) is therefore not permission to cancel (13).

## 5. The unchanged residual alternative

On the original regular set, the exact residual is

\[
\frac{P}{\widehat\delta}
=\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
       {W+c_1b_2-c_2b_1}.
\tag{14}
\]

The alternative remains an original admissible same-family sequence
for which

\[
N\left|\frac{P}{\widehat\delta}\right|\longrightarrow0,
\tag{15}
\]

with all original cutoff, mass-window, coupling, output-coupling and
selection quantifiers: for every positive physical precision, all
sufficiently large required cutoffs must admit a regular mass whose
original \(N\)-scaled physical residual is smaller, with the actual
choices or effective selection data required by the construction.
An isolated favorable subsequence is insufficient when the required
cutoff family is larger. An originally permitted removable common
zero requires the full relative vanishing orders and a nearby
regular prescription. A common zero alone does not make (14)
defined. Neither a small absolute numerator nor a finite conditional
variance proves (15) without the corresponding physical denominator
control. Exact roots at every cutoff, unique roots, positive mass
slopes, uniformly bounded mixing and a prescribed lower transfer gap
are not added. Uniform compatibility as an interacting trajectory and
the complete critical source/locality domain remain the separate
B08.4 and B08.5 obligations.

No actual signed endpoint, determinant exclusion at the resulting
zeros or admissible small-ratio sequence is obtained. B08.3.3,
B08.3.4 and B08.3.5 remain open. The reviewed value stays
\(1011/25=40.44\); \(809/20=40.45\) is not established.
The direct Ward lane and canonical ledger remain unchanged.

All imported files are whole pinned sources; their exact base-tree
blob identities and byte hashes are in `source_provenance.json`.
The finite checks and internal AI reviews have no external human or
formal proof status.

[wronskian]: ../../b08_bv_longitudinal_20261130/parity/inputs/physical_current_discrete_wronskian.md
