# Measured ordinary arguments and incident contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

Use [Start](start.md) on its positive interval. Write
$g=\sqrt a\,v^T$ for an elementary ordinary row of one
chirality with the actual measured data in
[Ordinary §1](../overlap_adjoint_20261205/overlap_joint_schedule_ordinary_dec26.md).
There is no noise birth in $g$. On the path types we use
only a signed estimate with **two** word sites, followed by
[Source (4)](source.md). This avoids a distance loss for
unscaled coordinates with a mass insertion.

## 1. One measured pair

For every such $g$,
$$
       \|g\|\le\sqrt a\,P_N\quad\hbox{on every draw},\qquad
                  [P_m(g)]_m\le P_N a^{4/5}.                       \tag{1}
$$
The first bound uses the disjoint counting budgets at each
width, at most $C_d(1+y)$ widths, and the pointwise local
envelopes. For the second, $P_m$ is a positive Hermitian
quadratic form on each chiral row. The local part is covered
by [Local (2)](local.md). Separate the finite path types
and the widths, using Cauchy–Schwarz in their sum, so the
loss is at most a polynomial.

At a fixed width take one path row with its deterministic
root weights and spin data. Include path reversals in the
matrix order and the seams as in Ordinary §3. In the
integrated quadratic cross terms between distinct roots
vanish by independent site rotations. Indeed the endpoint
actions cancel at their row slots, and every intervening
rotation cancels inside its own transport. The two root
actions alone remain even if a root lies on the other path.
A single adjoint at a root integrates to zero. The massive
action and the empty output are invariant. For rays use
the specified anchor. Thus it suffices to work at a
single common root with endpoint weights $c_x$ of
$\sum_x |c_x|^2\le1$ before $\sqrt a$. Bounded spin and
color components only change the constants. Sum afterwards
with the squared root weights. The extra fixed corners
and rays allow the same estimate by their counting norms.

Set $D_*=\lceil a^{-1/20}\rceil$ as in [Links §3](links.md).
For endpoints within $100D_*$ use Links (2) with two
unscaled coordinates and zero lengths. All transport
matrices are bounded. The integral is bounded by
$P_N$ per coordinate pair. The weighted count of near
pairs is at most $C D_*^4$ by
$2|c_x c_z|\le |c_x|^2+|c_z|^2$. For the remaining
pairs use the longer path from the common root. Its
length is at least $50D_*$. The portion between $D_*$
and $2D_*$ steps back from its endpoint avoids the
second path and both endpoints by
[Paths §1](../overlap_adjoint_20261205/overlap_spectrum_paths_dec25.md).
Indeed both lifted paths are shortest in the lattice
one-norm by monotonicity and the span restrictions. At a
point of the second path within distance $r$ of the
first endpoint, the remaining length to the second
endpoint would be at most $r$ by the order of the
lengths. This would put the two endpoints within $2r$.
The margins hold also for equal lengths.

Use the first consequence in Links §3 on this one
adjoint traversal with the two original word sites.
The complementary products do not read the selected
links. The ordered signed integral costs at most
$P_N a^8$ before the endpoint weights, which sum in
absolute product to at most $(d/a)^4$. Restoring the
factor $a$ gives
$$
              P_N a\left(D_*^4+a^8(d/a)^4\right)\le P_N a^{4/5}.
$$
This proves (1). The signed cancellation was used before
introducing any multiplier on the drawing. Positivity of
$P_m(g)$ makes (1) applicable in Source (4) with arbitrary
bounded spectators. In particular the two-row test does not
require a chiral restriction on the other end of the cut.

## 2. The finite contact table

Keep $B=B_{s,N}$ and
[Contacts (1)](../overlap_adjoint_20261205/overlap_joint_schedule_contacts_dec26.md).
Use $F_{\rm eq}$ for the corrected equation rows before
$D_m$ and $V$ for the ordinary measured rows before
$\sqrt a$. Take the subtraction
$\exp(-\xi^T F_{\rm eq}D_m C^{-1} F_{\rm eq}^T\xi/2)$
on the **whole** equation list. Completing the massive
Gaussian gives zero corrected self-pair and the original
mixed entries $\sqrt a\,F_{\rm eq}C^{-1}V^T$ and
$F_{\rm eq} C^{-1}B^T$. The algebra is also the original
undivided identity at zero by polynomial continuation.
The birth matrix is exactly the one of Contacts (1),
with no birth on an equation. Write $Z_{\rm c}$ for the
joint mixed and birth exponential there.

In detail, put $w=\sqrt a\,V^T\eta+B^T\zeta$.
On the raw output the remaining ordinary factor is
$$
         e^{w^TC^{-1}w/2}\Phi(U_m\Psi;\sqrt{1-m}\,w) .
$$
Include $Z_{\rm c}$ and the incident equation exponential
$\exp(\xi^T F_{\rm eq} C^{-1}B^T\zeta)$ once. On the
centered output use the chosen incident terms of Contacts
(1), with the physical centered part just displayed.
For different observation levels use the actual composed
rows. Shared births between noisy widths $h,h'$ still
contribute $a(\min(h,h')-1)/2$ in the units there, with
the signed common connectors. No covariance cut is put on
a noise, equation or local operator subtraction.

The conclusions (1), (3) of
[Table](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
hold on the majorant $d\nu_m$. Here are the inputs to that
application.

* In the grid and ray comparisons use Links §3 for the
  single nontrivial long traversal against $\nu_m$.
  This is a linear evaluation. The run counts, cancellation
  of common descents, surviving axial connectors, rotations
  at small roots and repeated-link rules in Table §§2–3
  are deterministic or use invariance of this measure.
* Use Local (5) for the local products in Table §4. This
  retains the Gaussian matrix for all sixteen simultaneous
  columns, including the rank-loss rule of the polar tests.
  The same estimate on the squared column norms and the
  polynomial pointwise envelopes give every fixed moment.
  Root rotations, the square budgets and the pointwise
  birth estimate give the remaining moments as there.
* Hölder now applies to all the finite products. In particular
  the $L^1(\nu_m)$ error of replacing any coefficient of
  $Z_{\rm c}$ by its same discrete comparison $\widehat Z$
  is at most $C_{s,d} y^{-1/60}$ at fixed budgets. Its
  $L^q(\nu_m)$ norm is bounded for every fixed finite $q$.
  The original and comparison coefficients separately have
  the pointwise polynomial bounds of Table on these data.

## 3. Reduction before the fixed physical operators

Let $T^{m,\mathrm{ph}}_s$ denote $T^m_s$ with the degree
scaling in Source (1). At any fixed elementary degree the
integrated norm on all exterior outputs, in the common
vacuum units, of the difference between the true joint
coefficient and $Z_{\rm c} T^{m,\mathrm{ph}}_s$ is rapid.
Here $Z_{\rm c}$ still contains the **actual** contacts.
The estimate also holds on every sublist.

To see this, the pointwise cost of each centered
contraction of ordinary rows is at most $P_N/\rho$ by
(1), [Columns (1)](columns.md) and Source (3). On a
term with a measured centered row use (1) and Source
(4) on its incident contraction. Its integrated cost
in probability units is at most $P_N a^{2/5}\rho^{-1/2}$.
Every other contraction costs at most $P_N/\rho$,
including slots of the output since its dimension is
fixed. Every equation incident row
$e=F_{\rm eq} C^{-1}B^T$ has pointwise cost $P_N$ by
the first estimate on $B$ and the equation budgets.
Thus the entire part with a measured centered row is
rapid by Start (2). A fine ordinary contact costs
$aP_N$ by the same counting estimates, so the part
with any such contact is rapid too.

There remains the possible action of at least one
equation row on the **whole** uncut vector. Keep
one such row adjacent to it in exterior order up to
its permutation sign. Use Local (4) and Links §3
on the two types of row, with the physical scaling
as in Source (6). Each additional incident action
costs at most a polynomial in operator norm. Every
remaining contact coefficient costs only a polynomial
on each history. Thus this error costs
$P_N(a^{9/10}+\rho^{1/2})$, also rapid. At this step
there is **no** factor $\rho^{-1}$ to pay. The number
of output coordinates used to read the Hilbert norm
is fixed. This proves the stated reduction and, by
§2, a bounded integrated absolute norm on the uncut
coefficient. It also justifies replacing the reduced
coefficient by $\widehat Z T^{m,\mathrm{ph}}_s$ in
variation with error $C_{s,d}y^{-1/60}$.
