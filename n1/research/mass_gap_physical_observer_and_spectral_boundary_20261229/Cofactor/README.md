# Sharp physical boundary occupancy for the original overlap

The regular near-level part of a sharp-bin crossing has two one-spectrum bounds.
The second one removes the atom at the witnessing boundary. Consequently the
near part tends to zero at **each fixed regulator**, even if a selected boundary
is a persistent spectral height. At every regulator there is also a bound in
terms of visit counts and finite differences of the original positive mass
cofactors. No estimate uniform in the regulator is asserted.

The Lean entry point is `XuGap.Sprint09NativeBudget`. All eight files use
`XuGap.Sprint09`. Source locations and precise ranges below are pinned in
`SOURCES.tsv` at commit `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`.

## 1. Physical data and the quantity bounded

Use the all-four-antiperiodic fermion seams, periodic links, smooth collar
times Wilson factor $g$, product Haar $H$, massless half overlap $D$
and the original massless denominator $Z_0=\int g p_0\,dH$ of
`ActualFiniteSU2OverlapU01.lean`. The all-axis AP positivity and reality inputs
are `actualU2_original_denominator_positive` and
`actualU2_original_denominator_real` in `ActualU2OriginalDenominator.lean`.
Keep the physical spacing $a=d/n$, the
original positive $q=q_N$ of Bands (1) and the chosen physical threshold
$\delta>0$. Take finitely many internal physical cuts $G\subset(0,\delta)$.
Write $B=aG\cup\{a\delta\}$. Use upper-closed bins and active heights
$0<c\le a\delta$, as in `ActualD01HeightProjectionSum.low_projection_difference`.
Diagonal lines 84–92 allow this endpoint convention. Equality has an explicit
treatment below. No cut is shifted to compute a translation average.

At a regular admitted field, the circle and multiplicity identities of
`spectral_mass.md` §§1–2 give $3n^4$ quartets. List the eigenvalues of
$D^*D$ in increasing order with repetitions, taking positions $4j$ from
zero. Denote these values by $c_j^2$ and put $s_j=\sqrt{1-c_j^2}$.
Each nonreal conjugate pair of multiplicity $2r$ per eigenvalue supplies
$r$ quartets. The remaining eigenvalues of $D$ equal one and fill a
multiple of four slots. Define the amplitudes

$$
 P=\prod_j c_j,\qquad M_j=s_j\prod_{i\ne j}c_i,\qquad
 M_{jk}=s_js_k\prod_{i\notin\{j,k\}}c_i\quad(j\ne k).
$$

The original Pfaffian is $\prod_j(c_j^2+m^2 s_j^2)$, so $P^2=p_0$,
$\sum M_j^2=[m^2]\operatorname{Pf}$, and
$\sum_{j<k}M_{jk}^2=[m^4]\operatorname{Pf}$. These are bare, uncentered
coefficients on **one field**. Define $w=q\sqrt{g}$ on the regular
locus and zero elsewhere, and $W(J)=\sum_{j\in J}(wM_j)^2$.
This assigns zero on singular fields only for this regular-vacuum read.
Saturated singular coefficients are separate.

On a regular draw $R=iq(D^{-1}-1)$ has two copies of each sign of
$q s_j/c_j$ per quartet. Indeed for an eigenvalue $z$ of $D$,
$\Re z=|z|^2$ gives $iq(z^{-1}-1)=q\Im z/|z|^2$.
In particular $gp_0 t_i^2=(w M_{j(i)})^2$ for a signed mode $i$.
This is the source conversion in `trace_mark` and `original_regular_strip`.
There is no division by the field Pfaffian. In the notation of the
regular trace measure, the selected one-mark intensity is
$\Lambda_N(I)=Z_0^{-1}\int W(I)\,dH$, and
$\mathbb E_0\operatorname{Tr}(R^2\mathbf 1_I)=4\Lambda_N(I)$
for height selectors. The trace counts all microscopic slots.

For the four original Fourier phases $\Phi_\nu(x)=\exp(2\pi i x^\nu/n)$
in lattice coordinates, set $U_\nu=V^*\Phi_\nu V$. In the physical read,
$V$ is the unitary basis of $R$ in the above order. For each ordered
pair $i,l$, keep the edge when its heights straddle a cut
$c_i\le b<c_l$ or the reverse, and

$$
 |t_i-t_l|<\kappa\sqrt{t_i^2+t_l^2}.
$$

Here a mode inherits the height of its quartet. Sum
$gp_0 |(U_\nu)_{il}|^2 (t_i^2 1_{c_i\le a\delta}+t_l^2 1_{c_l\le a\delta})$
over these edges and phases, counting each ordered edge once per phase even when it crosses several cuts. Call the sum $F_\kappa(V)$ and its supremum over all unitary frames with the signed list fixed $F_\kappa^*$. For a physical eigenframe let $P_t$ denote the spectral projection of $R$ at signed value $t$. Grouping the equal signed eigenvalues $t,u$ gives the squared Hilbert–Schmidt norm $\|P_t\Phi_\nu P_u\|_2^2$ as the phase factor for that block. The same height may carry two different signs.

## 2. Two boundary bounds

Write $T_b(c)$ for the simultaneous inequalities
$(1-\kappa)c\le(1+\kappa)b$ and $(1-\kappa)b\le(1+\kappa)c$.
Use the two index sets

$$
 J=\{j:0<c_j\le a\delta,\ \exists b\in B\ T_b(c_j)\},\qquad
 J^\circ=\{j:\exists b\in B,\ c_j\ne b,\ T_b(c_j)\}.
$$

For $0\le\kappa\le1/3$, the following holds pointwise.

$$
 \boxed{F_\kappa^*\le\min\{32 W(J),\ 160 W(J^\circ)\}.} \tag{1}
$$

The first bound alone holds for $\kappa<1$.
The puncture is relative to the **same witnessing cut**. The second set
includes the outer neighbor on the high side. That neighbor can carry the
cost of an active endpoint lying exactly at the outer cut. The active
indicator in $F$ stays unchanged.

A height equal to one cut can be in the punctured strip of a different cut. Taking the union of the individually punctured strips is essential. Removing every boundary height from the union, or truncating the second selector to the active side, can lose a physical edge.

**Proof.** Nearness implies
$(1-\kappa)|t_l|\le(1+\kappa)|t_i|$ and its reverse.
The same inequalities hold for the heights. For instance, if $c_i>c_l$
then $|t_i|c_i=q s_i<q s_l=|t_l|c_l$, and
$(1-\kappa)c_i\le(1+\kappa)c_l$ follows by multiplication and cancellation
of the strictly positive $|t_l|$.
The other ordering is immediate. Any intermediate cut therefore satisfies
both strip inequalities at both endpoints.

Each phase has unit row and column mass after taking squared moduli.
Charging each active endpoint to itself costs at most eight copies per
mode, hence 32 per quartet. For the second bound choose the endpoint
strictly above the witness. It belongs to $J^\circ$. Since
$(1+\kappa)/(1-\kappa)\le2$, either squared magnitude is at most four
times the other. Charging both endpoints to this one costs at most five
times its mass. This proves (1). The proof also works for a strict upper
endpoint by choosing the strictly lower witness endpoint instead.
The Lean files implement the upper-closed convention throughout.

**Fixed-cutoff limit.** At a fixed field every pair $(c_j,b)$ either
has equality and fails the puncture or has positive separation and fails
the strip for all sufficiently small $\kappa$. Both lists are finite.
Thus $J^\circ$ is eventually empty. Since
$P^2+\sum M_j^2\le\prod(c_j^2+s_j^2)=1$, we have
$W(J^\circ)\le q^2g$. The literal collar is between zero and one.
The trace of each fundamental plaquette has absolute value at most two.
The formal proof uses the coarse finite bound $g\le\exp(16 n^4|\beta|)$.
Dominated convergence at fixed $n$ proves

$$
 \lim_{\kappa\downarrow0} Z_0^{-1}\int F_\kappa^*\,dH=0.
$$

The limit allows atoms at the cuts. It needs no regularity of eigenvalue
branches or chart coverage. In Lean, `native_outer_limit` and `native_near_limit`
prove the unnormalized limits for every null sequence of admissible widths.
Division by the same fixed positive $Z_0$ preserves the limit.

For the edge sum itself, the fixed-regulator limit is uniform over finite cut lists. At a regular field let $h$ be the minimum of $|t_i-t_l|/\sqrt{t_i^2+t_l^2}$ over pairs of unequal heights, with default value one. This minimum is positive since $q_N\sqrt{1-c^2}/c$ is strictly decreasing for $0<c\le1$. Every crossing has unequal heights. Hence for any cuts and any frame the sum is at most $32q_N^2g\,\mathbf1_{h<\kappa}$ by the first bound. Set $h=1$ elsewhere. This measurable bound tends to zero in Haar integral by domination at fixed regulator. The assertion concerns the edge sum. The moving punctured selector need not become empty, and the argument gives no uniformity in the regulator.

## 3. Finite differences in the true source

Use spectra $x,y$ at two different fields, in the same sorted order.
Let $d_i$ be the Euclidean chord between their $(c_i,s_i)$ points and
$E=\sum d_i^2$. All amplitudes on the right in this paragraph are at
$x$. Write
$R_j=d_j P+\sum_{k\ne j} d_k M_{jk}$. For weights $u,v\ge0$, put
$A=uM_j(x), A'=vM_j(y)$ and
$D_j=EA/2+|u-v|M_j+uR_j$. Then

$$
 A-A'\le D_j,\qquad
 |A^2-A'^2|\le\max(2AD_j,2A'D'_j), \tag{2}
$$

where the prime reverses the endpoints. This has no intermediate product
of heights from different fields. To prove it, for two unit pairs
$(r,s),(r',s')$ the identity
$r-r'=d^2r/2+(rs'-sr')s$ gives an upper bound
$d^2r/2+ds$. For products of nonnegative factors, an upper bound on the
loss is the sum of the positive coordinate losses times the other factors
at the starting point. Replace each second factor by its minimum with the first.
This can only increase the loss. Telescoping now replaces each remaining
spectator by a number bounded above by its initial value. Flipping the marked
factor gives $P$, and flipping a spectator gives $M_{jk}$.
Applying the same loss rule to the weight gives the first inequality.
Use $A^2-A'^2\le2A(A-A')$ in both directions for the second.

For any label subset $I$, let $P_{2,I}=\sum_{j\in I}\sum_{k\ne j} M_{jk}^2$.
This is an ordered sum. Cauchy on the spectators, with the diagonal summed
separately, gives $\sum_{j\in I} R_j^2\le2E(P^2+P_{2,I})$.
There is only one vacuum term. Using
$2A(p+r)\le A^2/2+4p^2+4r^2$ with
$p=|u-v|M_j$ and $r=uR_j$ in (2) gives

$$
 W_x(I)\le 2 W_y(I)+2E W_x(I)+8(u-v)^2\sum_{j\in I}M_j^2
           +16u^2E(P^2+P_{2,I}). \tag{3}
$$

Here $W_x,W_y$ use weights $u,v$ respectively. In particular $I$ is
held fixed when reading the comparison weights at $y$. The formula
does not differentiate a sharp mask or assume that labels move together.
It applies across arbitrary finite displacements. At either zero weight
`displacement` pays $W_x(I)$ directly.

## 4. Simultaneous bound for every cutoff

Choose any $m+1$ fixed link configurations $h_0,\ldots,h_m$, writing
$U_k=h_k U$ for componentwise multiplication. For either selector in
(1) let $I_k$ be the selected labels at $U_k$,
$A_{kj}=(w_k M_j(U_k))^2$, $v_j=\#\{k:j\in I_k\}$. Then

$$
 \sum_k W_k(I_k)\le
 \sum_j v_j\left(A_{0j}+\sum_{k<m}|A_{k+1,j}-A_{kj}|\right). \tag{4}
$$

Each summand is bounded by its initial value plus its entire variation.
The visit fraction multiplies **both** terms after averaging. For example,
on a good segment with sample spacing $h>0$ and
$|c_k-c_l|\ge\sigma h |k-l|$, $\sigma>0$, the visit count per cut is at most
$1+\lfloor4\kappa b/((1-\kappa^2)\sigma h)\rfloor$.
This gives linear width dependence up to the sampling error if the
variation and number of segments are controlled. No such slope or
variation estimate is assumed for all fields.
One can compute the absolute differences directly or use (2). For a
second bound sum (3) comparing each $U_k$ to $U_0$.
Call the minimum of these two bounds $C(I)$. If, for a single cut, visits
at least $L$ sample indices apart have height difference greater than
$4\kappa b/(1-\kappa^2)$, at most $L$ indices visit its strip. This
follows from the exact diameter of the strip. The separation need only
be checked on the relevant monotone pieces when adding their counts.
`bad_center_bound` retains the full envelope on every exceptional label.

The Haar integral is invariant under each left translation. All Wilson,
collar and mass factors have stayed in the integrand. For any scale $K$,
`every_cutoff` gives, equivalently on the physical positive denominator,

$$
 \frac{K^2}{Z_0}\int F_\kappa^*\,dH
 \le \frac{K^2}{(m+1)Z_0}
    \int \min\{32 C(J),160 C(J^\circ)\}\,dH . \tag{5}
$$

All minima occur before integration. The translation list may depend on
the cutoff. No independent gauge samples, law of the ordered heights, or
stationarity of the reweighted measure enter the proof.

## 5. Formal scope and remaining input

* `Sprint09Cofactor` proves (2)–(3) and the single-mark identities.
  `Sprint09Near` and `Sprint09Puncture` prove the two bounds and the
  fixed-spectrum argument. `Sprint09Orbit` proves (4), Haar transport,
  the finite separation test and the exceptional-label bound.
* `Sprint09Native` reads the full sorted multiplicity list of the literal
  U01 matrix. Its total definition uses a minimum with one. The theorem
  `fine_energy_bound` removes that minimum under precisely the published
  `ActualU2GWAlgebra.actual_overlap_circle` conclusion on nonzero gauge
  density, using $(1-D)^*(1-D)=1-D^*D$. `Sprint09NativeNear` constructs
  the literal first Fourier phases. `Sprint09NativePuncture` proves (1)
  and the fixed-regulator limits on the U01 link measure.
  `Sprint09NativeBudget` combines the bounds using the original denominator.
* The Lean proofs import the exact U01 gauge and overlap definitions. The
  Kramers multiplicity and Pfaffian identification, the interpretation
  of the signed list as the physical spectrum and positivity of the
  physical denominator use the cited mathematical inputs. They are not
  new Lean proofs of those upstream facts.
* Lean uses nonnegative lower integrals. For the limit argument it chooses
  measurable minorants of equal integral and dominates them by the explicit
  finite cap. The physical integrals agree with ordinary positive integrals.
  Indeed the admitted overlap has the continuous extension in
  `ActualD01CollarEnergyExtension`. Its sorted Hermitian eigenvalues are
  continuous by the min-max formula, since every unit Rayleigh quotient
  changes by at most the operator norm of a perturbation. Regularity is a
  determinant test. The finite masks and products are Borel. For the
  supremum one may use a fixed countable dense subset of the unitary group
  by continuity in the frame. Off support the weighted reads vanish.
  For auxiliary translated labels, even the total series prescription is
  Borel by the Cauchy criterion on finite partial sums with zero assigned
  on divergence. These measurability observations are mathematical
  identifications, separate from the lower-integral proof.
* To obtain a uniform small error, the actual right side of (5), with the
  selected $K_N,\kappa_N$, must be small after normalization on the same
  trajectory. Neither the finite cap nor pointwise disappearance supplies
  that rate. A small width chosen separately at each cutoff need not be
  compatible with other estimates. The proof addresses the regular near
  graph only. It supplies no contact propagation, unrestricted multislot
  or singular saturation theorem, or estimate for the rest of the graph.
  The all-low physical answer can itself be nonzero, as in Physical
  lines 383–399. No U09 or score change follows.
