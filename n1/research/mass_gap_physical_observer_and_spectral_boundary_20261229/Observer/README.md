# U07 | A fixed-threshold test for the measured four-dimensional observer

Import `XuGap.Sprint07PhysicalObserver`. The main namespace is
`XuGap.Sprint07.Actual`. The public input is pinned at
`efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. All claims below concern one
finite regulator unless a history measure is explicitly present.

**Result.** `hidden_iff_optimal` characterizes the kinetic bound on the
unobserved regular space by a simultaneous family of optimal output rows.
It permits repeated eigenvalues, exact equality at the physical cutoff,
and singular observer and high-response Grams. `physical_window` gives a
sufficient test using only a finite window of projected amplitudes, with a
credit for the low part already reproduced. `alias_witness` gives an
obstruction in the opposite direction. `weighted_failure` bounds the
original weighted exceptional mass without choosing measurable duals.

**Status.** These are finite theorems and a conditional history estimate.
The required bounds for the interacting selected history are open. No
claim of a positive uniform physical gap, of convergence, or of a change
to U07, D01.2 or any score is made.

## 1. Which operator and which cut

Use the imported `ActualFiniteSU2OverlapU01.Config n` and `overlap U`.
The fine counting space has four site coordinates, four spin entries and
three colour entries. The native shifts include the sign at each of the
four antiperiodic seams. Let $D$ be this literal half-overlap matrix and
$H=D^*D$. Write $f_i,\lambda_i$ for its orthonormal eigenvectors and
real eigenvalues. `native_eigen` derives the eigen-equation from the
Hermitian matrix theorem. This uses the same indexing and eigenvector
columns as the pinned `ActualD01SpectralProjection` frame.

All cutoffs in the statements are **squared**. Set
$q=q_0^2$, $q_0=a x_N^{-1-\epsilon}$,
$\tau=(a\delta)^2$, and $E=1_{[q,\infty)}(H)$.
The measured retained column $B$ acts on the full fine space.
The proof observer is $Q=(BB^*)^{+1/2}B$, using the reciprocal square
root on the positive range and zero on its kernel. `gram_norm` gives
$\|B^*g_j\|^2=\gamma_j$ for each normalized output Gram eigenvector.
Thus a null Gram direction is orthogonal to every output of $B$, and on
each positive direction normalization is invertible.
`normalized_zero_iff` proves $\ker Q=\ker B$, including zero and
duplicated rows. The normalization precedes the restriction.

The exact target `HiddenGap` is
$$
 Eu=u,\quad Qu=0\quad\Longrightarrow\quad
 \tau\|u\|^2\le\|Du\|^2 .
$$
The existing D01 regular source compression uses a stable output-related
subspace which need not be invariant under $H$. The local detector
inertia calculation concerns a finite penalized Dirichlet block with
adjustable comparison thresholds. Here the kernel is exact, the physical
threshold is fixed, and the tested vectors are global regular vectors.

## 2. Simultaneous optimality, including singular ranges

Write $F=BE$ and let $e_i=\lambda_i$ on the regular indices and
$e_i=\tau$ on excluded ones. Excluded directions have neither observation
nor excess. In the spectral coordinates of $x$, form the analysis maps
$$
 (Lx)_i=\sqrt{(\tau-e_i)_+}\,x_i,\qquad
 (Rx)_i=1_{e_i>\mu}\sqrt{(e_i-\tau)_+}\,x_i,
 \qquad \mu\ge\tau .
$$
At $\mu=\tau$, Parseval gives
$\|Rx\|^2-\|Lx\|^2=\|DEx\|^2-\tau\|Ex\|^2$.
The identity $E^2=E$ then identifies the target with
$\|Lx\|\le\|Rx\|$ on $\ker F$.
For larger $\mu$ the same comparison discards the gain in
$(\tau,\mu]$ and remains sufficient.

Here is the finite-dimensional argument behind `leastDual`.
On $G=R(\ker F)$, send $Rx$ to $Lx$ for $x\in\ker F$.
The comparison makes this well-defined and contractive. Extend by zero
on $G^\perp$ to obtain $A$. Since $L-AR$ kills $\ker F$,
it factors as $CF$ by splitting the surjection onto the range of
$F$. Taking adjoints gives
$$
 L^* w=F^* Z w+R^* K w,\qquad
 Z=C^*,\quad K=A^*,\quad \|Kw\|\le\|w\|.
$$
For any other representation $L^*w=F^*y+R^*v$, testing on
$\ker F$ shows $v-Kw\perp G$. As $Kw\in G$, the same
linear family minimizes the high cost for every direction, even against
independently chosen competitors. Conversely any pointwise family with
this norm bound gives the comparison by testing at $w=Lx$ and
applying Cauchy–Schwarz.

For $z=F^*y=EB^*y$, the equations `Matches` and the cost `mass` are
$$
 z_i=\sqrt{(\tau-e_i)_+}\,w_i\quad(e_i\le\mu),\qquad
 J_\mu(z)=\sum_{e_i>\mu}\frac{|z_i|^2}{e_i-\tau}.
$$
The minimal residual is $-z_i/\sqrt{e_i-\tau}$ above the buffer
and zero elsewhere. `matched_lift` and `lift_matched` prove both directions.
In particular every matching row annihilates the entire threshold image.
A failure to match is already a failed test. The dual test takes **all**
superpositions, so there is no trace factor and testing basis vectors
alone is insufficient. `buffered_schur_iff` proves equivalence for the
buffered comparison. At equality of cutoffs `hidden_iff_optimal` is exact.

For comparison with the primal Schur formulation, take $\mu=\tau$.
Project the output orthogonally off the image of the equality block, with
projection $C_0$. Put $F_0=C_0 B_{<}$,
$G_0=C_0 B_{>}(H_{>}-\tau I)^{-1/2}$, using regular indices.
A low vector $l$ is completable exactly when $F_0l\in\operatorname{ran}G_0$.
Then its minimum high cost is
$\langle F_0l,(G_0G_0^*)^+F_0l\rangle$, by projecting a solution of
$G_0v=-F_0l$ off the kernel. This comparison explains the feasible-range
restriction. The Lean proof uses the range splitting above and needs no
matrix pseudoinverse identity. For example an observed low mode with
zero high image can be infeasible, whereas cancellation by an equality
mode can make it feasible at zero cost.

## 3. Actual path rows and the finite window

For each fixed earlier digit and path order, the last four-dimensional
digit identifies a bijection between coarse roots times the digit cell
and fine sites. `step_row` and `step_column` derive row sum 1 and column
sum $L^{-4}$. `joint_row`, `joint_column` and `joint_retained` propagate
these identities and the ordered product of transports by composition.
The path labels are finite averaging choices within one history. The
transports are fibre isometries and can carry every auxiliary root frame
and seam sign. At total spacing ratio $b$ and accumulated log-wave
$W$, `measured` is
$$
 (Bx)_r=\sigma b^2\sum_{a=(t,o)}p_{ra}T_{ra}x_t,\qquad
 \sigma=e^{W/2}/\sqrt b .
$$
The weight convention keeps the original unscaled factor
$e^{W/2}b^{3/2}$. `measured_comp` proves the cumulative wave law.
Jensen at each root followed by column occupancy cancels $b^4$
exactly. Duality and the regular projection give
$\|EB^*y\|^2\le e^W\|y\|^2/b$.
`path_coefficient` gives, with the inner product linear in the second slot,
$$
 z_i=1_{\lambda_i\ge q}\sigma b^2
       \sum_{r,a=(t,o)}p_{ra}\langle T_{ra}f_i(t), y_r\rangle .
$$
The squared modulus is taken after summing the transported amplitudes.

Choose any proof cutoff $\rho>\mu$. Define the low credit and the
intermediate excess by
$$
 C(w)=\sum_i(\tau-e_i)_+|w_i|^2,\qquad
 P(z)=\sum_{\mu<e_i<\rho}\frac{\rho-e_i}{e_i-\tau}|z_i|^2 .
$$
For a matching row, `mass_window` proves
$$
 (\rho-\tau)J_\mu(z)+C(w)\le\|z\|^2+P(z).
$$
The formula is exact below $\rho$. Above it the price
$(\rho-\tau)/(e_i-\tau)$ is at most one. Thus `physical_window`
requires, for each $w$, a matching $y$ with
$$
 (e^W/b)\|y\|^2+P(EB^*y)\le (\rho-\tau)\|w\|^2+C(w).
$$
No individual amplitude at or above $\rho$ is required for this test.
For $q\le\lambda_i<\tau$ reproduce the weighted low coordinate. On regular indices with $\tau\le\lambda_i\le\mu$ impose zero. The exact mass test is necessary and sufficient at $\mu=\tau$. The finite-window budget remains only sufficient even at $\mu=\tau$, since it also bounds the tail above $\rho$ and replaces the projected norm by an output bound.

## 4. Near-threshold obstruction and weighted history

If the target holds, `simultaneous_shells` supplies a single linear
family satisfying $\sum_{i\in S}|z_i|^2\le(\rho-\tau)\|w\|^2$
for every regular cluster in $(\tau,\rho]$, including arbitrarily thin
ones. This is a necessary first-power bound. No superlinear decay or
integrability of an untruncated inverse crossing gap is inferred.

For $q\le\lambda_l<\tau$, suppose a finite set of high indices obeys
$B f_i=c_i B f_l+\sum_{j\in T}d_{ij}B f_j$ with $T$ at equality.
Test with the unit direction at $l$. The equality terms disappear,
so `alias_budget` forces
$$
 \sum_i |c_i|^2\frac{\tau-\lambda_l}{\lambda_i-\tau}\le 1.
$$
`alias_witness` turns strict violation into existence of a hidden regular
vector with negative excess. This is conditional on the actual alias
relations. No prevalence of a flat configuration or of an alias
relation under the interacting law is inferred.

`incident_iff` describes failure using finitely many summands $v_i$,
each satisfying $D^*Dv_i=r_i v_i$ and $r_i\ge q$. Zero summands
are allowed. For $u=\sum v_i$, require $Bu=0$ and
$a(\tau\|u\|^2-\|Du\|^2)=1$ with $a\ge0$.
These constraints are closed in the original matrix data and witnesses.
Intersect with closed balls in the full finite-dimensional product and
project compact sets. This proves the exact failure set is a countable
union of compact sets, including rank changes and equality collisions.
`measurable_failure` pulls it back along measurable matrix data.

Use a measurable exceptional set $S$ and a nonnegative measurable weight $M$. For the ordered source choose the preweight history law $\nu$ with the stated Haar marginal and take $M=|g\,\mathrm{fieldWord}/Z_0|$, or a proved measurable majorant including every required mark. Keep the same weight on both sides. Include all histories lacking the designated certificate in $S$. Outside it, require matching rows that reserve
$d\|w\|^2$, $d>0$, in the output norm budget and satisfy
$P(z)\le r(\omega)\|w\|^2$. Then failure outside $S$ implies
$r>d$. `weighted_failure` proves
$$
 \int_{\rm fail} M\,d\nu\le
 \int_S M\,d\nu+
 \int_{S^c} M\min\{1,r_+/d\}\,d\nu .
$$
Lean uses nonnegative extended integrals, including infinite values.
Use a measurable envelope for the ordinary history interpretation.
There is no independence or measurable dual-selection hypothesis.
For ordered words the weight must retain the complete original density,
including its actual vacuum denominator, as in the pinned
`ActualD01HistoryWindow.historyDensity`. A raw probability estimate alone
cannot pay a subsequent, history-dependent marked weight.

## 5. Remaining physical inputs

* Supply the selected history maps, the actual digit partitions, path
  transports, wave and their identification with the retained source
  recorder. The finite step and composition results accept these as data.
  The bare matrix is already the imported literal overlap.
* Establish measurable original matrix inputs and the matching and
  intermediate-window budgets with the required physical scale, on that
  same history. Quantify both weighted terms above for every required
  source and contact. No bound tending to zero is supplied here.
* The exact pointwise gap requires the exact criterion on the required
  histories. A weighted approximation needs its own original error
  accounting. The excluded ultrasoft sector, the continuum limit and
  upstream U04/U05 remain outside this proof.
