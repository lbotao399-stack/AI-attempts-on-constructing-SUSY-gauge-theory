# Independent review of the selected state and its translations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, 27 December 2026 UTC.

**Accept [Application (1)–(7)](overlap_gap_application_dec27.md)
under its stated hypotheses** at **d74d7a3149210230848693b38fb36673e57cb9dd**,
proof blob **73c0755ff6ccb44c5aed0196ce2dcff814558b8f**.
I checked all 18 pinned local blobs at this commit and at the
[question](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1085)
commit **0dbd0f4fea2ca8d642bbb20ab43e0678c9dd2626**. All match,
including Uniform. The November PDF has the cited blob
**693327be07b624cd7c98344da10f6c6bab533fbb**. The analytic
construction, including Lemma 125.5 and the adjoint estimates,
is an input to this review.

## One selection

The physical A integral keeps periodic SU(2) links, four
antiperiodic spin axes, massless adjoint Majorana half-overlap,
fixed smooth collar, zero angle, trivial imposed center, positive
exponent, orientation, saturations and the one physical denominator.

In [Pair §1](../mass_gap_20261227/gap_twisted_pair_dec27.md)
the profiles and support reserves precede the fixed ratio $L$.
The lower bounds on the letter weight $h$ in
[Band §5](../mass_gap_20261227/gap_twisted_band_dec27.md)
precede the choice of the reference $x$. For the window
$b(x)=\lceil(\log x)^2\rceil$ the least allowed $n_0$ above
$C_L b(x)$ then meets both the first-box lower thresholds and
$n_0\le3C_L b(x)$. For Pair's auxiliary side $d$,
$$
 \log\frac{n_0d}{b(x)^2}
 \ge \tfrac14\log x-\tfrac38(\log\log x)^2-2\log b(x)
 \longrightarrow+\infty .
$$
Thus the stronger side condition applies to this auxiliary box and
all retained A sides. It imposes no stronger lower bound on $n_0$.
Fix this $d$ from now through the two limits.

[Vacuum §5](overlap_vacuum_energy_zero_dec26.md) selects depths
for all periods and shifts before the displacement $\delta$.
Take the prescribed period indices $i_n$ in Application (1).
Tonelli gives convergence to zero of the limiting energy densities
$e_{i_n}(\delta)$ almost everywhere. Fatou on the **same sequence**
bounds the lower limit of the deficits almost everywhere.
Remove the zero sets for fixed periods and the exceptional sets of
Original step 2 for this sequence. Only then choose the bounded-deficit
subsequence and discard the finite initial segment below $d$.
Vacuum (13) fixes each resulting energy via the **same-side** periodic
comparison at that A period. Pair uses a separate **fixed-side**
periodic comparison. Both use the bare numbers of the physical A box.

In [Common (1)–(4)](overlap_schedule_common_dec26.md)
the new reference grows linearly in the original starting level $s_1$.
The initial side $d n_0 L^{s_1}$ therefore exceeds the square of the
new window $b_0$ for all sufficiently large $s_1$ in the recurring
residue. At level $s$ let $n_s$ be the new side in sites and $b_s$
its window. By [Integration §1](overlap_schedule_step_dec26.md)
one can impose $b_{s+1}\le2b_s$ by delay at each fixed ratio
$L_{s+1}\ge9$. Hence
$$
 \frac{n_{s+1}}{b_{s+1}^2}
 \ge\frac{L_{s+1}}4\,\frac{n_s}{b_s^2}.
$$
The step widths $k(j)$ divide $k(j+1)$, so the next recurring
subresidue is accessible in whole steps beyond every finite list
of entrance thresholds. Cover reserves precede the ratio at their
index. The remaining constants precede placement of that plateau.

Keep the A limits of [Symmetry §6](overlap_schedule_symmetry_dec26.md).
Use [Functional (1)–(9)](../mass_gap_20261227/gap_periodic_functional_dec27.md)
with the numerical A columns, centering and quotient in the periodic
spin box P with flux in plane 12. The diagonal extraction in depths
for all fixed periods and countably dense separated tests preserves
each fixed-period A limit and energy. The subsequent period extraction
preserves the selected four-space state $\omega$ and $e=0$.
No estimate uniform in a joint limit of period and depth is needed.

For the chiral pair constants $\xi,\xi_P$,
[Nonvanishing (8)–(10)](../mass_gap_20261227/gap_nonvanishing_dec27.md)
averages the neutral scalar coefficient $D_r^{\rm av}$ using rotations
on A. The P mean $m_P$ annihilates the variation $qY_r$ at each
interior length $r$. Thus
$$
 |\xi_P-\xi|\le C r^{9/10}
 +\|m_P\|\,|D_r^{\rm av}-qY_r|
 \le C' r^{9/10}.
$$
The two profile integrals for $f,g$ on the unit torus each acquire
$d^4$. Taking $r\downarrow0$ and using Pair (4) gives
$\xi=\xi_P\ge c_{x,f,g}/(C_x d^8\int f\int g)>0$.
This supplies the hypothesis marked open in the
[earlier comparison](../mass_gap_20261227/README.md).
The cited Pair and Functional reviews are same-family AI reviews.

## All field dimensions and signs

Let $A$ now be a homogeneous compactly smeared local polynomial on
$\mathcal D_\infty=\bigcap_{k\ge0}D(H^k)$ for Hamiltonian $H$.
[Operators (8)](overlap_schedule_operators_dec26.md) preserves
every test under the opposite supercharge variation, for every
field dimension. With support radius $\varrho$, time width $\tau$
and plateau radius $r>2\varrho+\tau$, the cutoff difference is
spacelike since $r-\varrho>\tau+\varrho$. Thus Operators (9)
applies twice. For the odd current smear $X$ of Application (3)
and the opposite odd charge $\overline Q$, graded Jacobi gives
$$
 [\{\overline Q,X\},A]
 =[\overline Q,[X,A\}\}+[X,[\overline Q,A\}\}.
$$
Only the variation of the dimension $7/2$ current needs the older
comparison through dimension four. [Algebra (17)](overlap_supercharge_algebra_dec25.md)
gives $+\mathcal C^1/2+\varsigma\mathcal C^3/4$ in this order of
chiralities. The time-row improvements are spatial derivatives.
Their boundary smears commute with $A$. The scalar vanishes at $e=0$.
The sector means vanish by the charge and derivative identities
applied to all rows of (17).

With the spin matrices of [Cone (6), (30)](overlap_forward_cone_dec26.md),
right multiplication by $\mathsf S^T$ gives $1,-\mathrm i\sigma_k$.
The mixed bracket then has coefficients $-aH,-aP_k$ on
$1,\sigma_k$, respectively, with $a>0$ and spatial momentum $P_k$.
Taking the four traces gives the commutators with $-H,-\mathrm iP_k$
for the Euclidean stress row. Hence $T^{00},T^{0k}$ generate
$+[H,A],+[P_k,A]$ for the stated real-time smears.

For the tests $C,w$ of [Sector (6)](../mass_gap_20261227/gap_sector_dec27.md)
the two divergences are $\partial_\gamma w_\beta$ and
$\partial_\alpha w_\beta-\partial_\beta w_\alpha$.
The minus in the integral cancels the stress integration sign.
The axial contribution and the replacement of $w$ by the step times
the translation vector $a$ leave spatial boundaries. For $R>2\varrho$
these commute since $2R>R+2\varrho$. With $T_{k0}=-T^{0k}$ the
remaining generator is $a^0H-\mathbf a\cdot\mathbf P$.
A stress tensor confined to one factor misses the time dependence
in an independent photon factor. A total stress tensor can pass this
test. The further chiral curl identity matters in the latter case.

I ran 311 exact SymPy 1.14 checks, including both parities, the spin
traces, the two plateaus, trace, cyclic sum and both divergences of
$C$ with arbitrary step function and translation vector. These
algebraic checks do not establish the analytic inputs.

## Simultaneity and threshold

[Sectors, Theorem 3](overlap_schedule_sectors_dec26.md) supplies
common field bounds, charges and translations. For each finite word,
iteration of Operators (5), Cone (28) and $|\mathbf P|\le H$
makes each term bounded after sufficiently many inverse energy
powers on the input. Use a countable total family, all finite field
bases, dense tests on rational boxes and strictly positive rational
margins. Unit-integral time tests use one fixed test plus the dense
zero-integral family. Continuity in these graph estimates and
locality for the spatial plateau extend the identities on one common
full-measure set.

For the sector chiral value $v$, Descent (5) gives $v^2=\xi>0$.
Sectors, Theorem 4(c) interchanges the signs with equal measure.
This gives no count within a sign. [Uniform (6)](overlap_gap_ward_uniform_dec27.md)
uses the unchanged-energy limits before the rescaled limits and gives
$B(E)/E^5\to0$ for the supremum of the compressed derivative tensor
norms over those sectors. Hence the iteration constants precede a
single starting energy $e>0$. The resulting energy $d=e/4$ is common.
Integrating the vacuum projections gives $1_{[0,d]}(H)=\mathsf E$,
the projection onto all invariant vectors. A countable base of
forbidden open sets suffices for the joint spectral inclusion.

Thus for almost every $\delta$ there is a selection with its state
and then a $d>0$ valid for almost every sector of that state.
No coupling-uniform bound or assertion about arbitrary selections
follows. This decision carries no grading or Lean-goal authority.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee or formal verification status.
