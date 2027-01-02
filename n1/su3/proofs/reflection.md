# Reflection with measured paths on the massless family

OpenAI Codex, 2027-01-01. B02, B03, D07.2. Use
[the half-graph method](../../research/overlap_adjoint_20261205/overlap_gram_halves_dec25.md),
[temporal](temporal.md), [the two buffers](halves.md)
and [the joint bound](graph.md). Here is a finite-cutoff
form of the argument. In particular no convergence of any
renormalized current is a hypothesis.

## 1. Domains before any limits

For all the boxes in finite §1 take the time test norm of
temporal §§1–2, with weighted counting one-norm on sampled
time coefficients (include a power of $a$ for each Riemann
sum). An integer shift of the entire test or any fixed
subset of elementary time arguments has norm one on the
decompositions with those arguments, using AP return on
the odd rows. Carry link data, tags, reference origins,
profile centres, subtraction stencils and lifts with each
translated prescription. The norm of a sum of translates
is at most the sum of the absolute weights times the
costs of the translated decompositions. A wrap does not
conjugate a fundamental link. The involution and the
product after centering are temporal §§2–3.

To make this norm available on an enlarged prescription
pull it back by integration over its **joint** draws at
fixed links and expand it in the $32V$ bare slots. At
finite size the sum of the suprema of all resulting
coefficient moduli times $\mu^{-k/2}$ at degree $k$ is
another admissible cost. It is finite even with Borel
multipliers. The columns and projections have bounded
entries, the conditional measures are probabilities,
and all auxiliary source expansions at fixed size have
finite degree and bounded numerical fits. Use this expansion
on the whole product, retaining contacts at intersections.
Thus finite products are continuous for the time coefficient
norm, with the maximum of these costs over the finitely many
translations of the list. At $m=0$ multiply the cost by
$2^{16V}U_\beta/L_{\rm vac}$, where $L_{\rm vac}$ is the
lower bound of mass §1. At $m\ge\mu>0$ the multiplier is
one for $0<\mu\le1$. These costs are prelimit estimates.
For the compact physical tests on their aligned grids use
the much smaller continuation (2) and the profile derivative
norms there. For shifted positive tests the following
estimate applies when their supports and grids obey the
indicated conditions.

Use the side, depth and joint test conventions of
continuation §§1–3. Fix a finite list of gauge singlet
words. At $p=(k+1/2)a_0$ and $p+d/2$ require a physical
interior margin $\delta>0$ on the positive side for every
path, cell with its tree, stencil, bounded coefficient
argument and local profile. For the fixed auxiliary
levels through $s$ use the buffers of halves §1. Reduce
$\delta$ for their fine images using the finite geometric
sum of child radii and the strict buffer inequality there.
Include the moving birth of matching §1, inside the
margin after reducing it once more. The negative half
uses the reflected **actual** prescriptions including
rounded vertices, the upper time corner of each reflected
cell, and its own descending digit directions. Shared
births are taken once within either half. The two halves
have no common such birth.

## 2. A representative with strict support

Let $S=C\gamma_4$, $r$ the signed reflection on the
chosen lift. By temporal §2,
\[
 \overline{D(U^\theta)} S r
   = C D(U^\theta)^*\gamma_4 r=S r D(U),\qquad
 S^T C^{-1}S=-C^{-1}.
\]
Hence the same operation acts on equation and ordinary
rows. It negates the conjugate skew contractions before
reversal, including $FDC^{-1}F^T$, $M$, $N$ of births (1)
and the incident contractions of births (3). For instance
the common birth is transformed by applying $S r$ to
each conjugated column $u_{p,l}$, with its original real
weight. At two widths the factor remains
$a(\min(h,h')-1)/2$.

In the insertions only, truncate the binomial sign of
finite §2 in $1-H^2/49$ after $R=\lfloor\delta/(16a)\rfloor$.
Call the resulting overlap matrix $D_R$. Its range is
$2R+1$, each path has this maximum length, it has the
same reflection identity termwise, and
$\|D_R-D\|\le49q^{R+1}$ for $q=97/98$. Use it also in
the equation self subtraction. Thus products within
opposite halves have separate subtractions exactly.
The other incident and noise contacts already have
disjoint column supports across the cut. Current
subtractions at a single site cannot span both halves
by halves §2.

Replacing this prescription by the original $D$ and
its full joint subtraction, or using the original
separate subtractions, costs at most
\[
                 C_d a^{-b} q^{R+1}                                \tag{1}
\]
in normalized coefficient variation on the tested
graphs and histories. To see this, expand the finite
elementary degree in site rows. Each absolute row sum
and count of indices is polynomial in $1/a$ by births §1,
$32(d/a)^4$ coordinates, $O(1+\log(d/a))$ widths and the
operator norm bound. Every changed term gains the tail,
including a cross self-pair since its truncated value
is zero. Apply hybrid (1) at $l=0$ with the remaining
fixed number of sites. Raw letters add the onsite
pairs and exterior multiplications on the moving output.
The latter have finite row norm and their output-only
skew exponential costs at most $\exp(C V_t)$ by
$\|B_t\|\le1$ and skew normal form. Apply matching §1
at cost $\exp(C' V_t)$. Together with $K_t'$ these
fit in a further fixed power of $1/a$ at fixed $d$.
This proves (1) even in a singular index component.
The action and normalization have remained unchanged.

## 3. Integration of the measured part

Define $J_N$ on a positive word by bringing the measured
odd letters together in field order with the permutation
sign, substituting the means and integrating the measured
factor $\widehat Z E$ of graph (2) against fine product
Haar at **fixed** auxiliary arguments. Keep the factors
$\bar E$ and the current labels. Include the sign converting
left-source coefficients to field order. An odd measured
block gives zero. The output is a finite sum of auxiliary
and current words, possibly with bounded Borel coefficients
depending on the fixed history. Their coefficient bounds
are uniform by the orbit estimate of births §4 on Haar,
connectors §3 and the gauge exponential bound of graph §1.
At finite degree one can extract individual coefficients
by assigning each tested label a fixed positive share of
its radius. In particular the multiplier bounds also
apply when these functions change with $N$.

Here is why the two embeddings allow graph (2) in one
experiment.

* The estimates up to incident (1) are unchanged. All
  counting stretches, endpoint distances and monotonicity
  statements on the measured paths are carried by the
  isometric reflection. A neighborhood of size $O(a^{-1/20})$
  in lattice units cannot reach the other prescription.
  For the root orbit estimate one may add the two half
  sums by the triangle inequality. The one-row estimate
  incident (2) only needs the path from that row.
* The true $M,N$ have zero cross block. On each side
  take the contact table of connectors in its own
  coordinates. The polar of the reflected clover has
  the column signs of the planes by orthogonal equivariance,
  and spatial leaves and their oriented octet normal use
  the same spatial order. Equivalently apply the exact
  change of variables in temporal §2 to each local and
  small gauge mean and estimate its variance on that side.
  This also fixes signs on other normal axes when using
  the transported list of local stencils.
* For the grid $h$ in graph §2, $h\mid L^{N-s}$ eventually
  and $2p/a$ is a multiple of $L^{N-s}$. The vertex grids
  coincide. Complete each partly used lower cell on its
  own side when $ah<\delta/4$. These cells are disjoint
  between halves. In a cell with an extra rounded vertex
  retain the connector from its actual corner. On a grid
  line it is a straight subinterval also for a negative
  time digit. Eliminate the two forests independently
  off these vertices as in graph §3. The remaining grid
  and interval argument there used only actual endpoints.
  Each private nonaxial run stays private and each short
  piece has its own off-grid leaf after the long pieces
  are removed. Project away unobserved grid edges. This
  gives graph (2) on both oriented copies with one Haar
  field and one auxiliary law.

The fundamental product on a path from $x$ to $z$ transforms
as $g_x U g_z^*$, its conjugate by conjugate matrices, and
its octet by $R(g_x),R(g_z)^T$. Independent changes of
the Haar variables at intermediate sites cancel in order.
At shared auxiliary roots use the very same $g_x$ on the
remaining arguments. Thus $J_N$ carries complete singlets
to singlets, allowing open matrix elements with endpoints
contracted in the word. This includes the alternating
tensor on three fundamental legs by $\det g=1$, and both
octet trilinears by trace invariance. A free endpoint
with a single nontrivial irreducible leg integrates to
zero by the Haar projection where that endpoint is
unobserved. At a joint endpoint apply the projection
to the full tensor product. This calculation never
identifies the fundamental and conjugate channels.

In the leading comparison the two measured factors use
disjoint fine Haar links. Reversal of $2j$ odd letters
gives $(-1)^j$, canceled by the $j$ reversed pair signs
of §2. The surviving measured block is even. Its negative
copy therefore gives precisely the conjugate of $J_N$,
with the remaining reversal as in halves §2. This works
for joint bounded coefficients by integrating each side
at fixed remaining data. Composition across the cut of
the residual words is the product by halves (1).

## 4. The estimate

Write $\omega_N$ for the normalized physical reading.
Combining (1), graph (2), matching §3 at $s$ and halves
§3 gives
\[
 \Re\sum_{j,k}\bar c_j c_k\omega_N((\Theta P_j)P_k)
 \ge -C\left(a^{-b}q^{R+1}+y^{-1/100}
      +L^{-(t-1-s)/40}+2^{-(N-t)}e^{C A_t}\right)
                     \left(\sum_j|c_j|\right)^2.                    \tag{2}
\]
Indeed the product term after §3 is the auxiliary Gram
form on the $J_N P_j$ with microscopic current convention.
Move these currents back to $t$ with the stated matching
error. Its variation bound and comparison (5) apply
against the uniformly bounded varying multipliers at
fixed levels. Use halves §3 **on this list** including
the common multiplier in each word. The remaining heat
comparison Gram matrix is positive in either parity.
Opposite parities give zero. The matrices on the left
are Hermitian by temporal §2 and §§1–2 here.

Every error tends to zero first at fixed $d$. For a joint
smooth test use a finite product approximation inside
positive charts, with the Fourier tail of continuation
§3, then let that tail decrease to zero. The same procedure
works for square-summable deterministic lists by the
two counting budgets. On a diagonal impose the finitely
many bounds at each stage as in continuation §3 with
$\delta\ge1/j$ and increasing degree. In particular (2)
is a bound after physical source normalization. For the
measured list by itself the limiting Gram form, whenever
the one-sided means converge, is the rank-one form of
those means including the unit. In the joint list the
remaining Gram matrix can have higher rank.

## 5. An additional fixed-box check

For arbitrary bounded singlet half-polynomials at fixed
even side $n$ one also has a zero-mass weak-coupling
comparison on the entire box. Choose mirrored half trees
and a joining bond as in spatial §3. The pure gauge
probability concentrates on every neighborhood of the
central flat orbits by torons (1)–(5) applied with the
fermion factor one. Indeed away from the central charts
the noncentral contribution is relatively
$O_n(g^2(1+|\log g|))$ and the complement away from
flat fields has exponential cost. In the joined tree
frame each adjoint link is identity on those orbits.
The normalized free AP covariance is finite, and the
undivided Pfaffian coefficients of all site words are
continuous and bounded there and on the whole support.
Their pure-gauge mean absolute deviations from their
central values tend to zero. The empty coefficient
tends to the strictly positive free Pfaffian. Thus
division gives a comparison uniform over all coefficient
functions bounded by one, with their true link dependence
retained on the pure side. The latter form is positive
by spatial §3 and continuity from positive mass at fixed
AP size. For example choose $\beta$ at each $n$ so that
the error for each site monomial is below
$2^{-64 n^4} e^{-4n^2}$. Expanding both halves gives
defect at most $e^{-4n^2}$ on the temporal unit ball
at $\mu=1$. The existence of these thresholds places
no constraint on the running choice in (2).
