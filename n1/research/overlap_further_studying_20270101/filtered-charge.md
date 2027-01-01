# Physical charge filtration and a bounded first cancellation

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the selected four-AP limits
of [Common domain](common-domain.md). We verify the physical
hypotheses for the finite pair cancellation of
[First §2](../overlap_adjoint_20261205/reduced_differential_20261228/First.md)
and the scale separation of [Charge scales §§2–3](charge-scales.md).
The operator to which they apply has now been constructed by
the original current measurements. A first cancellation removes
free pairs. Later cancellations require information on the
actual remaining differential, even within each grade.

## 1. Four characters on the same limits

Write $\rho X_\pm=\pm i X_\pm$ and let $\rho$ fix curvature.
This is the order-four action, with $c_{\rm ph}$ denoting its
exponent modulo four. We give the application of
[Equivariance §§1–4](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md)
on the corrected history. The statements needed are that
the action exists on all field cuts, commutes with the
proper signed permutations, and leaves the joint expectations
invariant, including the completed products. It suffices
to use this **discrete** symmetry. Continuous fermion
number need not be a symmetry.

Use ordered centered fermion insertions. On the occupied
space the phase implementing this count is
$i^{\mathcal N_{\rm occ}-\operatorname{rank}P_+}$.
Creation has phase $i$ and removal $-i$ even when an open
argument has both spin components. Thus $X_+,X_-^\dagger$
have phase $i$, and $X_-,X_+^\dagger$ phase $-i$. The
excess of the occupied ket is a multiple of four on the
admissible trivial-background links by
[Center index](../overlap_adjoint_20261205/nonabelian_center_index.md).
The four spin changes preserve this result by continuous
scalar twists of the shifts. No inverse overlap matrix is
used. Paired extra zero modes affect the saturation
condition, but leave this congruence unchanged.
For the arrays the relevant point is stronger than
invariance of the evaluated vacuum. In the undivided
exterior coefficients of [Rectangular determinant
(6)–(7)](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md) an
open creation stays a creation and an open removal stays
a removal. Each contraction deletes opposite types. The
graph rotations of [Occupied rotations §§3–4](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md)
are number preserving. The same is true of returning to
centered order with the actual anticommutation contacts,
since they pair adjoint types. A change of occupied excess
between admissible backgrounds has trivial phase. These
are identities of exterior coefficients, so they hold at
singular compression. The steps of [Physical step §2](physical-step.md)
change the gauge weights, instructions and restrictions
on these coefficients by neutral factors. On a true
support the occupied coefficients use the retained
admissible comparison. A zero contribution on a deleted
or disallowed input has no phase requirement. None of
the corrected guard or alignment terms introduces a
new fermion mark. Thus the polarized single-step return
and the connected join preserve the product character.
This reasoning uses the creation and removal count, not
the chirality of a transported argument by itself.

For the reading on a single slot the projected polynomial
of degree $d$ evaluated on the slot chirality has the same
leading part as its unprojected test of that chirality.
Every nonconstant momentum coefficient of the projection
lowers polynomial degree. Thus the span through $d$ is
the full chiral polynomial test space by downward elimination,
although the isolated degree-$d$ reading can have admixtures
of the other chirality. Apply this on all slots with
fixed curvature data and profile derivative. The complete
zero-reading space below a cut is invariant, and on it
the top reading transforms by the naive character. Both
statements hold also for the lower list obtained by removing
only the top constant-profile reading. The physical spin
projection has precisely this zero-momentum block by
[Spin history](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md)
and Physical step §6.

The compact lifting at fixed degree and spinor count
preserves the character: $P$ gives $(-1)^{d+n_-}$ for
total derivative order $d$ and $n_-$ negative spinors,
and $w=2n_F+3k/2+d$ fixes $d$ modulo two at spinor
count $k$. The charge is $k-2n_-$. In the return of a
column, the projector onto the already lifted lower
weights along the lower zero-reading space therefore
commutes with $\rho$. Apply the top reading only after
that projection has been subtracted. Its invertible
top matrix and the remaining solved lower coordinates
are equivariant. This proves the assertion through
every fixed weight of the ordered system, including
the chain-rule extension to profile derivatives.
It also proves equivariance of the projection used on
each nonlinear contact sublist in Fixed period §3.
The recursion there now gives total character on
every subset by induction. An emitted number has
trivial character, including the scalar correction
obtained by averaging the logarithm over translations.

Consequently a nontrivial total character gives zero
on the selected completed products. The separated
kernel is invariant, since all exterior tests can
also be transformed. The two currents have the stated
charges $-1,+1$ and the shell maps carry those same
charges. The tensor $\Theta$ of
[Local rotations §2](local-rotations.md) is neutral:
both the mixed bracket insertion and the two improvements
are neutral. Thus $\rho$ commutes with all local
$\Sigma_A$ and their integrated action. The field
reflection is antilinear and exchanges the two
chiralities, so it commutes with the discrete action.

## 2. Controlling the charge change without a chiral window ansatz

Consider the coordinates $I_j$ of Thin frame §5,
before the spin average of Local rotations (9).
Put $\lambda_j=1+\log\log x_j$,
$\varepsilon_j=\exp(-\lambda_j^4)$.
On a fixed free cut write $\rho_0$ for its natural
character action. We have
\[
                 I_j^{-1}\rho I_j=\rho_0+O(\varepsilon_j) .          \tag{1}
\]
This bound is useful when the auxiliary Wick stencils in
the comparison window are on projected spin arguments.

First $R_j=I_j^{-1}\rho I_j$ is filtered and on each
weight quotient acts exactly as $\rho_0$. Indeed on
weight $w$ the character is $i^{-2w} P$:
$2(d+n_-)-2w=k-2n_-$ modulo four. This also holds
with profile derivatives when $d$ includes their order.
The quotient statement follows on the full list and
descends through the separated equations, since the
order-four action is filtered and $I_j$ respects $P$.
An order-four matrix with prescribed diagonal blocks
can still have large lower entries.

Take a fixed positive-side profile in scaled units
on each of the finitely many field components, so
the free reflected Gram matrix $G_0$ is positive
definite. For existence one can use a common small
bump near a positive-time point. For the point itself,
the reflected norm of a sum of Wick jets is a sum of
integrals of squared multiparticle amplitudes with a
positive heat factor. Different particle counts are
orthogonal. For a fixed count use the tensor product
of the one-letter tests in Physical brackets §3.
Independent positive energies separate all jet orders.
Projecting onto the graded symmetric tensor and invariant
colors leaves a nondegenerate pairing on that subspace.
The unit gives its own positive direction. Continuity
off the reflection plane gives the assertion with one
common sufficiently small bump. Use this **same** bump
on the entire cut so that a field matrix also acts on
the tested vectors.

In the scaled physical measurements
$G_j=G_0+O(\varepsilon_j)$ by [Thin frame (2)](thin-frame.md).
We have $R_j^*G_jR_j=G_j$ by §1 and
$\rho_0^*G_0\rho_0=G_0$. In particular $R_j$ is bounded
and so is its inverse. Take a fixed $G_0$-orthonormal
basis adapted to the filtration. The matrix
$U_j=\rho_0^{-1}R_j$ is triangular with identity on
the successive quotients. It satisfies
$U_j^*U_j=1+O(\varepsilon_j)$.
Hence $U_j^*-U_j^{-1}=O(\varepsilon_j)$, and one
strict triangle of this equation gives every off-diagonal
entry of $U_j$ at that order. This proves (1).

Average simultaneously on the product group of Spin(4)
and the four characters as in Local rotations (9).
Since the two representations on each side commute,
the resulting correction tends to one and its inverse
is bounded by two eventually on each fixed cut.
It respects inclusions, the unit and the filtration.
Denote the corrected map by $K_j$. We do not assert
the estimate (1) for the whole spin correction. The
unit can also be factored out, since $q$ kills it.
For centered fields use this quotient and then the
unique centered representatives.

## 3. Finite cuts with compatible inverses

Use the reflected convention of First §1, naming the
spin groups and the signs of character accordingly.
Let $q$ be the left component lowering $n$ by $1/2$
and $c_{\rm ph}$ by one. All constants below are per
finite cut. Use units $a_0=1$, $M=a_j^{-1}$, and write
\[
       d_j=u_j M^{-1/2} K_j^{-1}q K_j,\qquad |u_j|=1 .              \tag{2}
\]
Choose $u_j$ to remove the phase of the corresponding
current in Physical brackets (4). Keep its fixed nonzero
limiting magnitude in $d_0$, the free charge. Then
$d_j\to d_0$ by that equation. We have $d_j^2=0$
exactly and both preserve $\beta=w+n$ as a filtration,
including on all smaller bounds.

On the space of physical fields with any fixed basis
adapted to weight write $\mathcal D_M$ diagonal with
entries $M^{4-w}$. The actual maps satisfy
\[
          K_j=\mathcal D_M A_j,\qquad
                \|A_j\|+\|A_j^{-1}\|\le C_\epsilon M^\epsilon        \tag{3}
\]
for every $\epsilon>0$. Here is a direct quotient check.
On the full list both bounds of Local flux (6) hold
with arbitrarily small positive slack. Indeed the finitely
many strict weight drops cost subpowers, the diagonal
errors have subpower product by the increasing ratios,
and the inverse bound in Fixed period §2 is for every
positive slack. The window change and its inverse cost
$P_j^C=M^{o(1)}$. Passing a forward vector through the
fixed quotient can add a component only at the same
or a lower weight. Hence after multiplication by
$M^{w-4}$ on each output row the bound holds. Conversely
choose fixed filtered representatives on the physical
side. Applying the inverse to a representative through
weight $w$ costs at most $C_\epsilon M^{w-4+\epsilon}$.
The resulting vector on the full free list can be
projected onto the homogeneous sections along the
transformed physical kernel at bounded cost by
Thin frame §5. The finite spin and character corrections
are bounded in both directions. This proves the inverse
bound column by column, and the unit uses exactly
$M^4$. We may use bases adapted to the compact
symmetries by taking invariant complements at each
successive physical weight.
On a fixed $\beta$ bound use the supplied representatives
of [Ring (9)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md)
for $H(d_0)$. These are the invariant jets of the odd
$c$ with no constant letter and the even $b$. Write
$\mathcal A$ for their span on this cut. No perturbative
correction is used in this step. Take free splittings
\[
                   Y\oplus d_0Y\oplus\mathcal A
\]
homogeneous in $\beta$, left weight, character and
opposite spin, choosing them independently on each
grade. Send $d_0y$ to $d_jy$ and keep the other two
summands. The resulting matrix $F_j$ is filtration
preserving with respect to $\beta$ and tends to one.
It preserves left weight, character and opposite spin.
Its inverse has norm at most two eventually. Define
$h_j$ to send $d_j y$ to $y$ and vanish on $Y$ and
$\mathcal A$, and write $\pi_j$ for projection to
$\mathcal A$ along the changed pair space. Set
\[
   P_j'=1-d_jh_j-h_jd_j,\qquad i_j=P_j'|_{\mathcal A},\qquad
                             T_j=\pi_j d_j i_j .
\]
Here $h_j^2=0$, $h_jd_jh_j=h_j$, and $d_j^2=0$.
Consequently $P_j'$ is an idempotent commuting with
$d_j$, annihilating the pair space and inducing the
identity modulo it. Thus
\[
      i_j\pi_j=P_j',\quad \pi_j i_j=1,\quad
      d_j i_j=i_jT_j,\quad \pi_j d_j=T_j\pi_j,\quad T_j^2=0 .        \tag{4}
\]
All norms are bounded independently of large $j$.
The operators agree with the same choices at every
smaller bound by triangularity. One can choose
nondecreasing thresholds on an exhaustion by finite
cuts. This makes no assertion about the operator norm
on an unbounded cut at a fixed $j$.

For the surviving free representatives use
\[
  N=\sum_{c_A}|A|+\sum_{b_A}(|A|+2),\qquad
  2n=N-r,\qquad c_{\rm ph}=-r\bmod 4,\qquad
  w=N+r/2,\qquad \beta=3N/2,
\]
where $r$ counts odd letters. For an entry of $T_j$
we have $N'-r'=N-r-1$, $r'\equiv r+1\bmod4$,
and $N'\le N$. Hence precisely the allowed positions
obey
\[
                 (N',r')=(N-4s,r+1-4s),\qquad s\ge0.                \tag{5}
\]
The unit cannot be a boundary. In fact on
the full physical space the mean of every $qV$ is
zero by Plane tests (5), and the mean of the unit
is nonzero. Moreover on (5) an apparent incoming
entry at $(0,0)$ would start at $(4s,4s-1)$.
One can avoid all such coordinate components by working
on the quotient by constants, taking its unique centered
representatives and adding the unit as a separate summand
of the charge complex. This does not require that the
chosen centered splitting intertwine local rotations.

## 4. Reading an actual lowering rank

There is a way to count the positive drops without
identifying the remaining grade-zero operator. For one
component of the physical charge, fix a bound on $\beta$.
Use any fixed invariant basis adapted to the successive
weights. In every block of left weight, opposite spin
and character choose the source and image flags of
[Lift ranks §3](lift-ranks.md) for this linear map.
If a pair starts at $v$ and ends at $w$ put
$\Delta=v+1/2-w$. The multiset of these numbers, including
multiplicity, is invariant under changes of filtered
bases. This follows also by taking the two successive
differences of the dimensions of image intersections
with the target flag. Listing the positive singular values in decreasing
order and the drops in increasing order gives
\[
             \sigma_k(d_j)=M^{-\Delta_k+o(1)},\qquad
             \Delta_k\in\{0,6,12,18,\ldots\}.                      \tag{6}
\]
Indeed the pair decomposition puts the middle factor
$M^{-1/2}\mathcal D_M^{-1}q\mathcal D_M$ in partial
permutation form with these powers by using fixed adapted
bases separately on source and target. The fixed changes,
even if they mix in lower weights, still satisfy (3)
by the same triangular estimate. Sandwich by the two
remaining changes and apply the min-max principle in
both directions. The free pairs removed by (4) have zero
drop. All positive drops in a filtered pair basis of
$T_j$ are differences of allowed endpoint grades:
$w'=w+1/2-6s$ by (5). Thus (6) applies to the actual
physical matrices of the selected state.

For clarity, (6) has the following version directly on
nested Schwinger readings. Select finite separated output
tests at the free target cut giving a left inverse. Denote
their ordinary matrix on $K_j$ columns by $G_j'$ and
their matrix on the charge shells around $K_j$ inputs
by $F_j'$, multiplying the latter by $u_j M^{-1/2}$.
Use fixed scaled supports and include the mean row if
working with the unit. The ordinary matrix tends to the
free detecting matrix, with bounded inverse on its image.
On a centered quotient take the ordinary rows centered
against their spectators. In either convention
\[
                         F_j'=G_j'd_j
\]
by Local flux (2). The degrees in (6) are therefore
also the singular exponents of this rectangular shell
matrix. At entry accuracy $o(M^{-6s-\delta})$ on a
fixed-size matrix, $0<\delta<3$, count singular values
between $M^{-6s-\delta}$ and $M^{-6s+\delta}$ to obtain
the eventual multiplicity of drop $6s$. This uses
the Lipschitz bound for singular values and separates
neighboring windows. All signs and the total normalization
are fixed by the same four currents of Common domain.
It is a test on the exact limit measurements. The much
larger error in a leading free comparison cannot substitute
for this accuracy.

The conclusion determines which scales must be present
**if** a physical pair exists. It does not establish the
positivity of their multiplicities. Nor does cancellation
of the free pairs identify the diagonal $s=0$ of $T_j$
with the full supplied perturbative differential.
