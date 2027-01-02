# Exact forward-versus-clover difference for the literal doubled gauge lattice

Scope: exact oriented paths and a finite onsite obstruction; actual
stationary linear-arm comparison with one further lattice difference.
This is not a proof of equivariance of the selected external Z or
of a vanishing normalized quantum composite difference. Source
Paper/Target.fieldStrength, Paper/Step01.plaquette and the actual
gauge arm in ACTUAL_GAUGE_LOW_ARM at head
986dd35e0c0c930b90b0cd5886fb066ff7126be0.

## 1. Exact transport and local symmetry

Work on the **gauge** lattice of side 2N; one unit here is half the
fermion site spacing. For a plaquette based at the gauge point x
(in particular x=fineSite of a gluino site) write

    F_ij(x) = (P_ij(x)−P_ij(x)^*)/(2i)

as a traceless Hermitian two-by-two matrix. Its coefficient on
Pauli_a is exactly Paper.fieldStrength, by tr(Pauli_a Pauli_b)=2δ_ab.
For negative orientations use the stored positive link inverse,
including wrap: U_{−i}(x)=U_i(x−e_i)^{-1}. Define F_{si i,sj j}
from the same four oriented links. If y=x−1_{si=−1}e_i−1_{sj=−1}e_j,
let T be the transport from x to y along negative i then negative j
for the indicated steps. Exact multiplication of the four link
products gives

    F_{si i,sj j}(x) = si sj T F_ij(y) T^*.

For one negative sign the loop at y is inverse after the cyclic
basepoint change; for both signs orientation is positive. Either
route to the opposite corner gives the same conjugation of this
field, since their ratio is the same plaquette holonomy and its
own F commutes with it. This is valid on the torus because all
steps and inverses use the actual wrap indices.

The genuine covariant backward transport operator on a
matrix-valued field is

    (L_i F)(x) = U_i(x−e_i)^* F(x−e_i) U_i(x−e_i).

The signed clover at the original x is then exactly

    C_ij=(1/4)(I+L_i+L_j+L_i L_j)F_ij,
    F_ij−C_ij = (1/4)[2(I−L_i)+(I+L_i)(I−L_j)] F_ij.

The operators L_i,L_j do not generally commute on other fields;
their ordered product here is the actual chosen path. The
four-loop average transforms *exactly* as an oriented two-form
under proper signed coordinate permutations: each transformed
term is another of the four based terms and the orientation sign
is the displayed tensor sign. It is also adjoint-covariant under
pointwise gauge rotations at x. Thus C_ij(x)λ(x) realizes the
actual Clifford label representation of
ACTUAL_COMPOSITE_CURRENT_CHANNELS without imposing it on the
original forward F_ij(x)λ(x).

The source observable remains the forward field; substituting C
into it would require comparing the same physical normalized
correlations, not merely the formal covariance of C.

## 2. Exact counterexample to finite onsite closure, even on weak support

At N≥2 (gauge side ≥4), take every raw link identity except the
positive stored link (x−e_i,i), with
U= a I+i b Pauli_0 where a=(m²−1)/(m²+1), b=2m/(m²+1)
and m=10000. The fundamental chord is sqrt(2(1−a))<1/1000.
Every plaquette at x with both directions positive is identity:
the one stored backward link is not used in any of these paths.
But the negative i,negative j plaquette for j≠i contains that
inverse link, so F_{−i,−j}(x)=−b Pauli_0 exactly. For all
plaquettes elsewhere each holonomy is identity, U or U^-1;
by increasing m the whole field belongs to the actual positive
cutoff collar (where c is positive by continuity at 1), with
actual Paper.Regular adjoint band via adjoint_near. The proper
half-turn reversing i and j turns one forward strength into the
nonzero backwards one. The gluino at x has an invertible spin
rotation; thus the same nonzero Grassmann coefficient persists.
No linear action on the finite 24 forward onsite strength
operators can implement this transformation, even on these very
weak fields. This is a pointwise source/operator statement,
not a nonzero Ward expectation.

The exact rational quaternion checker verifies all 48 oriented
path/basepoint identities across seam and bulk sites, and this
strict weak-field counterexample. It uses the Paper fundamental
Pauli convention, not conjugacy classes alone.

In particular the difference F−C is not generally O(tame²) merely
because all plaquette chords are O(tame). A separate one-link
family demonstrates this quantitatively: put the same U at the
opposite lower corner (x−e_i−e_j,i). Again all forward
plaquettes at x are identity. Only the negative i,negative j
based loop in this ij clover contains the link, now with positive
orientation on its third segment; hence C_ij(x)=b Pauli_0/4
exactly. Its norm is linear in b as m→infinity. (The incident
backward-link example above is for the rotation obstruction;
its two opposite contributions to the signed clover cancel.)
Conjugated differences of adjacent plaquettes are genuine new
linear low-derivative channels, not multiplicative curvature
errors. This also prevents deriving the desired normalized
difference from the bare tame supremum alone.

## 3. Actual linear stationary arm and exact extra difference

Differentiate at the flat point in the original physical
stationary direction. F=0 there, so the derivative of each link
transport in L_i multiplying F gives zero. Let τ_i shift
a gauge-grid function backwards by one fine link. The first
variation of the clover difference is exactly

    D_v(F−C)|_0 =
      (1/4)[2(1−τ_i)+(1+τ_i)(1−τ_j)] D_v F|_0.

The actual D_v F|_0 is the discrete curl of the same installed
stationary field A0, with the original normalization of
Paper.fieldStrength (no continuum a^-2 is inserted here).
This expression has one additional fine finite difference.
The actual stationary curvature factorization and Secured/Stock
D^0,D^1,D^2 width bounds in ACTUAL_GAUGE_LOW_ARM give a weighted
fine row cost L^-3 for the differentiated clover difference
instead of L^-2 for the original single strength. No new
stationary optimizer is chosen. Multiplying by the same
actual low fermion row K with Score/Street L^-3/2 bound,
and counting one coarse-addressed parent hit of order L^4
with common polynomial decay order >4, gives a fixed-stage
leading coefficient comparison of L^-1/2 instead of L^1/2,
an extra factor L^-1. The polynomial fermion distance weight
is sufficient; no stronger exponential endpoint decay of
the fermion arm is presumed. Field normalizations and any
physical external Z are retained separately.

Within the actual strict smooth original chart, the true
nonlinear D_v(F−C) differs from this flat derivative by O(delta)
at a fixed stage with localized actual source direction,
by finite product differentiation; no small-global-holonomy
condition is inferred outside that chart. The remaining terms in
the exact differentiated scalar receiver are the actual
(F−C) times the ticket/mark and exterior generator derivatives,
priced as in ACTUAL_FIXED_BRA_MARKED_SD with the original
coefficient sum. Those terms can be O(delta) bare but not
necessarily small after the physical external Z; the leading
linear comparison is only one channel.

There is no exact integration-by-parts replacement as a
derivative of the *same* forward Fλ on the even fermion lattice.
For example in L_i F times λ(x), conjugation moves to the
fermion leg as T^*λ(x)T (in the adjoint representation),
still located at x, not at x−e_i. The latter is an odd fine
site, not a gluino site of this target. A raw fine one-link
translation alone also shifts the doubled links in the Wilson
fermion determinant; only simultaneous translations by even
gauge-grid steps preserve the original gluino sublattice.
Thus replacing this difference by a difference of a physically
smeared fermion-site test without a further true transport
argument is not legitimate. This is the obstruction to using
a standard discrete derivative estimate on the bare
renormalized clover difference.

## 4. Remaining actual normalized equivalence criterion

For the same physical fields and the same selected Z, forward
versus clover equivalence requires the integrated **actual**
marked difference of (F−C)λ with arbitrary admitted other
marks and all original phase, contact and denominator factors.
One sufficient bound is the actual Gall joint numerator price
of ACTUAL_MARKED_RARE multiplied by the full actual coefficient
norm of the normalized difference, including external Z and
any outgoing transfer. On raw fine Lace the bare sup bound
is only O(tame); the explicit counterexample shows no uniform
higher power. The extra L^-1 above is for the all-low
stationary *linear* incoming gauge arm, not the quantum
fluctuation/board/derivative mixing or other incoming masks.
A genuine all-scale result must price these other channels,
and the actual discarded/flagged complement and same
physical renormalized current/contact normalization. Without
it, selecting a Z from the covariant clover algebra in place
of forward marks risks changing the target correlations.

This identifies exactly what is and is not supplied for the
current read in #3083: the algebraic six-channel condition is
constructive and exact, but a physical covariance-based
selection using it must still establish the normalized
forward/clover comparison (or independently demonstrate
the actual projected Z condition without that replacement).
