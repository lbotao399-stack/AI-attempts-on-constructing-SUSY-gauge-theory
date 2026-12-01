# Same-source OS port for Wilson–Majorana existence

Purpose: specify the analytic target for *our* construction, not rebuild
the November pure-YM corpus. Pure source for quantifier organization:
[November Existence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean).
Original Wilson–Majorana transfer input:
[canonical Fock density and physical transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md).
For the original electric/magnetic source end maps and contacts:
[complete source-plane transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/endpoint/complete_source_plane_transfer_defect.md).

## 1. Target ordered by actual quantifiers

Fix once an original native gauge-invariant lattice source book. Include
gauge curvature polynomials, Wilson–Majorana local composites and
derivatives, stress rows T, supercurrent S and all operator mixings
allowed by the exact symmetries. Preserve parity, coherent reflection,
and the complete contact/source derivatives (not just the open-line
electrical or magnetic column). Each continuum candidate is assigned a
cutoff-dependent linear combination of these native rows. Fix the
renormalization prescriptions, charge conventions and mass/coupling
trajectory before any future volume schedule. In particular the
trajectory must satisfy the original B08 conditions on admissible
regulators; importing a pure Wilson trajectory or choosing a different
m for different source degrees is not a port.

At each fixed prescribed physical period L, first take the UV limit
for a common collection of all source words and reflected joint test
functions. The lattice insertion kernel is the full anti-periodic
Wilson–Majorana vacuum-normalized expectation, equivalently its
physical transfer when a marked operator representation is available.
Use one common normalization matrix and original Ward/contact
prescription on every entry, including mixed supercurrent–stress–
composite–spectator words. Separate two different requirements:

* Separated/glued reflection tests: convergence for histories supported
  in disjoint positive-time slabs (and their opposites), more generally
  a common nuclear test topology of diagonally flat joint tests.
* Charge contacts and distribution extensions: a bound or exact
  identity that controls collisions at the edges of charge slabs.
  A diagonally flat test annihilates local counterterms, so its limit
  alone cannot furnish this second requirement.

Only after these fixed-period tables are constructed, take each
strictly increasing physical-volume sequence L_j and extract a common
subsequence on all source words. A usable analytic hypothesis is
pointwise convergence along the selected subsequence on a countable
dense test family at each word, together with equicontinuity in fixed
distribution seminorms on bounded test supports; this upgrades
diagonal extraction to convergence on the full corresponding test
space. Extend tensor/word test families by linearity only after
checking uniform seminorms. There is no change of source book or
scheme at this stage. Require Euclidean covariance, graded local
symmetry, temperedness/regularity and the reconstruction hypotheses
on this very limiting hierarchy. Pure YM validates the architecture,
not these signed Wilson–Majorana convergence estimates. No mass gap
is part of the existence target.

## 2. Unconditional transfer lemma; conditional limit, no new gap

On a finite AP temporal circle of extent n, fix a reflection at two
transfer cuts separated by half the circle (take even n). For an
ordered one-half history A, including all propagation pieces inside
the half and exact marked coherent source kernels, let X_A denote
its map between the two cuts in the Gauss-invariant Hilbert space.
This includes empty history, for which X_1=T^(n/2). Put every
observable wholly in one half by a fixed guard for its two-layer
marks. Transfer ungraded trace at the AP seam yields
\[
K_n(A,B)=Z_n^{-1}\operatorname{Tr}(X_A^\dagger X_B),
\qquad Z_n=\operatorname{Tr}T^n>0 .
\]
For fermionic histories this reflection means the canonical adjoint,
reversing the marked word and including coherent signs; it is not
complex conjugation of an ordinary function on fields. A scalar
periodic fermion closure would instead insert parity in the trace
and does not imply this positivity. Work separately by parity or
combine both via the orthogonal trace sectors. At finite cutoff use
histories with sufficient transfer padding (or bounded marks) for
Hilbert–Schmidt maps. For genuinely unbounded marks, independent
analytic control of cutoff approximations is required; do not
claim it from trace class of T alone.

For every finite list of such test histories and coefficients c_a,
\[
\sum_{a,b}\bar c_a c_b K_n(A_a,A_b)
= Z_n^{-1}\left\|\sum_a c_aX_{A_a}\right\|_{\mathrm{HS}}^2\ge0.
\]
Hence the entire stress/current/spectator **joint** reflected Gram
is positive, not just each separate diagonal. This uses the
original Gauss-projected positive transfer, no sign restriction on
the fixed-field Pfaffian and no positive gap. An immediate
independent consequence: any matched family of native mixed marks
with finite limiting reflected diagonal norms obeys the full
matrix Cauchy bounds at both limits; for each pair,
\(|K_n(A,B)|^2\le K_n(A,A)K_n(B,B)\). If a cutoff error has
diagonal norm \(o(1)\), its pairing with every uniformly bounded
source history is \(o(1)\), uniformly on finite coefficient sets.
Thus estimates which actually control the squared norm of the
Ward defect in the original reflected vacuum, rather than its
individual fitted entries, suffice for all mixed separated Ward
tests on that core. Bare speed-of-light estimates or a single
fitted mass do not guarantee this norm. At fixed L and after any
common subsequence, entrywise convergence preserves positivity
by the same finite quadratic form; no Markov property or signed
density comparison is needed at the limiting step.

This is a restricted OS-positive algebraic core, not by itself the
full OS reconstruction theorem. In particular it has not provided
collision extensions, continuum spacetime symmetries, time-zero
regularity or the required supercharge conclusion.

## 3. Stress and supercharge: exactly what must be added

**Stress.** Define renormalized translations/rotation stress
insertions on the same common source table. Require the smeared Ward
defect to tend to zero *with* generator variations at spectator
contacts and prove their action equals translation/rotation on
the reconstructed finite-word core. A symmetric conserved tensor
on formally separated kernels alone does not identify the charges.

**Supercurrent.** Renormalize S (and magnetic/electric mixing and
improvements) in the same trajectory. For a cutoff charge flux
around an interior slab, keep its boundary and source contacts.
Require Cauchy convergence on the OS core of the regulated charge
actions and their adjoints, or a direct bounded-sesquilinear-form
construction identified with vectors on that core. The norm lemma
above then disposes of reflection-null equivalences once this
additional check is made: if on the core
\(\langle qF,G\rangle=\langle F,q^\sharp G\rangle\) for all F,G,
then null F gives \(\langle qF,G\rangle=0\) for all G, hence qF is
null. Consequently both operators descend and are closable since
their formal adjoints are densely defined. This is a no-gap
operator-theoretic consequence, not a determination of q. Verify
the supersymmetry anticommutator on one invariant core, including
double-insertion contacts, as the reconstructed translations
(and any admissible central terms in the chosen sector). Weak
single Ward identities or perturbative matching do not imply that
operator identity. Domain extensions and vacuum conditions must be
stated at the level claimed.

**Next auditable acceptance target.** Produce one original
positive-transfer reflected history norm of a stress/current
breaking insertion (with physical normalization and double source
contact retained), and bound it along the *same critical
trajectory* uniformly at fixed physical period. A proof for a
fixed positive cap away from the tuned mass can test conventions
but is not this result. This localizes the missing estimate before
attempting volume extraction or an all-orders matching port.
