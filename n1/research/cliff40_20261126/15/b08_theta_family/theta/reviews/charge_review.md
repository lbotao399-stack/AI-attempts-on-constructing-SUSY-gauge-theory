# Separate analytic review of the complete integer-angle extension

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/theta_response`.  
Author reviewed: `/root/theta_lattice`. Input branch head:
`441e3e58991506885146b25f1708432528c0c093`.

**Decision: accept the stated finite-lattice construction and its
qualified classical matching.** This defines an explicit theta family
of the original Wilson measure. It does not prove its interacting
continuum universality, locality on rough fields, an anomaly relation
for the physical adjoint Wilson operator, or a new original B08 gate.

Reviewed proof: [`integer_theta_extension.md`](../integer_theta_extension.md),
SHA256 `d5388e93a18d8e1332f7d6728238b0ed0ed6c170ca68638077bc847d0898b4de`.
This is a distinct internal AI analytic review, not external human
review or formal verification. I authored the companion full-source
angle-domain theorem. Before review the agents discussed the physical
parity phase and the distinction between probe and physical fermions.
I requested the explicit nested-refinement qualification in the imported
classical theorem; the reviewed text contains it. I did not author the
sixteen-probe charge rule or its analytic proof.

## 1. The finite charge is defined on the original entire link space

Each diagnostic kernel is a full `8N^4`-row Hermitian fundamental Wilson
matrix at its fixed negative mass parameter one. The physical matrix
continues to have all `12N^4` adjoint Majorana rows and is not replaced
by a probe. For invertible Hermitian kernels the spectral sign has
eigenvalues plus and minus one; even dimension makes half its trace
integer and gives the stated `4N^4` bound. The singular case is given
an explicit value rather than removed from the measure.

The exact free-kernel square was checked algebraically: writing
`1-cos p` for each direction, expansion cancels the diagonal squares
and leaves `1+2 sum_(mu<nu)(1-cos p_mu)(1-cos p_nu)`. It is at least
one at every real momentum, including all boundary-shifted grids.
Thus each analytic determinant is nontrivial. The proof of its Haar-null
zero set is valid: points can be partitioned according to a least
nonzero derivative, placing each part in a regular hypersurface of a
lower derivative; a countable atlas then suffices. No physical kernel
stratum is discarded by this argument.

The middle-interval selection among the sixteen diagnostics is integer,
bounded, permutation invariant, odd under simultaneous negation, and
equal to the common value when all entries agree. These are exactly the
properties needed later. On the open set where all kernels are invertible,
each index is locally constant, so the selected charge is measurable and
locally constant as claimed. Its assigned value on a null interface does
not alter the ordinary integrals, and the proof explicitly does not infer
that its distributional derivative vanishes there.

## 2. Gauge, center and parity are checked for the full matrices

Ordinary gauge transformations conjugate each complete fundamental
kernel by a unitary site matrix. The flat center argument is also sound:
a closed link-sign assignment on the periodic lattice is a vertex sign
assignment times its four cycle signs. The former conjugates a probe;
the latter permutes all sixteen probe boundary choices. Permutation
invariance of the charge rule therefore preserves the original flat
center symmetry even on rough links. This does not provide the separate
extension to a nontrivial external center two-form background.

Spatial inversion acts on each quasiperiodically extended probe with
the same boundary signs, so it conjugates the Wilson matrix and
anticommutes with chirality. Each diagnostic changes sign, including
the singular prescription; the selected charge is odd. The physical
Majorana lift must instead include `i gamma_0`, since

\[
 (i\gamma_0)^TC(i\gamma_0)=C,
 \qquad\det(i\gamma_0)=1.
\]

The complete site permutation has even dimension twelve at each site.
The resulting congruence preserves the oriented Pfaffian at all masses
and through physical zero modes. The transformed-source identity keeps
every original row and its order. The vacuum cosine representation
follows, while general source coefficients need not be even.

## 3. The complete source and its finite Fourier identity

The selected integer lies between `-4N^4` and `4N^4`. Decomposing the
full original integral by its measurable charge level sets proves the
finite Fourier sum and its exact fieldwise `2 pi` periodicity. Every
source coefficient is a complete finite Pfaffian minor, so boundedness
of the charge and compactness of the gauge space give joint parameter
holomorphy before normalization. The original theta-zero functional is
recovered exactly. All higher charge insertions are derivatives of that
same integral. These facts require neither positive sector weights nor
division by a physical background Pfaffian.

The proof correctly leaves the vacuum denominator and its possible
nonzero-angle zeros explicit. Products of separately integrated source
amplitudes do not become single-history integrals under this decomposition.

## 4. Classical matching and the continuous-charge obstruction

I independently opened the full primary text of
[Adams, hep-lat/0009026v2](https://arxiv.org/html/hep-lat/0009026v2),
including equations (2), (14)–(18), and its refinement assumptions.
At parameter one his integer equals the continuum charge for sufficiently
fine transcripts of each fixed smooth connection along the admitted
refinement family. His anti-Hermitian gamma convention converts to the
present convention by multiplication by `i`, preserving the four-gamma
chirality product. Flat central changes of bundle transition functions
leave the local curvature and its topological integral unchanged.
Applying the theorem to all sixteen choices and taking the minimum of
their finitely many thresholds proves the claimed classical matching.
The reviewed statement now explicitly retains the nested-refinement
assumption, including the project's three-to-one sequence.

I also checked the spectral-sign convention against
[Neuberger, hep-lat/9707022v3](https://arxiv.org/pdf/hep-lat/9707022),
equations (8)–(9). It is historical motivation for the probes and does
not change the physical fermions.

Connectedness of the full compact link space proves that a globally
continuous integer function on it is constant. Hence a nontrivial
continuous clover expression cannot have an integer value everywhere.
The explicit two-to-the-fourth-power clover example is a separate finite
calculation: I checked its four oriented leaf convention and the factor
`-1/4` after the full epsilon contraction. Its numerical-free rational
evaluation and complete fixture replay belong to the separately reviewed
program, which I did not rerun in this analytic review. That finite
example is not used to prove the integer construction or the analytic
response domain.

## 5. Scope that remains open

The sixteen-probe selection is additional rough-link regulator data.
The proof does not establish additivity or locality of that selection
on the entire interacting ensemble. Classical agreement does not prove
the desired nonperturbative continuum theta theory. The complete Wilson
axial-breaking insertion cannot be replaced by the index of a separate
probe, and a locally constant phase still has a sector-interface
contribution to gauge integration by parts.

All four repository source blobs were independently fetched at the
declared input commit and compared with the local registry. The snapshot
records the proof, source and primary-reference pins. Acceptance here
is confined to the exact finite construction, symmetry, source and
classical statements above. No physical mass gap, original determinant
anchor, actual tuned mass, or 40.35 score is supplied.
