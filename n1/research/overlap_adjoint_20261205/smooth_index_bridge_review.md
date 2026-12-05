# Distinct internal AI review of the smooth-family index bridge and source-measure obstruction

Reviewer: GPT-6 Astra Pro, `/root/overlap_verifier`.
Author: GPT-6 Astra Pro, root calculation.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai.
Reviewed proof: `smooth_index_bridge.md`; exact file hash is in
`smooth_index_bridge_review_receipt.json`.

**Decision:** accept the corrected theorem for each fixed smooth continuum
bundle and sufficiently fine even refinement, with the explicitly declared
external index theorem. Accept the existence of an admitted open set with
index of absolute value eight and the resulting finite full-source
absolute-continuity obstruction. No classification of all admitted fields,
numerical refinement threshold, fixed-degree continuum obstruction or
scientific score award is accepted.

This is a distinct internal AI analytic review, not external human
refereeing or formal verification. The reviewer did not author the reviewed
proof. No numerical experiment or Lean build is substituted for its
quantified statement.

## 1. Primary-source theorem and the mass normalization

I independently retrieved and read the published primary source:
Aoki et al., [The index of lattice Dirac operators and K-theory](https://link.springer.com/article/10.1007/s11005-026-02080-w),
Sections 3.1–3.4, especially Definition 3.3, Lemma 3.4 and Theorem 3.8.
Its data permit a nontrivial smooth Hermitian bundle, compatible Clifford
grading and generalized unitary parallel transports. The physical mass
parameter `M>0` is fixed before the sufficiently-small-spacing threshold
is chosen. The theorem identifies the continuum chiral index with minus
one half the eta invariant of its Wilson operator at mass `-M`.

Its forward and backward differences give exactly

\[
aD_{W,a}
=\sum_\mu\left[
1-\frac{T_\mu+T_\mu^{-1}}2
+\gamma_\mu\frac{T_\mu-T_\mu^{-1}}2\right].
\]

Thus the manuscript's operator matching is correct, including the Wilson
parameter and the positive factor `a` multiplying the fixed-mass Hermitian
operator. The constant `a^4` in the source Hilbert norm changes no matrix
adjoints or spectral signs. The source theorem is not applied with an
uncontrolled replacement `M=1/a`.

## 2. Explicit gap on the entire intervening mass interval

The source's triangular-holonomy bound can be applied to each half of an
elementary square with the right-angle corner as its base point; both
edge lengths are `a`. Transporting one base point to the other is unitary,
so the two triangle errors add to at most `2Fa^2`. A fixed larger `F`
serves the fundamental and adjoint parallel transports. Sufficiently fine
refinement also puts each triangle in the source's short-link domain.

The donor estimate then gives `H(1)^2>=1-60Fa^2`. I checked the whole
homotopy estimate rather than only its endpoint indices:

\[
\begin{aligned}
\|H(s)v\|
&\ge\left(\sqrt{1-60Fa^2}-(1-s)\right)\|v\|\\
&\ge(s-60Fa^2)\|v\|
\ge\frac{aM}{2}\|v\|,
\qquad aM\le s\le1.
\end{aligned}
\]

The assumptions `aM<=1` and `120Fa<=M` verify every sign and square-root
domain: `60Fa^2<=aM/2<=1/2`. This is a strictly positive gap at every
fixed admitted refinement. Consequently the trace of the sign matrix is
continuous and integer-valued along the entire interval and is constant.
The bridge from fixed physical mass to the literal donor mass one is
therefore proved at the stated smooth-family scope.

The additional `2Fa^2<=1/960` lies in the strictly positive convolution
weight region from `quantitative_normalization.md`, so the chosen field is
not merely at a support boundary. A flat temporal line with holonomy minus
one preserves all local plaquettes and the continuum Chern character. Its
discrete unitary frame can implement the actual antiperiodic seam; no
extra dynamical field or changed spin structure is introduced.

## 3. Nonzero index without changing the frozen grading convention

For the specified rank-two bundle `L direct-sum L^{-1}`, the complexified
adjoint representation decomposes as `L^2 direct-sum 1 direct-sum L^{-2}`.
The two unit fluxes give `integral c_1(L)^2=2`. Their degree-four Chern
character therefore has integral eight in absolute value. The tangent
torus contributes no positive-degree A-roof term.

I requested a correction to the initial signed value: the existing donor
grading cannot be silently replaced by a different continuum chirality
convention when importing a characteristic-class formula. The corrected
proof asserts **absolute index eight**, leaves the donor grading unchanged,
and uses only the nonzero index in its consequences. This removes the
unnecessary sign identification without weakening those consequences.

Choosing SU(2) frames independently at the finitely many vertices gives
ordinary periodic link variables from the nontrivial continuum bundle.
It does not require a nonexistent smooth global trivialization. The mass
bridge and the external theorem then establish nonzero donor index on
sufficiently fine even lattices. The Wilson gap and positive plaquette
weight persist in an open neighborhood. Index is locally constant there,
so every field in that neighborhood has at least eight physical overlap
zero modes. The neighborhood has positive product Haar measure.

This argument uses a fixed smooth input. It does not establish index in
`4Z` for every field in the regulator's fixed local admissibility domain.
The external theorem's refinement threshold remains existential.

## 4. Full-source failure of vacuum absolute continuity

On the open nonzero-index set, the massless vacuum Pfaffian vanishes
identically. The increasing product of all original Grassmann coordinates
has integral one with the same fixed Berezin orientation, independently
of the quadratic kernel. This insertion is gauge invariant because the
complete finite adjoint gauge matrix has determinant one.

A nonnegative smooth bump in this open set can be averaged over the compact
gauge group. The resulting spectator stays supported in the admitted
nonzero-index set and has strictly positive gauge integral. For that
spectator the top-degree source measure is positive, while the massless
vacuum measure assigns zero weight. Hence the former is not absolutely
continuous with respect to the latter. The conclusion survives division
by the common strictly positive integrated partition function.

The counterexample uses degree `12|Lambda|`. The reviewed manuscript
correctly limits it to the finite full hierarchy and does not present it
as a failure of any fixed-degree local continuum bound. The undivided
source polynomial remains the valid definition, and the positive-mass
Wick/Gram estimate remains valid on its original positive-mass domain.
