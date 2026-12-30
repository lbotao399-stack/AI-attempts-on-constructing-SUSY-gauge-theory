# Topological normalization and the anomaly-puzzle obstruction to an all-order test

Research-only note, pure four-dimensional N=1 SU(2) adjoint overlap. This supplies a matching criterion, not an interacting trace computation or a new claimed lift.

## A. Two independent normalization questions

The already derived physical local identity is q_- O = κ D, where O is the normalized highest-spin curvature square and D is the specified derivative of the supercurrent. Keep the normalization of the conserved charge/current fixed by the physical translation Ward identity. Replacing the composite by O'=Z O leaves the exact descendant direction intact and sends κ to Zκ. For any fixed positive source normalization Z(g) with Z=1+O(g²), the leading one-loop coefficient is unchanged. Z can have ordinary higher powers or a flat dependence exp(-A/g²), A>0. Hence the statement "there is no higher-loop or flat coefficient" is not invariant under unrestricted finite multiplicative source redefinitions. This holds even after the nonperturbative Hilbert space and local action are constructed.

There is a different normalization problem for the anomaly multiplet's scalar chiral field. The physical trace and R-divergence are related to its descendants, and the exact positive reader of np-exact-positive-anomaly-curvature-reader-dec27.md determines the ratio of their strengths. But normalizing the anomaly scalar by its topological descendant does not by itself normalize the spin-(2,0) curvature square. A source matching or a separately proved physical tensor-multiplet identification is still needed.

## B. The existing continuum anomaly-puzzle literature is an instructive constraint

Kazuya Yonekura, [On the Trace Anomaly and the Anomaly Puzzle in N=1 Pure Yang-Mills, arXiv:1202.1514v2](https://arxiv.org/pdf/1202.1514), §§2,4–5, treats the trace via the quantum action principle with an N=4 massive regulator; in Eqs. (34)–(37), a regulator-generated chiral descendant is included in the renormalized W² operator. Eqs. (38)–(40) explain the cancellation of the canonical NSVZ denominator by the differentiated regulator mass contributions. In his scheme the trace coefficient multiplying that carefully normalized operator takes its one-loop form. The particular regulator decoupling assumptions are not an overlap-theory theorem. See also [arXiv:1004.1296v2](https://arxiv.org/pdf/1004.1296) for the supercurrent operator equations and [Shifman–Vainshtein, Nucl. Phys. B277 (1986)](https://inspirehep.net/literature/229240) for the Wilsonian/matrix-element distinction.

An algebraic illustration in the usual coupling conventions: write u_c=1/g_c² and u_h=u_c−C_A log(u_c)/(8π²)+constant. Then du_h/du_c=1−C_A/(8π²u_c). If the old and new couplings parametrize the same regulated action, differentiating the complete action (including the regulator and source renormalizations) along the exact coordinate change gives
\[
B_c=\frac{du_h}{du_c}B_h,\qquad \beta_c\,B_c=\beta_h\,B_h.
\]
Here B is a kinetic-source insertion and beta_u=μ du/dμ. The identity for local profiles also requires the corresponding gradient/contact terms in the local QAP. A denominator in beta_c alone therefore cannot establish a higher coefficient in the physical charge action. Conversely, a one-loop Wilsonian anomaly coefficient does not prove that the particular physical source used in O is topologically/holomorphically normalized.

## C. A concrete additional normalization route in the actual adjoint overlap theory

Use a microscopic angle source θ(x) coupled to a specified local overlap index density, with an explicitly fixed convention for the index. In the SU(2) adjoint representation the Dirac index on a smooth integer-charge gauge field is 4ν. The Majorana chiral Ward identity has the corresponding factor after the one-half Pfaffian convention is accounted for. The local variation includes the current divergence and source transformation contacts. The finite-cutoff identity must be derived from the actual admitted measure/source and not imported from a continuum action.

Constant θ calibrates the integrated topological density only. A local addition of the form P_top→P_top+c ∂·R is invisible to the integrated period on a closed manifold but changes the smeared insertion and its Ward contacts. In particular, on a zero-index global sector the constant-angle derivative vanishes identically and cannot determine c. The quantization of the integrated topological charge cannot eliminate this ambiguity. This is exactly why the topologically normalized continuum operator W² requires a precise local representative.

Proposed actual matching test, in the same physical-volume schedule as the coefficient calculation:

1. Introduce the independent local θ profile before the original lattice integration; derive its exact chiral-change-of-variables identity for all finite source words, with all saturated Pfaffian sectors included. Pin the normalization of the physical R-current by a chosen nonzero charged insertion and its local contact term; the exact global discrete chiral symmetry alone does not give the continuum current normalization.
2. Compute the local source Gram of the θ derivative, the normalized fermion bilinear descendant, and ∂·R, with several profiles and separated spectators, then fix the finite improvement in the same local prescription by requiring the full differentiated Ward identity, including local contact data. A global-index identity or one mixed pairing cannot replace this step.
3. Transfer these exact θ/kinetic source insertions to the existing normalized anomaly multiplet, using the common selected sequence and uniform volume bounds. Only after this can one compare the anomaly scalar normalization with the independently normalized spin-2 curvature source. The available lattice fixed-box trace theorem and the one-hit transport estimates are candidates for this transfer, not its completion.

This route gives an independent all-order test of the same physical coefficient and makes the meaning of "one-loop exact" precise. The local θ-source transport, current contact dictionary, and spin-2 source normalization are presently open; no claim of an absolute value or genuine flat correction follows. The positive norm ratio from the existing exact charge-domain construction remains available without these source identifications.