# Exact physical marked quotient at the new smooth finest source

This closes the finite marked-normalization identification **conditional on installation of the actual smooth Bon/GramM source**, not the all-history estimate. It uses the literal smooth target, not the hard approximation or its face telescoping. No mass-gap assumption, inverse of overlap, equal occupied rank, or auxiliary heat pressure is used.

## Native donor and scope
At PR #3125 commit a28f627c485af51c3b42fdce1bd37ce26f5ed5a2:
* Cutoff/Ordered.lean (0f8bee86f8840c61dc62c49568efdd84c14fa866), ordered_flow, applies to every Grassmann polynomial, every regular fermionLinks U, and Male.val=1; no hard indicator in this theorem.
* Cutoff/Native.lean, mark_read, is the equality of the two **beam readings** for arbitrary ket v. It is not an identity of two ket actions.
* Cutoff/Integral.lean (47f93d189d77106f421b67b1d66c3305a0eb9f64), city_integral, removes independent physical labels with exact normalized product Haar. Its hard_integrable/masked_integral are not necessary here.
* Cutoff/Sources.lean (134cedc497196b8e176fcb31e6b7b6a99e0cab64), read_finite and smeared_eval, applies to the actual smooth IsCutoff law, not just a hard subevent.
* Cutoff/Region.lean (4057dcf22ed1b47d4a90587b4e274f4be97b7234), rootEvaluation, root_conditions. The latter proves full local support, measurable bounded envelope and native parity on the actual time-ordered mixture. Its marked_correlation theorem specifically assumes hard denZ and a cutoff plateau, so **do not** apply it to the explicit trace bump.

## Exact identity and orientation
Set N=mid m B, raw side=2N and P,M as in ordered_flow, M=babyM. Let V=configuration U and
w(U)=wilsonWeight β c(U). Put C_N=exp(β×6(2N)^4)>0. For each positive face p, price=(2−Re tr U_p)/2. The target product of exponentials equals C_N exp(−β energy(V)); all cutoff face factors are exactly once. The other orientations in the target product contribute 1. Thus ρ(V)=exp(−β energy(V))∏_p c(U_p)=w(U)/C_N.

The smooth-source candidate c4e43052840d3603931385b8dea6a301b0b51923 supplies the **same** density vector
denZ R P A W = ρ(W.1) • changeM P W.1 babyM
city-almost everywhere. This identity remains a required actual conclusion of the native smooth source construction; do not assume it for the previous hard Bon record. The factorization in f0654aa6c066dd14ea6f3fe3da5232615307cc71 uses fixed c, β=b−κ and each original forced cutoff factor; no new scalar is inserted here.

Write M_N=massIntegral N, k=opposite N, q_O(V)=contactMark k(O(configuration.symm V)). For each U with w(U)≠0, (wilsonFamily N β h).regular U gives Regular (fermionLinks U) on the literal centered sign convention. From ordered_flow and mark_read,
w(U) reading(O,U)=C_N M_N beamZ(acts(q_O(V))(ρ(V) • changeM P V babyM)).
The scalar actions are linear and commute with the beam. At w(U)=0 **both sides vanish**, including at nonregular U; no division or continuity of overlap there.

The normalized Haar identity city_integral and multiplication by constants give
latticeIntegral β c O = C_N M_N I_O,
I_O= ∫ beamZ(acts(q_O(W.1))(denZ R P A W)) d city.
For O=1, use orderedAction(1)=1, act identity and mark_read (or contactMark(1)=1), yielding
I_1=partitionZ R P A.
The raw orientation factor M_N is common to all O and nonzero by Paper.mass_ne. The scalar C_N is real positive. Paper.partition_function and finite_functional give latticeIntegral β c 1/M_N>0, hence I_1>0. This is strict positivity of the actual smooth finite partition, without assuming a pointwise nonzero massless Pfaffian.

Integrability: actual Cutoff.Sources.read_finite applies to Tame O and smooth h, including coincident/repeated generators. Via the exact pointwise identity, divide by the nonzero constant C_N M_N only, transport integrability by product_haar and then comp_fst under city, and transfer a.e. to actual denZ. No bound on a sample-wise normalized insertion is needed. For any finite renormalization matrix Z, ordered labels l, real lattice spacing d and test f, let O=smeared Z l d f. smeared_smooth.tame and smeared_eval give directly
latticeCorrelation d β c Z l f = I_O / partitionZ R P A.
This exact equality of quotients has **no centered-face loss sum**. Time ordering and parity-preserving Z are necessary for the *additional* native markRegion/Fine statements in root_conditions, not for the raw all-source quotient.

## Actual marked transport is the remaining gate
The source q_O is the reference-bra contact marking. Native.mark_read only computes its beam contraction and allows the fixed reference +C convention; the native -6 subtraction exactly cancels each reference pair's +6. At distinct time sites the actual separated_marks theorem eliminates cross-reference contractions. Nothing here authorizes replacing that source by a pure creation polynomial on the variable occupied sea. Such a ket normal-ordering has its own P-dependent contractions; the full scalar and contact terms must then be carried. Similarly the original Pyx Oracle pull maps a coarse observable to a fine reader; it is not automatically a procedure that transfers an arbitrary finest mark towards a coarser ket without proving the marked-source recurrence.

Thus the exact finite physical quotient on the fresh smooth preparation removes the old hard-vs-smooth source mismatch and both finite telescopes. It does not construct the Bon source in native Lean, solve the common branch, bound the normalized local marked continuation along unbounded depth, prove the final Ward identities, or by itself close T05, T17 or T18. The current typed adapter is a source candidate, not an elaboration receipt.
