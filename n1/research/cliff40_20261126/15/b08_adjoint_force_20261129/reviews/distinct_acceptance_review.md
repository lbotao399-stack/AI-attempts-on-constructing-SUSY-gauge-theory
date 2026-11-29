# Distinct nonauthor acceptance review

Reviewer: `/root/adjoint_acceptance`, ChatGPT, GPT-6 Astra Pro. Human operator: Li Botao. The reviewer authored only material in `reviews/`, and did not author the scientific derivations in `haar/` or `estimate/`. This is an internal AI review, not external human refereeing or proof-kernel verification.

**Decision:** accept the exact adjoint Haar reduction and its controlled remote derivative correction within their stated scope. No original B08.3 scored leaf is completed. The reviewed score remains `1011/25 = 40.44`; the target `40.45` has not been reached.

## Input and original criterion

The reviewer independently fetched live PR #226, Issue #149, current-main instructions, the exact input commit and nontruncated tree, and protected parallel-lane metadata. The input is `9125bd8d4251e5a165d96a016ab3781f23ea25cd`, tree `43ec5bd1d679688afd79918d69d7279d198468bb`. The current-main and protected PR #223, #222 and #225 pins are recorded in [the input audit](input_and_acceptance_audit.md). No scientific source was imported from a protected live lane.

All 69 immutable local inputs were independently checked against the input Git blobs. They include the complete 60-file parent packet, the six protected scoring files and three original source/condition references. Source-byte checks are not mathematical check groups. The original negative-sign, positive-sign and regular-tune leaves have weights `1/25`, `1/25` and `2/25`. This review applies their existing criteria and the original alternative small-ratio route; it imposes no extra gap, slope, uniqueness, exact-root or B08.4/B08.5 requirement.

## Mathematical findings

### 1. The actual conditional partition and signed density are retained

The normalized sum over all `2^(4N^4)` fundamental link lifts includes vertex-center signs and flat lifts with their original multiplicities. It is invariant under a change of representative by permutation of the full finite fiber. Its smooth descent and normalized adjoint-Haar disintegration therefore have no omitted section term or multiplicity.

The partition response has the correct negative mean-force sign. The source derivative uses the complete normalized quotient rule, including the partition derivative. The Haar test function is globally defined on the adjoint base; an unaveraged fundamental source is not used directly as such a test function. The original generator parameter is unchanged.

The density derivative is a finite Berezin-polynomial identity. It retains the complete forward/backward Wilson bilinear, temporal seam and four-gluino source, and remains valid at a fermion-kernel stratum. It divides by neither the fixed-field Pfaffian nor the Wilson matrix. Equations (12) and (13) of the Haar note give both differentiated source slots with the original odd-factor ordering. The opposite conditional mean is differentiated even when the opposite bare source has disjoint support.

### 2. The remote correction has a valid original-current-relative bound

The two remaining ordered cross derivatives are remote conditional gauge-force covariances. The coefficient inventory is inherited without changing the source:

\[
16\cdot180\cdot144=414720,\qquad
3\frac{6+4}{2}\,414720=6220800,
\]

\[
6\frac\beta2=3\beta,\qquad
2\cdot3\cdot6220800=37324800.
\]

These counts cover both bond orientations, original spinor readout, both spatial sums and differentiated source placements. The other conjugate Majorana placement has the same bound; its original half-average does not enlarge it. The force character supplies one root face. The inherited replica exchange, both-arc threshold `4(t-6)` and nonexact-component exception consequently apply to the remote covariance. Taking absolute values occurs only after identifying the complete signed correction. Positivity is used for the conditional Wilson law and the explicitly absolute cofactor comparison, never for the physical inserted functional.

Estimate equation (8) is therefore a valid bound at the actual `N^3 Z_N c_2(t)` scale. The original `N^6` source count becomes `N^3/c_2(t)` after the same normalization used by the forest theorem. The fixed-fractional-tilt limit gives

\[
\inf_{0<\gamma<1}\left(4-\frac{16\gamma}{3}\right)=-\frac43.
\]

The cutoff upper limit precedes the tilt infimum; no uniform constant as the tilt tends to one or numerical onset at `N=36` is asserted. The surviving insertion in this correction has Grassmann degree two only after the full integrated density identity has used the four-gluino term. Its complementary Pfaffian has two deleted coordinates; the density itself has not been truncated.

### 3. The complete remaining term is still open

The original path Casimirs and magnetic/full-current completion give exactly

\[
\begin{aligned}
&[\text{complete force/current bracket after conditional replacement}]\\
&=-\frac{15}{2}
 [\text{complete linked-current pairing after the same replacement}]\\
&\quad+[\text{controlled ordered remote derivative correction}].
\end{aligned}
\]

Both thermal arcs, all source orders, both electric-magnetic cross terms and the full density survive this equality. The first signed pairing is not bounded by the estimate for the second term.

The original unreplaced Haar identity has the same `-15/2` coefficient. Subtracting the original and replaced identities therefore controls the difference of linked pairings, with the remote correction included. Substituting one identity into the other cancels this coefficient; it produces no contraction or bound on either complete linked pairing separately.

The second-derivative quotient identity in estimate equation (11) correctly retains the source-derivative covariance, force-derivative covariance, force-square covariance and partition-response product. At source-support links these are same-block contacts; they do not require a disagreement surface spanning the physical cut. A full Laplacian of a conditional mean also has responses outside the bare source support. Estimate equation (12) correctly shows that a further weighted integration by parts returns the actual conditional gauge force, full fermion-density derivative and opposite-source response. It does not annihilate the complete physical term.

The independent two-history numerator and determinant remain on the separate `-5/2` sparse-area comparison, with their restricted-domain Ward mismatch. The one-current estimate cannot substitute for that comparison: its absolute connection rate would give `8-16/3=8/3` after paying two current floors. No sharp retained event is differentiated in the new Haar identities.

## Independent checks

The reviewer read the scientific notes and all verification programs, then independently replayed both author checkers against their exact saved receipts, without repository writes:

| Check source | New exact groups | Scope |
|---|---:|---|
| Haar checker | 3 | Actual normalized partition and lift response; all 16 four-generator Berezin basis insertions and both odd orders; compact integrated Haar identities for both differentiated slots with all contacts. |
| Conditional-response checker | 2 | Direct normalized quotient jets, remote responses and the complete same-block second response. |
| Independently authored reviewer checker | 2 | A distinct four-lift quotient and lift-relabeling calculation; a six-generator density calculation with both source orders and a nonzero contact at a singular density. |
| **Total** | **7** | Finite exact mathematical diagnostics. |

The compact Haar fixture gives exactly

\[
-\frac{43}{560}=\frac{43}{1120}-\frac{129}{1120},
\]

with nonzero partition contact `29/1120` and four-gluino contact `-3/80`. The independent six-generator fixture has zero vacuum and inserted cofactor at its rank-four kernel, but density contact `45`. These finite fixtures test identities and select the contacts that must be retained. They are not Wilson-lattice values, physical asymptotic counterexamples or physical current-relative estimates.

Author replays are not counted a second time as independent new groups. Bookkeeping tests, source hashes and hosted checks are separate. No interacting compact Wilson integral, including `N=36`, was executed in this review. The final JSON review binds the exact scientific notes, checkers, receipts and integrated summary; a changed bound file requires renewed review.

## Original scored-leaf decision

| Original leaf | Decision | Missing actual evidence |
|---|---|---|
| B08.3.3 | Not completed | Strict negative complete physical numerator with the required common-family margins. |
| B08.3.4 | Not completed | Strict positive complete physical numerator at the paired same-family endpoint. |
| B08.3.5 | Not completed | An actual admissible same-mass tune with determinant margin on its relevant possible-zero set, or the original scaled small-ratio criterion. |

A complete alternative B08.3 proof would be accepted under the original rubric. The current packet supplies neither actual numerator signs and determinant margin nor a family with nonzero determinant and `N |P|/|hat delta|` tending to zero. A conditional Haar identity, a controlled remote correction and a finite fixture do not establish such a family. The requested `1/100` increment is not an existing scored leaf, and no subdivision is authorized under the unchanged rubric.

\[
\boxed{40.44+0=40.44,\qquad40.45-40.44=\frac1{100}.}
\]

No scoring file, acceptance clause, assessment, inherited scientific packet or parallel branch is changed by this review.
