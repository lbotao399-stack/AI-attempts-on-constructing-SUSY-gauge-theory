# Distinct nonauthor acceptance review

29 November 2026, UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/joint_density_acceptance`.

**Decision:** accept the exact Ward and coefficient-transport results at their stated scope. The requested signed comparison of the surviving whole linked mark after physical gauge integration is **not proved**. No original scored leaf is completed:

\[
\boxed{\frac{1011}{25}+0=40.44},
\qquad
40.45-40.44=\frac1{100}.
\]

This is a separately tasked NONAUTHOR internal AI review. It is not external human refereeing or formal proof certification. The reviewer wrote only this packet's `reviews/` files.

## 1. Independently checked input and unchanged acceptance

The reviewer independently retrieved live PR #217, protected PR #218, live Issue 149, the complete immutable input tree, current-main instructions and the input route instructions. PR #217 remains at `0526b68bcbda5f14e04fa2bf17830ec7f1f7c818`, tree `719fcfb630dc29118ee95f2e5df4770c7e7a2876`. The nontruncated tree contains 4222 entries, including 3657 non-tree entries.

The protected mass lane is PR #218 at `c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`, branch `work/149-joint-response-20261129`. Its metadata was rechecked independently; no source from that lane was imported and no remote action was taken by this reviewer.

The [input receipt](input_acceptance_receipt.json) records 31 dependency blobs, including the six protected acceptance/assessment files. Each local Git blob hash and byte count was independently compared with the complete remote input tree; SHA256 was recorded locally. All 31 local byte strings were rechecked unchanged at final review. This does not claim a fresh independent content download of every inherited blob.

The [scope review](original_acceptance_scope.md) preserves the unchanged original B08.3 requirements. Actual admissible tuning **or** sufficiently controlled regular residuals remain allowed. No exact-root, uniqueness, nonzero-slope, physical-gap, bounded-mixing or stronger-rate condition has been added. B08.4 and B08.5 obligations have not been imported into this task.

## 2. Accepted mathematical scope

### Complete density contacts and exact recombination

The two Gaussian source equations in [Ward equations (3)–(4)](../ward/joint_density_contact_ward.md) follow by eliminating the inverse spatial matrix between the two rows of the full Gaussian conjugation. The reviewer independently checked both ordinary commutator signs and the complete source order. The original temporal-diagonal coherent Clifford frame gives

\[
\begin{pmatrix}
\epsilon[vF_m^{\mathrm{can}},(c^\dagger)^T]\\
[c,vF_m^{\mathrm{can}}]
\end{pmatrix}_{\!a}
=
-vF_m^{\mathrm{can}}\!\left[
\left(\left[B_m-I+\frac12\sum_i\gamma_i(T_i-T_i^\dagger)\right]\lambda\right)_a
\right].
\]

The original opposite current has no gluino at the marked slice. The complete linked coefficient is bosonic. The full Berezin equation therefore has zero fermionic support contact there; it neither divides by a background Pfaffian nor assumes that the signed functional is positive.

The revised proof gives the outer spatial links their explicit common temporal frame, retains temporal holonomy, and inserts the neighboring gluinos at their actual boundary slices. It does not replace those boundary fields by a middle-slice density source. Both original conjugate placements retain their one-half average.

The complementary boundary rows in Ward equation (11a) give the spatial stencil with \(B_m\) in place of \(B_m-I\). Thus the boundary and contact sources recombine exactly to the original \(\lambda\). This proves that the temporal Ward replacement by itself supplies **no whole-mark cancellation**.

### Actual transported coefficient and complete source errors

The spatial transpose in [comparison equation (3)](../comparison/transported_linked_coefficient.md) is valid for the complete original coefficient. It is bilinear, with no complex conjugation of the Clifford order. Moving the covariant derivative gives the minus divergence and plus curl displayed there. The curl retains its additional \(\gamma_0\); no scalar Clifford trace or electric/magnetic orthogonality is inferred.

The comparison retains all four original clover leaves, their inverse paths and both neighboring slabs. The exact constant-link calculation gives

\[
U=W=V,
\qquad
F_{12}(W)=-\frac{288i}{625}\sigma_3
=\frac{576}{625}T_3,
\qquad
F_{13}(W)=F_{23}(W)=0,
\]

while the linked coefficient vanishes. This rejects a pointwise zero of the joint contact-plus-magnetic source. It proves no nonzero physical expectation and no asymptotic statement.

The packet then actually pursues the selected integrated comparison: it transports the full covariant coefficient toward the original cut. Comparison equation (9) retains its dependence on both outer configurations \(U,V\), the gluino at its original site, and both ordered errors. Their kernel factors are

\[
K(U,W)(W_l-U_l),
\qquad
(W_l^{-1}-V_l^{-1})K(W,V).
\]

The complete density/source remains between these factors. The identity is interpreted kernelwise before the final physical contraction; the external dependence is not replaced by a center-only multiplier. The resulting errors are not identified with bare kinetic defects acting on the already completed current.

Both bond orientations, Majorana orders, thermal arcs and electric/magnetic interference remain. The full Pfaffian/source polynomial and four-gluino density response remain. A charged spin-three-halves intermediate is retained until its removal follows from the complete final physical output. No individual charged factor is cycled through a physical trace.

### Literal-current temporal follow-up

The [README](../README.md), equations (11a)–(13), separates the source's temporal first difference from its second difference. Its exact product rule retains both neighboring-source products and the neighboring electric clovers at their actual outer times. Replacing the original three-slice coefficient by a complete-current second difference therefore leaves explicit coefficient and source-product terms.

For the positive physical-transfer eigenvalues \(\lambda_r,\lambda_s\), the spectral expression for the **literal complete-current** second difference has the multiplier

\[
\frac{\lambda_r}{\lambda_s}
+\frac{\lambda_s}{\lambda_r}-2
\]

under the original full \(\left|(T_{\chi_a^E}+T_{\chi_a^B})_{rs}\right|^2\) weight. Expansion uses the nonnegative thermal exponents displayed in the README, whose minimum is nine. The identity does not apply an inverse transfer to an arbitrary vector.

This is an accepted analytic identity for that literal current difference. It is not an identification with the native signed Ward remainder. No required smallness estimate is proved from the inherited logarithmic moments, and no impossibility theorem is claimed. The positive spectral weight of this different observable is not used to declare the native source-bearing functional positive.

## 3. Independent checks

Both final component checkers were read and independently executed with Python 3.12.14 and SymPy 1.14.0. Each declared receipt write was intercepted. The generated bytes matched the author receipt exactly; the reviewer wrote no author files. The [Ward component record](ward_component_review.json) and [comparison component record](comparison_component_review.json) give hashes, runtime and captured output.

| Component | Primary groups | Executed exact scope |
|---|---:|---|
| Complete density Ward | 2 | All six canonical modes and 64 occupations; 24 Gaussian rows, 24 nonzero contact rows, four full-spinor/boundary checks; 96 coherent/Fock comparisons, 192 separated Ward/neighbor equations, four seams and eight coincident contacts. |
| Transported coefficient | 3 | All 384 coefficient entries; 384 ordered face transports; 216 complete 128-by-128 auxiliary-color/Fock blocks with all 12 source rows, 64 occupations, both transport orientations and both external parameters. |
| Total | **5** | Replays add **zero** additional primary groups. |

The comparison author's first successful implementation was uncached. The independently executed **final** checker caches identical complete Fock products while retaining all 216 block comparisons. Its proof and checker hashes were frozen before replay. The author receipt did not yet exist at replay start; after the author run completed, the reviewer's captured receipt matched it byte-for-byte. The final replay took 368.910659328998 seconds. No fixture was weakened.

The finite nonzero cut errors are uncontracted auxiliary-color/Fock block errors. They are not evidence of a nonzero final color/Clifford-contracted physical pairing. The thermal fixture has one flat spatial site; it is not the original interacting spatial volume.

The reviewer additionally checked the two Gaussian equations on a separate full two-mode fixture with non-diagonal positive spatial matrix and complex pairing, and independently recomputed the four-leaf static clover. These are supplemental algebra checks and are not counted as new primary groups.

The full interacting \(N=36\) integral was not executed. No proof kernel was run. This review makes no hosted-execution claim; hosted bookkeeping and exact-head execution remain separately recorded evidence.

## 4. First missing estimate and score

The remaining comparison concerns the **signed combination** of the Wilson, divergence and curl coefficient sources, magnetic complement, retained boundary source and both source-bearing cut errors, after every original gauge integration. The temporal route additionally retains its first difference and exact curvature/source-product mismatches.

It must be controlled against the actual

\[
N^3 Z_N c_2(t)
=
\sum_a\left\|
T^{(t-2)/2}
(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}
\right\|_2^2
\]

at \(t=N/3\), \(3\mid N\), \(N\ge36\), \(|m|\le1/2592\), \(\beta_N=4\log N\). The new identities do not supply that bound. No absolute unmarked-column estimate, pure Gauss cancellation, scalar subtraction or coupling-window average is substituted.

Consequently neither actual physical numerator sign is proved, and no actual admissible mass or complete controlled-residual construction follows. The open original leaves remain

| Leaf | Unchanged weight | Outcome |
|---|---:|---|
| B08.3.3 | \(1/25\) | Required complete physical negative signal or original alternative proof not supplied. |
| B08.3.4 | \(1/25\) | Required complete physical positive signal or original alternative proof not supplied. |
| B08.3.5 | \(2/25\) | Actual admissible tuning/controlled residuals and remaining physical existence quantifiers not supplied. |

The requested gap \(1/100\) is not a new open leaf. B08.3.1, B08.3.2 and B08.3.6 are already credited and are not counted again. The selected new scored leaf is **none**. The ledger, criteria, weights and both assessments remain unchanged.

## 5. Frozen scientific files

Exactly seven scientific files are frozen by this review. Metadata, packet bookkeeping, publication information and review files are outside this seven-file scientific freeze. Their separate integrity checks do not create scientific credit.

| File | Bytes | SHA256 |
|---|---:|---|
| `README.md` | 16150 | `39c6a628bda52db5c2b6bc1262c5deab54e93c5544c423867558f0811f349d35` |
| `ward/joint_density_contact_ward.md` | 18934 | `94ad6da7f1ca0ed4fb654f978c5fa43190e0c05cc766e1b13736f8775bc27fde` |
| `ward/verify_joint_density_contact_ward.py` | 14001 | `7f7f80a26a3c35efb3227b2f0d31471ff00b827de2a42cb85bff18b9e0795e75` |
| `ward/joint_density_contact_ward_checks.json` | 2127 | `4074f7659baeb95d4b9e4b32fa05e71cf474b4b3b038c1aa561cc649e5db386d` |
| `comparison/transported_linked_coefficient.md` | 17518 | `3125de57e791f7e1995f98be865246ed2abea44395b235b2082ea8e742c09820` |
| `comparison/verify_transported_linked_coefficient.py` | 17299 | `26e0c2493888001ace38e7031f50479db3b2740b3f04bb4700ba200909291a25` |
| `comparison/transported_linked_coefficient_checks.json` | 1847 | `22d9c3e17c97be96febac61bc3ba60ebd35b2899b76e00af92077e4edc597ec4` |

The companion JSON is the machine-readable acceptance record. Any scientific-file change requires a renewed review of the changed content and updated hashes.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/joint_density_acceptance`.

