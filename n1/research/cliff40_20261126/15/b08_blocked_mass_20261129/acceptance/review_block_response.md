# Independent analytic and acceptance review: original-cut block response

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/block_acceptance_33`; distinct from the block note's author. This is an internal AI review, not human refereeing or formal proof certification.

## Frozen material

Scientific input: PR 213, commit `066aca08ef3b653ea76d64cfd999979e05a1c9ae`, tree `28cc97804f53363e8c81a2e6c402207dab123afe`.

Reviewed [block note](../block/original_cut_block_response.md): 12,820 bytes, SHA-256 `b236b4583cdb8c5d1673a095a6522d29874d9b26424d65d2967599ce23a0c3a2`.

I independently fetched the complete input tree, checked that it was not truncated, and matched all six supplied block-input blob identities to it. I also recomputed each local Git blob and SHA-256. The exact file list and hashes are in [block_reviewed_bytes.json](block_reviewed_bytes.json). [verify_block_reviewed_bytes.py](verify_block_reviewed_bytes.py) repeats the local byte checks.

## Analytic findings

**Accepted within its stated scope.** The note specializes inherited full-source block identities and their absolute locality estimate. It supplies no evaluated physical endpoint sign or tuned mass.

1. The chosen average is the increasing-coordinate forest average of the original exact block. It obeys \(QQ^\dagger=I\) and uses all 81 sites and every original spin/color coordinate. The fine covariance bound \(\|G\|\le2592\) and its spatial locality estimate apply to that same average. The later centered shortest-path average in the separate recentering source is different and is not substituted into this calculation.

2. With the inherited orientation and odd source tags on the left, the generating contact has a minus sign, while the ordered two-field Wick contraction has a plus sign. Thus

\[
P_2=w[K_{12}M_0+M_2],\qquad
wM_0=\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}.
\]

Both the fluctuation contraction and the full coarse mean coefficient are required. The displayed contact restores the original signed physical Pfaffian. Positivity of the lifted scalar \(w\) cannot turn that contact into a positive physical measure. The note correctly retains the absolute-to-signed ratio only when taking an absolute upper bound.

3. The row bounds use the original unrescaled B08 currents. The clover definition gives \(\|F_{\mu\nu}\|\le1\) and full adjoint-color norm at most two. Six Clifford terms give 12 for \(\chi\) and \(S_0\); three give 6 for \(T_0\). Disjoint site support gives squared row norms \(144N^3\), \(72N^3\), and \(18N^3\) for the spatial \(\chi\) sum and the centered \(S_0,T_0\) sinks. Combining the probe bound 12, the covariance factor \(4M\), and the four-spinor trace factor 4 gives

\[
4\cdot12\cdot12\cdot4M=2304M,
\]
\[
4\cdot(6\sqrt2)\cdot12\cdot4M=1152\sqrt2M,
\qquad
4\cdot(3\sqrt2)\cdot12\cdot4M=576\sqrt2M.
\]

The relevant covariance site distances are \(t\) and \(t-1\). The gauge support of a clover does not move the gluino row's site. Gauge dependence and thermal signs remain in the source coefficients and covariance. No change to the physical integration domain is used.

4. At fixed prescribed coupling, differentiation gives \(\partial_mG=-G^2\), \(\partial_mD'=3QG^2Q^\dagger\), and \(\partial_mw=w\operatorname{Tr}G/2\). I checked every sign in the displayed differentiated contact and the two ordered mean placements. The retained-action derivative is \(-3\chi^TCQG^2Q^\dagger\chi/2\). The full trace is over the complete fine Majorana space. The subtraction involving \(\partial_m Z_m\) is necessary for the connected normalized response and is present. Coarse zero modes are treated polynomially through the complete Berezin coefficients; no physical inverse is introduced.

5. Substituting the inherited full-current lower bound into the contact budget gives precisely the note's factor \(N^{9/2}\) and exponent

\[
N^4[2240+64\log(4\log N)]
-\frac{N/3-1}{512\cdot2592}.
\]

Since \(Z_{\rm abs}/Z_m\ge1\), the available upper budget has the stated lower bound \(2304\cdot2592\,e^{2239N^4}\). This establishes failure of this pair of estimates to certify small relative error. It does not establish growth of the actual error or impossibility of a better comparison. The note makes that distinction explicitly.

## Acceptance finding

The original domain remains \(3\mid N\), \(N\ge36\), \(t=N/3\), \(|m|\le1/2592\), and \(\beta_N=4\log N\). The numerator and determinant remain products of independently integrated amplitudes; no histories are merged by blocking.

No actual signed numerator value, determinant exclusion, strict joint residual enclosure, or admissible asymptotic mass family is present. The local extracted mass \(3m/(1+m)\) is not the original Ward readout. Therefore this note earns **zero additional completion credit**. The existing acceptance audit and rubric are reused unchanged; no new leaf or scoring subdivision is introduced.

This review checks the mathematics and scope of the frozen note. The byte checks are provenance checks, not additional scientific groups. No full finite-volume physical integral was evaluated in this review.
