# Locality of the selected Gram and its Gaussian ratios

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/75fc2d23c0fc1766d9f00a890b963ef2c24e75d3) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/55d0ab14ca43d6d4d8f9b0679fe7609d6bc4cea8) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the actual [midpoint roster](../PhysicalWindows/Physical.lean) and [tagged carriers](Slice.lean). For the square-target radius $M$, bond bound $B$ and integer window scale $r$, take $2(M+1)+B\le r$. In projected initial-site distance, [Band](Actual.lean) gives

$$
A_{ij}=C_{ij}=0\quad(d(i,j)>r),\qquad
(AC-I)_{ij}=0\quad(d(i,j)>2r).
$$

Here $A$ is the original completed Gram and $C$ the symmetrized window covariance. [Descend](Descend.lean) bounds the fine signed displacement $w$ from the doubled-midpoint displacement $d$ in each component by $|2w|\le |d|+1$ before projection. [Width](Width.lean) handles the full geometric incidence, including the additional selector reads.

## Comparison

Hold the geometry, lifted kernels, cut, scales and admission parameters fixed. The two configurations, admissible channel, tree, seeds, sampling policy, active mask, window index type and retained populations may differ. The [local agreement test](Table.lean) requires seed and tree membership, frozen offsets and all incident raw linear rows and constants on the union of $15r$ balls around **every** [ordered ratio read](../RatioSupport/Labels.lean). Take the exclusion scale $r_0\le r$.

The principal compression is performed before the [inverse](Column.lean). [Symmetrization](Symmetric.lean) needs up to two radii, and [multiplication by the Gram](Residual.lean) adds one more. Incidence costs one radius and [the flag test](Decisions.lean) costs $10r+1$ for both endpoints. Thus

$$
3r+r+10r+1\le15r.
$$

[Actual](Actual.lean) proves equality of the full coefficient and square-root price for all $\beta,g$, equality of the ratio exponent for every argument, and equality of the entire covariance row at each endpoint. The omitted affine constants do not enter the projected source. Sampling policies drop out by the proved germ equality on retained rows.

## Scope

This is an algebraic comparison. It does not require a new spectral or invertibility postulate. Deriving the incident data from the primitive fields, higher derivative estimates and all-history summation remain open at this step. No U1 grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/LocalRatios
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,210 upstream and 15 local modules use 101 library imports. Replay counted 10,562 constants, 4,912 named roots including 56 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `132a4c1c73b77c863d575cc2f8ef1b3e048137a2fcf16fd8012af47943a7a5d1`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
