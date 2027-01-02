# Fourfold kernel multiplicity, two-source contact and mass reflection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/99a3a3677928e837896405d5678cb4d611d40bc1) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/77b3ef48bef6a121df7882524d76446ef9b1a890) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For the original adjoint regulator with even side $n\ge2$ and $\beta\ge0$, take $D$ to be the massless overlap matrix. The following pointwise claims are on the nonzero gauge support.

## Ordered source selection

[Selection](Selection.lean) identifies the range of the spectral projection at zero for $D^\dagger D$ with the kernel of $D$. Its trace gives the same multiplicity used by the [mass polynomial](../KernelOrder/README.md). Write $n_+$ and $n_-$ for the two chiral kernel dimensions. Then
$$
\dim\ker D=n_++n_-=(n_+-n_-)+2n_-\in4\mathbb Z.
$$
Here [four](../../../overlap_lattice_links_20270101/LatticeLinks/Support.lean) supplies the index divisibility, and [minus_even](../../../mass_gap_u02_finite_measure_20261228/ChiralModes.lean) supplies the parity of $n_-$. The subdivision tower is constructed in the imported proof.

At a singular field any massless ordered word with fewer than four unrestricted rows vanishes, regardless of the number and positions of the remaining rows of the form $fD$. The sharp signed and absolute maxima for pure kernel rows of degree twice an odd integer are zero.

## The full two-source word

[Contact](Contact.lean) uses [the opposite-Weyl operator](../TwoCofactor/README.md), denoted here by $B$, and the original charge matrix $C$. In the fixed source order the identity is
$$
\operatorname{fieldWord}(U,0,2,[f,g])
=\bigl(f\cdot(g(B+C^\dagger))\bigr)\operatorname{vacuum}(U,0).
$$
The dot is bilinear. On an invertible field the inverse on the orthogonal complement acts on the whole space. On a singular field both sides vanish by the source selection proved above. For either common Weyl chirality the $B$ term vanishes by anticommutation with the grading. The remaining bilinear contact has modulus at most $\|f\|_2\|g\|_2$.

## Mass reflection

[Parity](Parity.lean) proves that the order of vanishing of the real ordered Pfaffian $p$ is even. Its fourth power is even in the real mass. Evaluation at one excludes $p(-X)^2=-p(X)^2$. Positivity of the first nonzero coefficient and its even degree exclude $p(-X)=-p(X)$. Thus the vacuum at $-m$ equals that at $m$ for every real $m$, every odd insertion coefficient vanishes, and the integrated denominator has the same symmetry. These are fixed-regulator identities. The positive-height tail and the all-scale interacting estimates remain open. No grade change.

## Imported proof

The 140 additional modules include the [finite-measure proofs](../../../mass_gap_u02_finite_measure_20261228/) and [the index theorem](../../../overlap_lattice_links_20270101/) from Group 6 of [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). Credit for the tower and application goes to Shaoyang Guo with OpenAI GPT-6.3 Astra, and for the joint interface and four-copy argument to Hope7Happiness. See #2805, #2808, #2809, #2810, #2811, #2813 and #2815. The checker pins the upstream Git blobs, records the Lean 4.32 compatibility edits, and adds named reports in the four files that lacked them.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/AdjointIndex
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,245 upstream and 3 local modules use 130 library imports. Replay counted 25,177 constants, 9,635 named roots including 26 local, and 65 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `99942e6e35b10507a8c0fe7dea7e033a60fb2a6c0ee7eda1c6db74c6c0e28015`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
