# The four-mode contribution to a separated chiral pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/411bae0b95fd83398cdd0e8a533461e1d4c5a246) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/188fc800130fe2412ab04dca3167c7527f71d6a3) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For U13 and U17 take the original massless four-antiperiodic regulator at even side $n\ge2$ and $\beta\ge0$. Use the charge matrix $C$, the overlap $D$, the orthogonal projector $P$ onto its kernel, and the ordered Pfaffian $p$ in the real mass variable. All fieldwise identities below hold on the nonzero gauge support. Multiplication by the gauge density extends the identities to the complete law.

## The singular contribution

[Limit](Limit.lean) applies the undivided equation of motion twice. For a singular field, [index divisibility](../AdjointIndex/README.md) and [Pfaffian order](../KernelOrder/README.md) give $p(X)=X^2 q(X)$. Write $R$ for the inverse of $D^\dagger D$ on the orthogonal complement of its kernel, extended by zero. The two affine matrices in the proof obey
$$
\big(P C^\dagger + mR D^\dagger C^\dagger\big)
 C\big(m+(1-m)D\big)
 =m\big(1+m(RD^\dagger-1+P)\big).
$$
Each of the two contractions costs one inverse power of $m$. The factor $m^2$ of the Pfaffian cancels them before taking $m$ to zero. The external change of rows tends to the identity. The remaining pairing uses $PC^\dagger$ and $q(0)=[X^2]p$, with the three signs and orders fixed in [pairing](Limit.lean). Nullity greater than four gives $q(0)=0$. The argument uses continuity at one fixed field and requires no interchange of a mass limit with integration.

[Weyl](Weyl.lean) also treats invertible fields. In a common Weyl space all complementary contractions reduce to the charge contact. At singular fields the vacuum multiplying this contact vanishes.

## Positive spin pairs

Use the spin order $(1,0)$ at a fixed site and color $i$. The positive block of $C$ has entries $C_{10}=1$ and $C_{01}=-1$. The one-pair contact is $+1$. Let $i,j$ denote site-color labels, with the following digit denoting spin. [Density](Density.lean) evaluates the remaining two-pair minor as
$$
P^{i0}{}_{i0}P^{j0}{}_{j0}
-\left|P^{j0}{}_{i0}\right|^2
-\left|P^{j0}{}_{i1}\right|^2.
$$
The first two spin rows at $i$ are orthogonal and have the same norm. Their Gram inequality proves nonnegativity including zero rows.

[Exact](Exact.lean) subtracts one contact from each of the two ordered pairs. For $i\ne j$ the gauge-weighted centered coefficient is the minor times [KernelOrder.density](../KernelOrder/Comparison.lean) at degree two. It is positive precisely when the gauge density is positive, the complex nullity is four and the minor is positive. For $i=j$ the answer is minus the massless vacuum density. A disjoint-support test excludes this last term.

The calculation is for the explicit coordinate words. Binding the [renormalized plus label](../../../lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean), proving a lower bound through the physical limits and handling the distinct periodic magnetic law require further input. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ChiralQuartet
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,251 upstream and 4 local modules use 130 library imports. Replay counted 25,814 constants, 9,717 named roots including 58 local, and 65 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `522cc4f1dd5bbace5d47e05b4cc71250bc11d4eed27e4d958ec2b17d9eeb1fa5`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
