# Sharp source bounds at fixed kernel dimension

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e84fee1e5dc86799707e00f7246d6b2462047c3b) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/abacd5603606ef5e4cd0c97f51cba730b14fe6df) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Let $a>0$ be the lattice spacing. At $k$ ordered positions use smeared gluino rows for $i\in s$ and massless equation rows otherwise. Each measurable test satisfies $a^2\|f_i\|_2\le B_i$ on the nonzero gauge support. Write $x_i$ for the singular height at position $i$ of a [sharp assignment](../HeightLabels/README.md).

## Removing the zero coordinates

For a measurable joint multiplier $w$ of the field and the heights, require at every nonnegative tuple on that support, with $M\ge0$,

$$
 |w|\prod_{\substack{i\in s\\\mathrm{gluinos}}}\sqrt a
 \prod_{\substack{i\notin s\\\mathrm{equations}}}\sqrt{x_i}
 \le M
 \prod_{\substack{i\in s,\ x_i>0\\\mathrm{gluinos}}}\sqrt{x_i}
 \prod_{\substack{i\notin s\ \mathrm{or}\ x_i=0\\\mathrm{remaining\ positions}}}\sqrt a .
$$

By [kernel saturation](../KernelOrder/README.md) each nonzero assignment has exactly the full nullity in zero positions, all of them gluinos. At nullity $2j$ the common zero-coordinate product on each side is $a^j$. [Absolute](Absolute.lean) minimizes the comparison at this nullity, keeping the factor $a^j$. Larger nullities than the number of gluino rows contribute zero.

## Original massless law

Let $R_j$ denote the integral of the gauge-weighted mass coefficient of degree $j$ restricted to nullity $2j$. On every even side at least two, $R_0=Z_0$, the original massless partition. [Physical](Physical.lean) bounds both the normalized integral of the absolute sum over sharp assignments and the modulus of the normalized signed integral by

$$
 M\left(\text{pairing count at degree }k\right)
 \left(\prod_{i\in\mathrm{source\ positions}} B_i\right)
 \frac{\displaystyle\sum_{\substack{0\le j\le\lfloor |s|/2\rfloor\\\mathrm{kernel\ orders}}}
 a^j R_j}{Z_0}.
$$

A gauge event restricts each integral in the numerator to that event. A measurable event forcing height at least $t$ under the stated conditional path law gains $\exp(-t)$. The finite sum is bounded above by the corresponding full mass polynomial truncated at the same degree.

[Selection](Selection.lean) proves measurability of the region cut out by the product inequality with unit multiplier, including the discontinuity at zero. It partitions both the signed word and the absolute variation exactly. Uniform control of the higher normalized restricted coefficients and the remaining low positive heights is open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ReducedHeights
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,076 upstream and 3 local modules use 128 library imports. Replay counted 21,451 constants, 8,528 named roots including 33 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `c3a553e79f0a33b6e8a6c761b0aef8ae1b672c79b0a0c87a8f48dd686392b740`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
