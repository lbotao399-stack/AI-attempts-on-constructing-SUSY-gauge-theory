# Removing the interior action

Write $H$ for the antiperiodic Hermitian Wilson operator and
$\vartheta$ for a link reflection. Fix the same $\beta$ on both
sides. For the [heat polynomial](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/locality.md) put

$$
 Y=(113/4-H^2)/28,\qquad
 B_k(x,U)=\operatorname{Re}\operatorname{tr}_{12}T_k(Y)_{xx},
 \qquad w_j=b_j(7/8)^j .
$$

Here $b_j$ are the Taylor coefficients of $\sqrt{1-z}$ at zero.
The action to remove is the finite sum

$$
 A_d=2u\sum_{i,j=0}^d w_iw_j\sum_x B_{|i-j|}(x,U).
$$

For an even box of side at least four, on the support of the
gauge weight, $|B_k|\le12$. The [mode locality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/locality.md)
uses *diagonal* blocks. A return path of length at most $2k$
only needs outgoing links based within $k$ hops. Paths crossing
a seam are included.

## A split at each range

The [block calculation](Harmonics.lean) intertwines powers of
$H^2$ by sitewise frame changes and site permutation. This gives
[gauge invariance](Gauge.lean) of $B_k$.
[Link reflection](Reflection.lean) intertwines $H$ with a
**minus** sign. Squaring removes this sign, so
$B_k(x,\vartheta U)=B_k(\vartheta x,U)$. The
[seam identities](SeamMap.lean) enter before the squaring.

For the coordinate $r$ along the axis, the upper interior is

$$
 I_k=\{x:n/2+k+1\le r,\quad r+k+1<n\}.
$$

Both endpoints of every needed link lie in the upper half by
[`controlled`](Margins.lean). The lower interior is
$\vartheta I_k$. Define $E_k$ as the complement of both
interiors and put $B_k^E=\sum_{x\in E_k}B_k(x,U)$. Restricting
the inner site sum to $I_k$ and $E_k$ gives $B$ and $S$,
respectively, **with the range $k=|i-j|$ for that summand**.
[The exact split](Split.lean) is

$$
 A_d(U)=B(U)+B(\vartheta U)+S(U).
$$

The [interior term](HalfWeight.lean) is continuous, gauge
invariant and determined by upper links. The remainder is
gauge and reflection invariant. The [slice count](Area.lean)
works even when the strips overlap. It gives
$|E_k|\le4(k+1)n^3$ and $|B_k^E|\le48(k+1)n^3$.

## Uniform area and locality bounds

Using [the two geometric estimates](Summable.lean)

$$
 (k+1)(7/8)^k\le4,\qquad
 (k+1)(7/8)^k\le8(15/16)^k
$$

and $\sum_{i=0}^d |b_i|\le2$, the [weighted sum](ModeSum.lean)
yields, for every $u\ge0$ and every $d$,

$$
 |S|\le1536u n^3,\qquad
 |S-S_{<h}|\le3072u n^3(15/16)^h .
$$

[`thin`](Thin.lean) retains precisely the terms of range less
than $h$. Agreement on all outgoing links based in $E_{2h}$
suffices to give the same truncated sum. The
[change between two supported fields](Range.lean) is at most
$6144u n^3(15/16)^h$. At $h=d+1$ the discarded sum is
[empty](FiniteFace.lean). Thus $S$ itself depends only on
links based in $E_{2(d+1)}$. For $u=\ell\log(1/a)$ and
$d=\lceil16u\rceil+1$ eventually, with fixed integer $\ell$,
[the physical margin vanishes](Shrinking.lean).

## The positive endpoint

Let $Z_u$ be the field-dependent heat multiplier, and
$R=\log Z_u-A_d$. For the soft operator, start at relative link
weight $\exp R$. The path to $\exp(R+S)$ ends at exactly

$$
 Z_u(U)e^{-B(\vartheta U)}e^{-B(U)} .
$$

[Multiplying each upper word](Absorb.lean) by $e^{-B(U)}$
preserves its half-space and gauge properties.
[Antilinear reversal](Reading.lean) supplies the other factor.
The [endpoint identity](Endpoint.lean) applies to the full
Berezin integral, including contacts and zero-vacuum
configurations. Apply the paired heat theorem to these modified
words and normalize by the **same modified vacuum**. For every
strict family with the coefficient data, the resulting
[`faceGrid`](Packets.lean) is positive semidefinite for all
$u\ge0$ and depths once the cutoff is fine enough. This step
does not require either limiting estimate. Only the insertion
$S$ has shrinking support. The full measure and the marked
words still involve links throughout the lattice.
