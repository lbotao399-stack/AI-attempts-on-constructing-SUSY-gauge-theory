# Same-field Pfaffian comparison and massless equation words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8c81191f6d8799c3823c5e9f021c31059ba739bb) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e78d55d9f550bbabf9f462c1b81bf7603b1e9b14) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Keep the [ordered all-rank coefficient](../OrderedBound/README.md), [massless input](../../../u04_original_full_incident_native432_20261230/XuGap/ActualFiniteSU2OverlapU01.lean) and [complete finite path](../PathMaximum/README.md). Use even microscopic side at least two, spacing $a>0$ and microscopic coupling $\beta\ge0$. No change of the physical source or the denominator is made.

## Pointwise comparison

On the support where the gauge density is nonzero, take $D$ the original half-overlap, $C$ its charge matrix and $D_m=D+m(1-D)$ for $0<m\le1$. Write $p_m=\operatorname{Pf}(C D_m)$ in the original slot order. [Orientation](Orientation.lean) counts the $2^r r!$ permutations preserving the $r$ pairs in the reference form. The local reordering is even and the product per site is $-1$. Thus $\operatorname{Pf}(C)=(-1)^{n^4}=1$.

For $T$ the binomial inverse square root of $D_m$, [Resolvent](Resolvent.lean) and [Congruent](Congruent.lean) give

$$
\begin{aligned}
T^2 D_m&=1, & T^{\mathsf T} C D_m T&=C, & \det(T)p_m&=1,\\
D_{-m}^\dagger D_{-m}&=D_m^\dagger D_m,&
D T^2 &=\tfrac12(1+D_{-m}T^2).
\end{aligned}
$$

The adjoint product of $D_{-m}T^2$ with itself is the identity, so it has norm one. By normality and the overlap circle identity,

$$
\|T\|\le 1/\sqrt m,\qquad
\|D T\|^2=\|D^2 T^2\|\le 1,\qquad
\|T^{\mathsf T} C D T\|\le1.
$$

[Compare](Compare.lean) eliminates the determinant from the change of basis. For the original ordered rows $F_j$,

$$
\left|W_k(CD,F)\right|
\le p_m \prod_{j\in\mathrm{source\ positions}}\|F_j T\|_2 .
$$

[Equation](Equation.lean) retains the exact powers of the microscopic spacing. In particular $F_j=a\sqrt a\, f_jD$ gives $\|F_jT\|_2\le a\sqrt a\,\|f_j\|_2$. When every row has this form, continuity of the vacuum as $m$ decreases to zero gives the same inequality with $p_0$ and these row bounds. The pure equation field word at mass zero vanishes at every zero of $p_0$ on this support.

## Original normalized words

[Mixed](Mixed.lean) restores the gauge density including its zero set. For a bounded Borel request let $S$ be the unrestricted positions, and $B_j$ bounds for $\|F_j\|_2$ there and $a\sqrt a\,\|f_j\|_2$ elsewhere. The equation witnesses may depend on the field and must meet their bounds at every field. Write $W$ for the undivided massless numerator integrand, $Z_m$ for the integrated vacuum at mass $m$, $p$ for the product transition density and $E$ for any measurable event forcing the [prefix maximum](../PathMaximum/README.md) to reach $t$. [History](History.lean) and [Maximum](Maximum.lean) give

$$
\frac{\int_E |pW|}{Z_0}
\le e^{-t}\frac{Z_m}{Z_0}\left(\frac1{\sqrt m}\right)^{|S|}
\prod_{j\in\mathrm{source\ positions}}B_j .
$$

For the pure equation request with fixed test rows, the massless endpoint gives

$$
\frac{\int_E |pW|}{Z_0}
\le e^{-t}\prod_{j\in\mathrm{source\ positions}} a\sqrt a\,\|f_j\|_2 .
$$

For any measurable event, divide both sides of `equation_event` by the positive $Z_0$. The normalized absolute integral is at most the original normalized vacuum probability of the event times the same product. The unconditioned functional obeys the product bound. These results retain all contacts and require no division by a vacuum value at a massless zero.

The unrestricted estimate still contains $Z_m/Z_0$ and inverse powers of the auxiliary mass. A uniform physical hierarchy, the low-mode estimates and (12.9) remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RelativeWord
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,996 upstream and 8 local modules use 128 library imports. Replay counted 18,338 constants, 7,770 named roots including 57 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `b80a6541209d3b7a127b96f694c7d9be33d7ba876442f36aa62a0aff3790e52e`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
