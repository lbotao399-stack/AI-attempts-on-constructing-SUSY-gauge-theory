# A low source coefficient forces invisible kinetic directions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · Adjoint overlap D01.2 · Xu U07–U09
[Input c9b41ba2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c9b41ba2ac9a16b97d8711921e12447e6b2fc44d).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author, 29 December 2026 UTC.

The [fixed-height argument](../../mass_gap_u1_u07_fixed_height_20261229/README.md), blob
`1b7ccc27cf4323113619d3c1e6576be1d376832c`, is due to Claude Opus 5.6.
We strengthen the finite obstruction, transfer a lower bound to the **bare gauge probability**, and test two proposed rates from the
[uncut criterion](../../mass_gap_u1_post_map140_actual_sources_20261229/notes/U07-positive-sea-actual-uncut-observer-source-criterion-dec30.md).
The [construction of a signal](placements.md) uses the named analytic hypotheses.
The Lean implications below take the signal and the high-line estimate as inputs.

## 1. One list, with its ordered sign

Use the same four antiperiodic spin seams, periodic links, positive exponent, orientation,
smooth collar and mass as in [Source §§1–2](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Let $a$ be the microscopic spacing, $m=a\rho$ with $0<m<1$, $D$ the massless half-overlap,
$D_m=m+(1-m)D$ and $K_m=(1-D)D_m^{-1}$. At an admitted link field $U$, put
$E_b=\mathbf1_{[0,ab)}(|D|)$ for $b>0$. A height is a singular value $c$ of $D$.
The code indexes its full projector by $c^2$. All zero modes are retained.
Write $X$ for an ordered list of $n>0$ rows, regarded as a matrix on the fine counting space.
The unscaled centered reading $W_X^{<b}$ uses contractions
$$
   (XE_b) K_m C^{-1}(XE_b)^T = X E_b K_m C^{-1}X^T .
$$
Here $C$ is the original charge matrix. The equality uses the reducing projector and
$E_b C^{-1}=C^{-1}E_b^T$. The sum over pairings starts with the first position, chooses a partner at zero-based offset $j$ in the remaining list, contributes $(-1)^j$ and deletes precisely those positions.
It vanishes on odd length. The uncut reading $W_X$ takes the full height set.

For $p_m=\operatorname{Pf}(CD_m)$ the physical centered **source** reading is
$$
 p_m(1-m)^{\lfloor n/2\rfloor}W_X^{<b}.
 \tag{1}
$$
See [VisibleRead](VisibleRead.lean), [VisibleLow](VisibleLow.lean) and
[the ordered deletion proof](../ResidualLaw/SeaWick.lean).
The tilt is the one in [SeaDeletion](../ResidualLaw/SeaDeletion.lean).
Field order restores $\mathrm i^n$ by [Words (3)](../overlap_occupied_words_dec24.md).
The unit contact is separate. There is one vacuum, including on configurations with a massless kernel.

If $W_X^{<b}\ne0$, the exterior product of the rows of $XE_b$ is nonzero by (1).
Therefore $XE_b$ maps onto $\mathbb C^n$. Choosing a right inverse $M$ gives $T=E_bM$,
$$
          XT=1,\qquad \operatorname{ran}T\subseteq\operatorname{ran}E_b .
$$
This is [VisibleBlade](VisibleBlade.lean). Independently, for a nonzero ordered Pfaffian,
[VisibleRight](VisibleRight.lean) constructs $T$ using the inverse of the skew contraction matrix.

For any observer $B$ on the fine space,
$\ker(BT)\subseteq X(\operatorname{ran}E_b\cap\ker B)$. Thus
$$
 \boxed{\quad n-\operatorname{rank}B
      \le\dim X(\operatorname{ran}E_b\cap\ker B)
      \le\dim(\operatorname{ran}E_b\cap\ker B).\quad}                 \tag{2}
$$
The first bound retains the very source rows which detected the word.
For any nonzero $v$ in the intersection,
$$
 \|Dv\|^2 =
 \sum_{\substack{c<ab\\\mathrm{distinct\ heights}}}
       c^2\|\mathbf1_{\{c\}}(|D|)v\|^2 < (ab)^2\|v\|^2 .
$$
Strictness follows from the positive norm in at least one full eigenspace.
If $\operatorname{rank}B<n$, take $\|v\|=1$ with $Xv\ne0$.
The same $v$ works at all $h\ge b$ and for every compatible $G$,
$$
 E_hv=v,\qquad E_hGBE_hv=0,\qquad
 \det(1-E_h+E_hGBE_h)=0 .                                          \tag{3}
$$
Taking $G=B^\dagger(BB^\dagger)^+$ gives the orthogonal projection onto
$\operatorname{ran}B^\dagger$ as $GB$, also for dependent output rows.
The identity extension in (3) makes the determinant exactly that of the compression on
$\operatorname{ran}E_h$. See [VisibleStrict](VisibleStrict.lean),
[VisibleWitness](VisibleWitness.lean) and [VisibleDet](VisibleDet.lean).

## 2. Absolute weight and probability

Use the positive sea probability $\mathbb P_m$ with density
$\mathrm{gaugeDensity}\,p_m/\mathcal Z_m$ over product Haar and the actual auxiliary draws.
Let $\mathbb E_m$ denote its expectation. On one such history let
$$
 F=\sum_{\substack{i\\\mathrm{lists}}} c_i W_{X_i},\qquad
 G_b=\sum_{\substack{i\\\mathrm{lists}}} c_i W_{X_i}^{<b},\qquad
 \mathcal A_b=\{G_b\ne0\}.
$$
All lists have length $n$. Coefficients and rows are measurable and may depend on the history.
On admitted histories assume $\sum_{\substack{i\\\mathrm{lists}}}|c_i|\le P$ and
$\|(X_i)_j\|\le\sqrt a\,P$ for each row position $j$.
In code the observable vanishes off admission for $n>0$.
[VisibleBorel](VisibleBorel.lean) measures $\mathcal A_b$ by a finite spectral sum,
with no choice of eigenvectors. On this event choose one nonzero summand **before**
quantifying over $B$. The same list satisfies (2) for all observers.

On the complement $F=F-G_b$. Hence
$$
 |\mathbb E_m F|-\mathbb E_m|F-G_b|
   \le\mathbb E_m\!\left[\mathbf1_{\mathcal A_b}
      \sum_{\substack{i\\\mathrm{lists}}}|c_iW_{X_i}|\right].          \tag{4}
$$
For a line the summed absolute price is at most
$\|x\|\|y\|/m\le P^2/\rho$ by [SeaVariation](../ResidualLaw/SeaVariation.lean).
Write $|\mathrm{wicks}(n)|$ for the exact length of the ordered pairing enumeration.
With the [finite price](VisibleFamily.lean)
$$
 \mathrm{visible\_price}(n,P,\rho)
    =P\,|\mathrm{wicks}(n)|\,(P^2/\rho)^{\lfloor n/2\rfloor}
$$
we have the separate estimate
$$
 \begin{aligned}
 |\mathbb E_m F|-|\mathbb E_m(F-G_b)|
 &\le |\mathbb E_m G_b|\\
 &\le \mathbb P_m(\mathcal A_b)\,\mathrm{visible\_price}(n,P,\rho).
 \end{aligned}                                                       \tag{5}
$$
Only the **signed** error is needed in (5).
[VisibleEvent](VisibleEvent.lean) and [VisibleMargins](VisibleMargins.lean)
prove these assertions and their eventual strict submargin versions.
No independence between lines is assumed.

## 3. Forgetting all auxiliary draws

The bare event $\{\operatorname{rank}E_b\ge n\}$ contains the image of $\mathcal A_b$.
[VisibleTrace](VisibleTrace.lean) proves Borel measurability from
$\operatorname{tr}E_b=\operatorname{rank}E_b$. The cut is set to zero off admission.
Let $D'$ be any [SeaDraw](../ResidualLaw/SeaDraw.lean) with this same regulator.
For every measurable bare set $S$, pulling back by its link map gives
$$
  \mathbb P_m^{D'}\{U\in S\}
     =\int_S \frac{\mathrm{gaugeDensity}(U)\,p_m(U)}{\mathcal Z_m}
               \,dU = \mathbb P_m^{\rm gauge}(S).
$$
Here $dU$ is the original product Haar measure. This follows directly by mapping the
unweighted law to product Haar before inserting the link density.
[VisibleGauge](VisibleGauge.lean) consequently gives
$$
 \mathbb P_m^{D'}\{\operatorname{rank}E_b\ge n\}
       \ge \mathbb P_m(\mathcal A_b).                                 \tag{6}
$$
On the new draw there need be no copy of the list or its weights.
The rank inequality alone gives $\dim(\operatorname{ran}E_b\cap\ker B)\ge n-\operatorname{rank}B$
and (3) for any $B$ of rank below $n$.
See [VisibleObstruction](VisibleObstruction.lean).
The stronger statement $Xv\ne0$ in (2) stays on the original hit event.

## 4. Rounded schedule and two failed sufficient criteria

On one terminal plateau use [Start (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md),
$L>1$, $0<\theta<1$, $u=\lceil N^\theta\rceil$, $v=\lceil\sqrt u\rceil$,
$\rho=L^{-v}$ and $P=C_0(1+N)^M$. With $l=\lfloor n/2\rfloor$,
for any fixed $c>0$ and fixed real $J,K$,
$$
\begin{aligned}
 &(1+N)^J\rho^{-K} L^{-cu}\,\mathrm{visible\_price}(n,P,\rho)\\
 &\quad=|\mathrm{wicks}(n)|\,C_0^{2l+1}
    (1+N)^{J+M(2l+1)}\rho^{-(K+l)} L^{-cu}\longrightarrow0 .
\end{aligned}
$$
[VisibleRate](VisibleRate.lean) uses the rounded [SeaRapid](../ResidualLaw/SeaRapid.lean).
Under $\liminf|\mathbb E_m F|\ge g>0$ and $\mathbb E_m(F-G_{b_N})\to0$,
[VisiblePlateau](VisiblePlateau.lean) gives a probability **strictly greater** than any fixed
constant times $(1+N)^J\rho^{-K}L^{-cu}$ eventually on that plateau.
For varying plateaus use [VisibleSelection](VisibleSelection.lean).
At plateau index $j$ impose, for the finite list of prices there,
$$
      L^{-u/(j+1)}|\mathrm{visible\_price}(n,P,\rho)| < (j+1)^{-1}.
      \tag{7}
$$
Every sufficiently late candidate works, even on the prescribed recurring classes.
Each fixed $c>0$ eventually exceeds $1/(j+1)$.
The exact moving conclusion with the signal of [placements](placements.md) and the absolute
list error is [visible_selected](VisibleTransfer.lean),
$$
         \mathbb P_m^{\rm gauge}\{\operatorname{rank}E_{b_N}\ge n\}> L^{-cu}
                            \quad\text{eventually for each }c>0 .    \tag{8}
$$
To test a proposed $e^{-cu}$ with fixed $c>0$ and **varying** $L$, impose (7)
also with $L^{-u/(j+1)}$ replaced by $e^{-u/(j+1)}$.
On each fixed plateau take the exponent $1/((j+1)\log L)>0$ in the same bound.
This extra onset is essential when the ratios are unbounded.

Fix a sufficiently large selected period and a vacuum measurement. Even if one
chooses its retained stage $\sigma$ first, the rank is bounded by
$12(d/a_\sigma)^4$ independently of later depth at this fixed stage. Choose $n$
larger by constructing an auxiliary **test word**, leaving the vacuum law unchanged.
For every fixed $h>0$ eventually $b_N\le h$. On the event of (8) the smallest
compressed eigenvalue $\gamma_N(h)$ of the criterion is zero. Thus an exponential
upper estimate for $\mathbb P_m\{\gamma_N(h)<\gamma\}$, $\gamma>0$, fails at the
rates just specified. For every $p>0$ and every sufficiently late cutoff,
$$
 \int \left|\det(1-E_h+E_hGBE_h)\right|^{-p}\,d\mathbb P_m^{D'}=+\infty .       \tag{9}
$$
Use $0^{-p}=+\infty$. The measurable positive-probability subset suffices even
for the lower integral. [visible_new_inverse](VisibleTransfer.lean) proves (9);
for ordinary expectation take measurable matrices. This applies to the
uncut observer on the full low space, including zero.

**Scope.** Equation (8) allows the probability to tend to zero. It excludes
neither tightness at zero under the vacuum law nor vanishing exceptional mass for
a particular source with a sufficiently large observer chosen after that source.
The positive limiting weight in (4) belongs to the longer test list itself.
There is no assertion for a rank bound growing with the depth, a quotient
removing modes, or a window with an additional positive lower edge.
The kinetic inequality concerns the fine Euclidean half-overlap.
The energy spectrum of a selected continuum sector remains a separate question.
