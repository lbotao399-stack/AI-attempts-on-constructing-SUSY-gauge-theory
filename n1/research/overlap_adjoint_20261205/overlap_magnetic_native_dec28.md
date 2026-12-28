# From the transported sign at the sampled links to the four missing columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, U14–U17. Li Botao, operator. OpenAI Codex GPT-6
/root, 28 December 2026 UTC. Input `fcd1a39985050fda176f1163f409ee2e381f1aad`.
[Sources and replay](NativeGrid/README.md).
Use the periodic auxiliary box P of [Reference §1](overlap_magnetic_reference_dec28.md).
The physical A box retains the four antiperiodic spin signs.

## 1. Which sign is occupied

Use the width $M=2k+1$ of [Bands §§1–3](overlap_occupied_bands_dec24.md).
The physical terminal width is $M=L^N$, $N\ge1$. The statement
at $k=0$ concerns the transported free sign. The interacting
fine Wilson comparison in Bands §3 remains separate. Fix the
side $n$ and a link configuration $U$ within $n^{-4}$ of the
reference in the link chord. Apply the seam before reading the
adjoint links. The reflected site map and the four spin phases
$(-\mathrm i,\mathrm i,-1,1)$ give the isometry
[NativeSlots](NativeGrid/NativeSlots.lean). In its coordinates
$\Gamma$, the physical chirality of [Transfer (1)](overlap_magnetic_transfer_dec28.md),
is the negative of the native chirality matrix.

For the native transported free sign `signSource` let $T$ be its
spectral sign. The positive projection is $(1+T)/2$.
The physical occupied projection $H$ is the pullback of its
complement. With $P_\pm=(1\pm\Gamma)/2$, this gives
$$
 \begin{aligned}
 H&\longleftrightarrow (1-T)/2,\\
 D_H&=P_+H+P_-(1-H)=\Gamma(H-P_-)
       \longleftrightarrow (1+\text{native chirality}\,T)/2 .
 \end{aligned}
$$
See [native_half](NativeGrid/NativeGrade.lean) and
[NativeSign](NativeGrid/NativeSign.lean).
All singular values below are in these half-overlap units.

Let $\delta=D/n^2$ bound the deviations from identity of the
signed elementary loops, with $D>0$ as in
[patch_choice](NativeGrid/PatchChoice.lean). The free kernel
moments are `nativeMoment` of orders zero and two for the
sign, and `secondMoment` for the ordered Dirac kernel.
Exchanging consecutive directions and using the isometries on
both sides costs at most $\delta$ per exchange.
[NativeSquare](NativeGrid/NativeSquare.lean) and
[NativeLoops](NativeGrid/NativeLoops.lean) retain the reverse
steps. [NativeKernel](NativeGrid/NativeKernel.lean) sums every
lift of a fixed endpoint. Thus the absolute row bound on the
defect of the squared sign source is
$$
 \operatorname{loss}(\delta)=96\delta\,
 \operatorname{nativeMoment}(2)\operatorname{nativeMoment}(0).
$$
For $\operatorname{loss}(\delta)\le1/2$, the sign correction and
the replacement of the axis average by the ordered word give
[sign_comparison](NativeGrid/NativeCompare.lean) in counting norm,
$$
 \begin{aligned}
 \|D_Hu-\operatorname{word}(k,U)u\|
 &\le\left(6\operatorname{nativeMoment}(0)
       \frac{\operatorname{loss}(\delta)}{1-\operatorname{loss}(\delta)}
       +2\delta\,\operatorname{secondMoment}\right)\|u\|\\
 &\le \operatorname{signPrice}(D)n^{-2}\|u\|.
 \end{aligned}
$$
Here the word includes the same seam. The bounds are uniform in $k$.

## 2. The stationary graph

For a based plaquette or winding holonomy in the fundamental
representation, write its matrix as $U$ in this paragraph.
The three [coordinate readings](NativeGrid/LieSlot.lean) are
the imaginary and real parts of its upper right entry and the
imaginary part of its upper left entry. Their matrix in the
original basis is $(U-U^\dagger)/2$. This implements the
curvature coordinate of [November §7.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob `693327be07b624cd7c98344da10f6c6bab533fbb`, opening equations
for the Wilson cost and curvature.
Conjugation by the entire root path precedes the reading.

Take the finite expansion [ConnectedRows](NativeGrid/ConnectedRows.lean).
A term has coefficient `coeff`, adjoint transport entries and
one or two such readings. Its radius bounds a lifted displacement
in each direction. If either reading winds, its radius is at
least $n$. In every row and every column require, for fixed
$C\ge0$ and $a>0$,
$$
 \sum_{\substack{\mathrm{opposite\ endpoints}\\
                  \mathrm{and\ terms}}}
 |\operatorname{coeff}|(1+\operatorname{radius})
 \exp(a\operatorname{radius})\le C .
$$
The distance is at most four times the radius. Reserve half
the exponent for winding and take the torus rate to be
$\min(a/8,\operatorname{nativeRate})$. Each local reading
costs at most $\operatorname{chartPrice}/n^2\le1$, and every
winding reading costs at most one. Hence
$$
 \exp(-an/2)\le\frac{16}{a^2 n^2},\qquad
 \operatorname{connectedPrice}
       =C\left(\operatorname{chartPrice}+\frac{16}{a^2}\right).
$$
The weighted row and column bounds for $G_0$ are both
$\operatorname{connectedPrice}/n^2$. They hold for the stated
spin-reality average. [connected_real](NativeGrid/ConnectedRows.lean)
recovers the unchanged entries when the input obeys the native
reality identity. For an actual stationary history one still
has to supply this representation and its coefficient estimates,
or the direct [Stationary](NativeGrid/SampledBand.lean)
bounds and reality. See [Stationary §1](overlap_occupied_stationary_dec24.md).

With $A=\operatorname{projectionPrice}=2+12\operatorname{nativeMoment}(0)$,
the bound on $C_0=(1-H)G_0H$ is
$b=(1+A)A\operatorname{connectedPrice}/n^2$. For $b\le1/2$,
$$
 \begin{aligned}
 F&=(H+C_0)(1+C_0^\dagger C_0)^{-1}(H+C_0)^\dagger,\\
 \|F-H\|&\le 2b+b^2+(A+b)^2 b^2/(1-b^2)
          \le(3+(A+1)^2)b .
 \end{aligned}
$$
The bound holds in the weighted rows and columns and hence in
operator norm. [sampledBand](NativeGrid/SampledBand.lean) now
supplies the comparison of Transfer §1 with
$B=\operatorname{signPrice}(D)+(3+(A+1)^2)(1+A)A\operatorname{connectedPrice}$.

## 3. The determinant and scale

For the original positive shift $\epsilon$ and sufficiently
large side in [patch_result](NativeGrid/PositivePatch.lean),
[Witness](NativeGrid/NativeWitness.lean) gives
$$
 \begin{aligned}
 \operatorname{rank}F&=6n^4-4,\\
 \ker D_F&=\operatorname{ran}P_+\cap\ker F,\qquad
             \dim_{\mathbb C}\ker D_F=4,\\
 \|(1-F)w\|&\ge\epsilon\|w\|/(96n)
                   &&(w\in\operatorname{ran}P_-),\\
 \|D_Fu\|&\ge\epsilon\|u\|/(192n)
                   &&(u\perp\ker D_F).
 \end{aligned}
$$
In fact $\|D_Fu\|^2=\|FP_+u\|^2+\|(1-F)P_-u\|^2$.
[PairedReading](NativeGrid/PairedReading.lean) constructs the
paired bases in $\operatorname{ran}H$ and
$\operatorname{ran}P_+\cap(\ker D_F)^\perp$.
The single compression of $P_+(H+C_0)$ in these frames has
real determinant at least $(c/n)^{6n^4-4}$ for the fixed
$0<c\le\min(\epsilon/192,1/5832)$. This includes $G_0=0$.

Use the terminal parameter $x$ of
[Pair §§1–3](../mass_gap_20261227/gap_twisted_pair_dec27.md)
and $S_x=\exp((\log\log x)^2)$. Starting at side $32\cdot3^i$
bounded by a fixed multiple of $\lceil(\log x)^2\rceil$,
take the first further power of three giving
$n\ge x^{1/4}S_x^{-3/8}$. For all sufficiently large $x$ the
last exponent is positive and
$$
 n<3x^{1/4}S_x^{-3/8},\qquad
 \frac{n^{-2}}{x^{-1/2}S_x}\le S_x^{-1/4},\qquad
 n^4\frac{S_x}{x}\le 81S_x^{-1/2}.
$$
[ChosenTerminal](NativeGrid/ChosenTerminal.lean) imposes both
strict chart tests. The same Haar patch works for all widths
and satisfies the volume bound of [Scalar §4](overlap_magnetic_scalar_dec28.md).
The bound on $D_F$ concerns this auxiliary torus.
The physical energy projection in [GridGap](MagneticGrid/GridGap.lean)
requires the marked integral and the continuum hypotheses there.
