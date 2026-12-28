# Four missing slots and the two microscopic integrals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, U14–U16. Li Botao, operator. OpenAI Codex GPT-6
/root, 28 December 2026 UTC. Input `a55afb3b552224d5491931a31786b9419d509dae`.
[Sources and replay](MagneticSource/README.md).

Use $H,F,D_F,n$ and the signed parallel transport of
[Native §§1–3](overlap_magnetic_native_dec28.md).
Here $n$ is the terminal site count per axis, $n\ge8$.
For the free transported word $W$ at any of those widths suppose
the signed elementary exchanges cost at most $D/n^2$ in operator
norm. On the marked patch the comparison constant is $B$ as in Native.

## 1. A bound uniform in the width

On the free four-dimensional grid keep the zero Fourier mode
separate. Let $G$ be the inverse free spin symbol away from zero,
extended by $G(0)=0$. Write $q(k)$ for the free difference energy
$2\,\mathrm{wilsonT}(\mathrm{centeredMomentum}(k))$ and put
$d(k)=q(k)^{-1/2}$ for $k\ne0$, $d(0)=n$. For neighboring
symbols $D_0,D_\pm$ at three nonzero modes, with inverses
$G_0,G_\pm$, use
$$
\begin{aligned}
 G_\pm-G_0&=G_0(D_0-D_\pm)G_\pm,\\
 2G_0-G_+-G_-&=G_0(D_++D_--2D_0)G_0\\
 &\quad-G_0(D_0-D_+)G_0(D_0-D_+)G_+\\
 &\quad-G_0(D_0-D_-)G_0(D_0-D_-)G_- .
\end{aligned}
$$
[ModeStep](MagneticSource/ModeStep.lean) bounds the first and centered
second symbol differences by the second absolute kernel moment times
$8/n$ and $(8/n)^2$, respectively.
If the triple meets zero, use the ordinary bound on the other
inverses and $n^{-2}d(0)^3=n$.
For the centered difference $\Delta_i G$ in the displayed order,
[green_triple](MagneticSource/ModeTriple.lean) and
[center_squares](MagneticSource/ModeSquare.lean) give
$$
\begin{aligned}
 \|\Delta_i G(k)\|
 &\le \frac{\mathrm{greenPrice}}{n^2}
       (1+d(k)^3+d(k+e_i)^3+d(k-e_i)^3),\\
 \sum_{\substack{k\\\mathrm{modes}}}\|G(k)\|^2
 &\le (3\,\mathrm{rootGradient}\,n^2)^2,\qquad
 \sum_{\substack{k\\\mathrm{modes}}}\|\Delta_i G(k)\|^2
 \le (6\,\mathrm{greenPrice}\,n)^2 .
\end{aligned}
$$
The constants are defined in [ModeInvert](MagneticSource/ModeInvert.lean)
and [ModePrice](MagneticSource/ModePrice.lean).
For a free spin column $v$ with right side $e+q b$ in position
coordinates, [summation by parts](MagneticSource/ModeEval.lean)
and Parseval give
$$
 \|v(0)\|\le n^{-2}\|v\|
   +3\,\mathrm{rootGradient}\|e\|
   +24\,\mathrm{greenPrice}\,n^{-1}\|b\| .                 \tag{1}
$$

Center the radial frame at an arbitrary site. At site $y$ relative
to it take the maximum coordinate length $r(y)$ of the shortest
centered lift and the cutoff $\max(0,1-16r(y)^2/n^2)$.
A signed step in this frame costs at most
$(32+4D)(1+r(y))/n^2$ in the localized difference.
The lifted coordinate order accounts for the plaquette exchanges.
The cutoff removes the discontinuous choice of lift.
[RadialPath](MagneticSource/RadialPath.lean) and
[LocalOffset](MagneticSource/LocalOffset.lean) telescope each offset
before taking the second kernel moment.

Write $M$ for the maximum site norm of the original column.
For any nonnegative majorant $w\le M$ the sum with the origin
omitted satisfies, for $R>0$,
$$
  \sum_{\substack{y\ne0\\\mathrm{sites}}}
       \frac{w(y)^2}{r(y)^2}
       \le 80R^2 M^2 + R^{-2}\|w\|_2^2 .
$$
This is [LocalShell](MagneticSource/LocalShell.lean), splitting at
$r(y)=R$. In (1) put the center residual into $e$ and divide the
remaining residual by $q$. The result for each color of a column
$u$ is bounded by
$$
 \mathrm{colorCost}(D)
 \left(\|Wu\|+n^{-2}\|u\|+R n^{-1} M+(Rn)^{-1}\|u\|\right).
$$
With $R=n/(6\,\mathrm{colorCost}(D))$ the three colors cost at most
$M/2$ in the third term. The [absorption](MagneticSource/LocalAbsorb.lean)
and [translated gradients](MagneticSource/CovariantPath.lean) give,
for a signed path of length $l$ with transport and shift $T$,
$$
\begin{aligned}
 \max_y\|u(y)\|
 &\le \mathrm{pointCost}(D)(\|Wu\|+n^{-2}\|u\|),\\
 \|Tu-u\|&\le l\,\mathrm{edgeCost}(D)(\|Wu\|+n^{-1}\|u\|).
\end{aligned}                                                     \tag{2}
$$
For $u\in\ker D_F$, $\|Wu\|\le2Bn^{-2}\|u\|$.
The vector read is $(1-H)u$, with
$\|Hu\|=\|(H-F)u\|\le Bn^{-2}\|u\|$.
On the complementary subspace apply (2) and the $n^{-1}$ floor
in Native §3. [slope_point](MagneticSource/SlopePoint.lean)
bounds the point evaluations of the graph slope $X$ and $X^\dagger$
uniformly on unit vectors.

## 2. Exterior calculation and error

Use the order of [Words](overlap_occupied_words_dec24.md)
with the [annihilation correction](overlap_occupied_words_erratum_dec28.md).
For a source column $z$, the two transformed letters are
$$
 a^\dagger\big((1-X)(1-H)z\big),\qquad
 a\big((1+X^\dagger)Hz\big).
$$
Write $\|z\|_1$ for the sum of absolute slot values. With $A$
the row and column bound on $H$, put
$Z=(1+A)\,\mathrm{pointCost}(D)(2B+1)$ as in
[SourceMissing](MagneticSource/SourceMissing.lean).
For each of the four missing unit vectors $u$,
$$
 \langle u,(1-X)(1-H)z\rangle
   =\langle(1-H)u,z\rangle,\qquad
 |\langle(1-H)u,z\rangle|\le Z n^{-2}\|z\|_1 .
$$
The graph determinant of Native §3 appears once by
[marked_factor](MagneticSource/SlaterEstimate.lean).
Moving each $a(u)$ to the right through the source word gives
zero at the reduced filled vector. A creation contributes its
contraction and the negative of the reversed product. An annihilation
contributes only the negative of the reversed product.
Thus for an ordered word of length $l$, [CarEstimate](MagneticSource/CarEstimate.lean)
gives
$$
 |\mathrm{markedEntry}|
 \le \operatorname{Re}\det D_{\rm red}\,
     Z^4 n^{-8}(\mathrm{wholeLetter}+4)^l
     \prod_{\substack{1\le i\le l\\\mathrm{letters}}}\|z_i\|_1 .
                                                               \tag{3}
$$
Here $\mathrm{wholeLetter}=(1+A)(1+\mathrm{complementCost})$
bounds the two transformed letters per unit slot sum.
On four letters [WordMixed](MagneticSource/WordMixed.lean)
gives the order $12|34+34|12-13|24-24|13+14|23+23|14$ of the
two-by-two minors. Mixed words with fewer than four creations
give zero at this length.

Take the short two-letter lists $P,Q$ of [SeriesCaps](MagneticSource/SeriesCaps.lean),
their errors $E,F'$ and their joint list $J$. The unmarked interaction
is $V$. Use the word norm given by the absolute coefficient sum with
the last two factors of (3). The leading bound on each list is
$b n^4$ with $b=1+144(\mathrm{wholeLetter}+4)^2\mathrm{stencilMass}$.
The inputs on $E,F',J,V$ in that order are $e n^4,e n^4,e n^8,e$,
where $0\le e\le1/2$. For any truncation write $1+R$ for the
unmarked exponential. The norm of $R$ is at most $2e$.
Then
$$
\begin{aligned}
 &((P+E)(Q+F')+J)(1+R)-PQ\\
 &\quad=E(Q+F')+PF'+J+((P+E)(Q+F')+J)R,\\
 &\|\text{right side}\|\\
 &\quad\le e n^8\left((b+e)+b+1+2((b+e)^2+e)\right)
       \le 14 b^2 e n^8 .
\end{aligned}
$$
The factor $n^8$ cancels exactly against (3).
[WordSplit](MagneticSource/WordSplit.lean) keeps the leading term
as the two actual short lists. [SlotProduct](MagneticSource/SlotProduct.lean)
uses (2) with their flat plus-fiber identity.
Writing $\delta=\mathrm{stencilPrice}\,\mathrm{shiftPrice}/n$
as in [SlotCross](MagneticSource/SlotCross.lean), the total error
relative to the reduced determinant is bounded by
$$
 18\delta+14Z^4 b^2e
 \le 18/2304+1/128=1/64.                                  \tag{4}
$$
The two inequalities on $\delta$ and $e$ follow at the delayed
scales of [MarkedDelay](MagneticSource/MarkedDelay.lean) for
bounded stencil mass, lengths bounded by a fixed multiple of
$1+\lceil(\log x)^2\rceil$ and $e(x)\to0$.
[SeriesLimit](MagneticSource/SeriesLimit.lean) bounds the successive
exponential terms by a geometric series. [SeriesError](MagneticSource/SeriesError.lean)
passes (4) to its limit. The leading real bracket is at least
$1/32$ by [Scalar (3)](overlap_magnetic_scalar_dec28.md).
The remaining real margin is at least $1/64$.

## 3. The empty column

On the separate $n^{-2}$ patch of the trivial links retain
the magnetic transition functions. In each color lift to the
$2n$ grid. The norm multiplies by four. In at least one axis
translation by $n$ reverses the sign. Thus
[twist_floor](MagneticSource/TwistFloor.lean) gives
$$
 2\|u\|\le n\,\mathrm{freeCost}\,\|Wu\|.
$$
The path perturbation and band errors cost
$(2B+\mathrm{vacuumPath})n^{-2}$ before the factor of $n$.
At the delayed vacuum scale,
[TwistGap](MagneticSource/TwistGap.lean) gives
$\|u\|\le n(1+\mathrm{freeCost})\|D_Fu\|$.
The rank is $6n^4$. The [ordered determinant](MagneticSource/TwistDet.lean)
is at least $(2n(1+\mathrm{freeCost}))^{-6n^4}$.
For word cost at most $1/4$,
[vacuum_converges](MagneticSource/TwistSeries.lean)
leaves at least half this value in the real part.
[TwistTime](MagneticSource/TwistTime.lean) uses
$n^4S_x/x\le81 S_x^{-1/2}$ with $S_x=\exp((\log\log x)^2)$.

## 4. The two original integrals

In the notation of [Pair §1](../mass_gap_20261227/gap_twisted_pair_dec27.md),
write $n_N=nL^N$ and $a_N=a_0L^{-N}$, where $n a_0=d$.
For the supplied positive eigenvalues $L^{-3}\lambda_j$ of
the mass line, [BareParameters](MagneticSource/BareParameters.lean)
gives
$$
 \begin{aligned}
 \left(\prod_{\substack{0\le j<N\\\mathrm{levels}}}L^{-3}\lambda_j\right)
     \frac{L^{3N}}{\prod_{\substack{0\le j<N\\\mathrm{levels}}}\lambda_j}&=1,\\
 a_N^4 h^{-2}
    \frac{L^{3N}}{\prod_{\substack{0\le j<N\\\mathrm{levels}}}\lambda_j}
  &=\frac{a_0^4 h^{-2}}{L^N\prod_{\substack{0\le j<N\\\mathrm{levels}}}\lambda_j}>0 .
 \end{aligned}                                                     \tag{5}
$$

On P take the range of $(1+\mathrm{polarity}(\mathrm{fineKernel}))/2$
with the magnetic transitions on the links and periodic spin.
Use an ordered orthonormal paired frame of this range and one of
the plus space. [BareOccupation](MagneticSource/BareOccupation.lean)
proves the invariance needed to choose these frames.
[BareMatrix](MagneticSource/BareMatrix.lean) supplies measurable
matrix elements. At each site and color the two plus letters in
[BareMass](MagneticSource/BareMass.lean) are $a_1^\dagger,-a_0^\dagger$
in the zero-based spin order. The charge block is
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$, so
$$
 \tfrac12(a_1^\dagger a_0^\dagger-a_0^\dagger a_1^\dagger)
       =-a_0^\dagger a_1^\dagger .
$$
Here the subscripts on the creation operators label spin. The
two minus signs cancel. Each ordered overlap with the four
inserted columns equals its norm by [BareSlot](MagneticSource/BareSlot.lean).
For the two profiles in $[0,1]$ the empty reading is in $[0,1]$
and the marked reading is between zero and $(3n_N^4)^2$ times
the square of (5). If the marked reading is nonzero, its input
has dimension $6n_N^4-4$ and projects injectively into plus.
Indeed degree forces the dimension, and any occupied vector
perpendicular to plus would force a zero column after projection.
The [four missing directions](MagneticSource/BareSector.lean)
are therefore all plus. The vacuum overlap vanishes by degree.

Use now the collar and weight on each of the $6n_N^4$ lifted
plaquettes of [BareGauge](MagneticSource/BareGauge.lean). The
resulting two real densities are integrable and nonnegative.
Their pointwise product vanishes by [BareLaw](MagneticSource/BareLaw.lean).
For either density $f$ and every measurable intermediate gauge kernel
$w\ge0$ with $\int w(U,V)\,dV=1$, in the corresponding normalized
Haar measures,
$$
 \begin{aligned}
 \int dU\int dV\,|f(U)w(U,V)|&=\int |f(U)|\,dU,\\
 \int dV\int dU\,f(U)w(U,V)&=\int f(U)\,dU .
 \end{aligned}
$$
Iterating [BareBond](MagneticSource/BareBond.lean) gives
[terminal_original](MagneticSource/BareChain.lean) with the
same chain and multiplier $e^{-u_0^P}$ for both integrals.

On the two patches assume `Held` of [HeldLower](MagneticSource/HeldLower.lean).
In detail, require the connected stationary rows, the two normalized
short stencils from the common list, the four bounds of
[NormalTerms](MagneticSource/SeriesCaps.lean), the corresponding
vacuum word bound and both stationary exponents at least
$-C(1+x)n^4$. Require also the actual identities
[Marked.original](MagneticSource/MarkedHistory.lean) and
[Unmarked.original](MagneticSource/TwistDensity.lean) for each ordered
reading. The first is the limit of the compensated source word
for every paired choice of the four missing columns. Its terminal
weight is $(a_0^4 h^{-2})^2$.
On the delayed scales of §§2–3 this yields, with $\mu$ the
terminal Haar law and $\mathrm{center}$ the marked background of Native,
$$
 \begin{aligned}
 e^{-u_0^P}\mathcal Z_P(f,g)&\ge
 \mu(\mathrm{patch}(\mathrm{center},n^{-4}))
 e^{-C(1+x)n^4}\,a_0^8 h^{-4}(c/n)^{6n^4-4}/64>0,\\
 e^{-u_0^P}\mathcal Z_P&\ge
 \mu(\mathrm{patch}(1,n^{-2}))
 e^{-C(1+x)n^4}(2n(1+\mathrm{freeCost}))^{-6n^4}/2>0 .
 \end{aligned}                                                     \tag{6}
$$
Here $c$ is the reduced bound of [Scalar §4](overlap_magnetic_scalar_dec28.md).
The first lower bound divided by a common upper bound on the
second integral gives a lower bound on the original quotient.

The integrals in (6) use the ordered occupation prescription.
Identifying them with the original Berezin coefficients requires
the fine magnetic sign gap on the gauge support and the ordered
Pfaffian comparison with these seams. The physical antiperiodic
calculation alone does not provide this identification. The
interacting identities and costs in `Held`, the common trajectory
and the continuum passage are separate obligations. No estimate
in (6) gives a numerical physical mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
