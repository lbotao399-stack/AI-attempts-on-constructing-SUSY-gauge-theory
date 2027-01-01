# Inserting the free massless inverse in a trace

[Free inverse](FERMIGRID.md) · [Full sign series](RELATIVE.md) · [Verification](VERIFY.md)

Write $G=D_0^{-1}$ and $B=GG^\ast$. Call a matrix color preserving
if $A_{pq}=0$ whenever the adjoint colors of $p$ and $q$ differ.
The additional condition in [`Propagator.Free`](ChargeLimit/IdealColor.lean)
is commutation with $B$. The [Fourier column test](ChargeLimit/IdealBasis.lean)
verifies both conditions whenever a matrix acts on each Fourier
column by a pure spin matrix. This applies to the actual flat
[Hermitian Wilson operator, overlap and spin lifts](ChargeLimit/IdealFlat.lean).
The inverse $G$ preserves color.

## Covariance

Let $\|A\|_2$ denote the [Hilbert–Schmidt norm](ChargeLimit/IdealSquare.lean)
and $\|A\|$ the Euclidean operator norm. If $[B,X]=0$, then

$$
  \|A X G Y\|_2 \le \|A G\|_2 \|X\|\|Y\| .
$$

The [proof](ChargeLimit/IdealCovariance.lean) replaces $G$ by
$B^{1/2}$ inside the Hilbert–Schmidt norm, using the equality of
the two right covariances. Now $X$ commutes with $B^{1/2}$ by
continuous functional calculus. The usual [ideal
inequalities](ChargeLimit/IdealProduct.lean) finish the proof.
The lemma holds for arbitrary finite square matrices. It uses
neither a bound on $\|G\|$ nor invertibility.

## Trace and row bounds

For the massless overlap, selecting a [single row](ChargeLimit/IdealEntry.lean)
and using the [uniform estimate](FERMIGRID.md) gives
$|(X G Y)_{pq}|\le24\|X\|\|Y\|$.
For any perturbations $E,F$, the [three estimates](ChargeLimit/IdealLight.lean)
are

$$
\begin{aligned}
 \|E G\|_2^2
 &\le 24^2 \sum_p \Big(\sum_q |E_{pq}|\Big)^2 ,\\
 |\mathrm{Tr}(E X G Y)|
 &\le 24 \|X\|\|Y\| \sum_{p,q\,:\,c(p)=c(q)} |E_{pq}| ,\\
 |\mathrm{Tr}(E F X G Y)|
 &\le \|E\|_2\,\|F G\|_2\,\|X\|\|Y\| .
\end{aligned}
$$

Here $X$ is free in the sense above, and the middle estimate
requires $Y$ to preserve color. The first follows by the
[row triangle inequality](ChargeLimit/IdealRow.lean), the second
uses exact zeros of the test matrix, and the third is a
[Cauchy–Schwarz bound](ChargeLimit/IdealCauchy.lean).
In particular a color off-diagonal first variation contributes
exactly zero to the single-insertion trace.
