# Finite-range reading to any fixed algebraic accuracy

[Exact criterion](recovery.md) · [Measured estimates](measured.md) · [Replay](replay.md)

Take $B=\sigma A$ with the entire path array and actual wave as in
[the path calculation](recovery.md). The issue with a normalized
output is that its computation can be nonlocal even for a sparse $B$.
Here the fine filter and the coefficients acting on the physical
output both have a finite propagation radius. One uses the same
number of steps everywhere.

## 1. The finite theorem

Let $F$ be any contraction on the fine space. Write $Z=1-A^\dagger A$
and define
$$
 D_0=0,\qquad D_{j+1}=A^\dagger+ZF D_j,\qquad
 T_j=D_j A=(\sigma^{-1}D_j)B .
$$
For a row $f$, the output coefficient is $fD_j/\sigma$. The products
in this order matter. In general $F$ and $Z$ do not commute.

For $u$ on the output and any $z$ on the input, expand
$A^\dagger u+Zz=z+A^\dagger(u-Az)$. Then
$$
 \begin{aligned}
 \|A^\dagger u+Zz\|^2
 &=\|u\|^2+\|z\|^2-\|Az\|^2\\
 &\quad-\big(\|u-Az\|^2-\|A^\dagger(u-Az)\|^2\big).
 \end{aligned}
$$
The last parenthesis is nonnegative. Taking $z=FD_j u$ gives
$\|D_j\|^2\le j$ on **every** draw. There is no lower bound on any
nonzero singular value of $A$. This order of growth is necessary for
the output coefficient in this generality. In one dimension, at
$A=1/\sqrt j$ and $F=1$ the norm equals
$\sqrt j[1-(1-1/j)^j]$.

Suppose now the draw satisfies
$$
       \|Fv\|^2-\|AFv\|^2\le r^2\|v\|^2,\qquad 0<r<1.              \tag{1}
$$
The recurrence gives $(1-r^2)\|D_j\|^2\le1$. Since $0\le Z\le1$,
$\|Zv\|^2\le\|v\|^2-\|Av\|^2$, and hence $\|ZF\|\le r$.
For $E=\mathbf1_{[0,h^2]}(H)$ suppose (1) of
[Recovery](recovery.md) holds and $\|(1-E)F\|\le s$. Comparing
the squared norms at $Fv$ and $EFv$ before and after application
of $A$ gives (1) for $r^2\ge c^2+4s$.
This comparison allows a filter that does not commute with $H$.

For $E_0=\mathbf1_{[0,h^2/4]}(H)$ let $\|(1-F)E_0\|\le\delta$.
The residual is exactly
$$
 x-T_{j+1}x=ZF(x-T_jx)+Z(x-Fx).
$$
Iterate it on $x=E_0x$ to obtain
$$
  \|(1-T_j)E_0\|\le r^j+\delta/(1-r).                             \tag{2}
$$
The noise cost for additive error $e$ on the **original** output
is at most $\min(\sqrt j,1/\sqrt{1-r^2})\|e\|/\sigma$ on (1).
On failure retain $\sqrt j\|e\|/\sigma$.

The Lean proofs are [update](SharpLowRawStep.lean),
[iteration](SharpLowRawIterate.lean), [stop band](SharpLowRawBand.lean),
[error](SharpLowRawError.lean) and [physical factors](SharpLowRawPhysical.lean).
The rule is [Borel](SharpLowRawField.lean). Its
[frame law](SharpLowRawSymmetry.lean) follows from real polarization
of the norm, which transports the adjoint under additive isometries.
The rule need not preserve a row $gB$ exactly. Whenever that identity
is required one may evaluate the recorded row directly as $g$ on
the output, or use [the exact reconstruction](recovery.md) throughout.

If a nonzero path from the fine site to its output root travels a
distance at most $b$ in the common metric and $F$ has radius $d$,
the output coefficient operator at step $j+1$ has radius at most
$b+j(2b+d)$. The input pullback costs at most one additional $b$.
The proof works on pseudometric spaces, so spin and color slots
can be placed at the same site. It uses
[composition and adjoint support](SharpLowSupport.lean),
[polynomial evaluation](SharpLowRange.lean) and
[the actual path sums](SharpLowRawRange.lean).

## 2. A narrow polynomial transition

The rest of this note constructs the filter mathematically.
The Lean theorem accepts the contraction, range and spectral estimates
as hypotheses. Constants below are independent of the dimension.

Take $0<h<1/2$ and $x=\sin^2(\theta/2)$. On $0\le\theta\le\pi$
the pass and stop edges are $\alpha=2\arcsin(h/2)$,
$\beta=2\arcsin h$, with $\beta-\alpha\ge h$.
Use an even circular cutoff equal to one for
$|\theta|\le(\alpha+\beta)/2$ and zero elsewhere. Convolve with
the probability kernel proportional to
$$
 K(\theta)=\left|\frac1M\sum_{k=0}^{M-1} e^{ik\theta}\right|^{2p},
 \qquad M=\lceil 8\pi/h\rceil,\quad p\ge1 .
$$
This is a nonnegative even trigonometric polynomial of degree
$n=p(M-1)$. For $|\theta|\ge h/2$ in the principal interval the
average has modulus at most $\pi/(M|\theta|)\le1/4$.
For $|\theta|\le1/(M\sqrt p)$ its real part is at least
$1-1/(2p)$ by the cosine bound, so $K\ge1/4$ there.
The normalized tail is at most $4\pi M\sqrt p\,16^{-p}$.

The convolution is an even cosine sum with coefficients bounded in
modulus by two. Equivalently it is a real polynomial $P$ in $x$ of
degree at most $n$, with $0\le P\le1$ throughout $[0,1]$. Its error
from one on $[0,h^2/4]$ and from zero on $[h^2,1]$ is bounded by
the tail just computed. There is no requirement to resolve neighboring
levels anywhere in the transition.

## 3. Finite propagation for the original overlap

Use the [actual Wilson matrix and half-overlap](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean).
Let $H_W=\Gamma X$ and $S=\operatorname{sign} H_W$ on the admitted set.
The definitions give $D=(1+\Gamma S)/2$, $S^2=1$ and
$$
 H=D^\dagger D=\frac{2+\Gamma S+S\Gamma}{4}.
$$
Use the same coefficients $d_0=1$,
$d_{k+1}=(k+1/2)d_k/(k+1)$ as the original series. Replace $S$ by
$$
 S_\ell=\frac{H_W}{16}\sum_{k=0}^{\ell-1}d_k(1-H_W^2/256)^k,
 \qquad X_\ell=\frac{2+\Gamma S_\ell+S_\ell\Gamma}{4}.
$$

On all link configurations $\|H_W\|\le1+4(2+1)=13$ by unitarity of
each signed adjoint shift, the Clifford matrices and the defining
Wilson formula. The [Wilson frame](../mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonFrameU01.lean)
gives Hermiticity. For every eigenvalue $u\ne0$, the series in
$1-u^2/256$ has positive terms summing to $16/|u|$. The partial
polarity is bounded by one and vanishes at zero. Consequently
$0\le X_\ell\le1$ everywhere. Also $\Gamma X_\ell\Gamma=X_\ell$.
The construction respects every frame change intertwining the
real-coefficient expressions, including gauge transformations.
In the paired representation let $\tau(M)=C^{-1}M^T C$.
The original real signed shifts transpose to their inverses,
$\tau(\Gamma)=\Gamma$ and $\tau(\gamma_\mu)=-\gamma_\mu$
by the spin matrices. The signs cancel in the product with the
antisymmetric difference, so $\tau(X)=X$. Reversal of products gives
$\tau(H_W)=\Gamma H_W\Gamma$ and the same conjugation law for
$S_\ell$. Consequently $\tau(X_\ell)=X_\ell$.

The [admitted slack estimate](../mass_gap_u01_admitted_spectral_20261228/ActualU1AdmittedPolarityU01.lean)
gives $\|1-H_W^2/256\|\le1023/1024$. With $d_k\le1$ this implies
$$
       \|X_\ell-H\|\le512(1023/1024)^\ell .
$$
$X_\ell$ has position radius at most $2\ell-1$ in fine bonds.

For self-adjoint contractions $C,D'$ let
$V_k=T_k(C)-T_k(D')$ for the first Chebyshev polynomials.
Then $V_0=0$, $V_1=C-D'$ and
$$
 V_{k+1}=2CV_k-V_{k-1}+2(C-D')T_k(D').
$$
Solve this left recurrence with second Chebyshev polynomials $U_j(C)$,
whose norm is bounded by $j+1$ by the sine formula including its
endpoint limits. The initial term costs $k\|C-D'\|$, and the
forcing costs at most $2\sum_{i=1}^{k-1}(k-i)\|C-D'\|$.
Thus $\|V_k\|\le k^2\|C-D'\|$. Applying this to
$1-2X_\ell,1-2H$ and the cosine coefficients above gives
$$
      \|P(X_\ell)-P(H)\|\le 4\sum_{k=1}^n k^2\,\|X_\ell-H\| .
$$
This is valid without simultaneous diagonalization.

## 4. Physical choice of the parameters

Take $h=a^{1-1/512}$ and a desired exponent $A_0>0$. Choose $p$ a
sufficiently large multiple of $\log(1/a)$ rounded up. The kernel tail
is then at most $a^{A_0+1}$. Since $n=O(h^{-1}\log(1/a))$, a sufficiently
large multiple of $\log(1/a)$ for $\ell$ also makes the last operator
error at most $a^{A_0+1}$. Thus $F=P(X_\ell)$ is a contraction on
every draw and has both errors at most $2a^{A_0+1}$ on admitted links.

On the common event of [Angle (5)](../overlap_adjoint_20261205/MovingObserver/angle.md)
the loss $c^2$ tends to zero. Take $r=1/2$ eventually. Choose $j$
a sufficiently large multiple of $\log(1/a)$ for (2) to be at most
$a^{A_0}$. The filter has radius at most $n(2\ell-1)$ and the paths
on the terminal plateau have radius $O_{J,L}(R)$ by the
[displacement bound](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md).
Here $R\le y^\gamma$ is at most a fixed power of $\log(1/a)$.
The physical radius of the pullback is
$$
 O_{A_0,J,L}\left(aR\log(1/a)+a^{1/512}\log^3(1/a)\right)=o(1).
$$
This is a support bound for the matrix acting on the given record.
It does not assert that recomputing the entire random history after
a distant link change leaves that record unchanged. All cutoffs,
coefficients and step counts above can be chosen before sampling.
