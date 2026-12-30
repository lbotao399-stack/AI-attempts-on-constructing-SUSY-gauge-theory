# A uniform comparison on a cyclic magnetic plane

Set $m=N^2$, $h=2\pi/m$, $q=e^{-ih}$. The signed charged shifts at zero holonomy in each oriented matching plane are unitarily equivalent to the clock and cycle
$Ue_k=q^ke_k$, $Ve_k=e_{k+1\bmod m}$. This is the basis of PlaneWeyl.lean in the separate actual_odd_minimal_certificate supplier at commit 6fc2fe20e93474234d1b91a23522bdfebf76e6b1. In the matching application, the $N$th powers of both shifts are diagonal signed winding phases. Each diagonal entry is a minus sign from the AP seam times an $N$th root of unity. Raising those entries to the $N$th power gives one by evenness, as proved in [PeriodPower](PeriodPower.lean). Thus $U^m=V^m=I$. The scalar result below applies to every clock size $m\ge400$, independently of this identification.

For the one-plane Laplacian $L=2I-(U+U^*+V+V^*)/2$ the matrix acts by
$$
  (Lu)_k=(2-\cos(kh))u_k-(u_{k+1}+u_{k-1})/2 .
$$
[UniformHarper](UniformHarper.lean) proves that a normalized ground vector $g$ with eigenvalue $\mu$ exists and satisfies
$$
 \mu\ge0.49h,\qquad L\ge\mu I,\qquad
 L\ge1.46h I-0.97h\,gg^*.
$$
The last estimate controls the orthogonal complement of $g$. Combined with the Gaussian trial bound from ClockUpper.lean $\mu\le h/2-h^2/64$, this gives a simple lowest level and a spectral gap at least $0.96h+h^2/64$. The coefficient $0.97h$ in the displayed operator comparison measures the difference between two lower bounds.

## Two row comparisons

Here $0<h\le0.016$ by the prior bound $\pi<16/5$. Put $x=kh$ with $0\le k<m$ and write
$$
 v=1-\cos x,\qquad
 a=(1-\cos h)/h,\qquad b=\sin h/h,\qquad t=b\sin x,\qquad E=e^{-a\cos x}.
$$
Take the positive comparison $f(x)=\exp(-v/h)$. Its neighbor values are $f(x\pm h)=f(x)Ee^{\mp t}$, including the cyclic edge by periodicity. [HarperBounds](HarperBounds.lean) proves
$$
 0.4999h\le a\le0.501h,\quad 0.999\le b\le1,\quad
 0.99\le E\le1-a\cos x+0.13h^2 .
$$
For $|t|\le1$, the degree-three exponential remainder bound $5|t|^4/96$ on each sign gives
$$
 \cosh t\le1+t^2/2+5t^4/96,\qquad t(\sinh t-t)\ge0.
$$
Since $t^2\le 2v-v^2$ and $t^4\le4v^2$, one has $\cosh t\le1+v-0.29v^2$. Multiplying, using $1+v\le3$ and $\cos x(1+v)=1-v^2$, gives
$$
  2-\cos x-E\cosh t\ \ge\
  a-0.39h^2+(0.99\cdot0.29-a)v^2
  \ \ge\ 0.493h+0.27v^2 .
$$
In particular $Lf\ge0.49h f$ entrywise.

For the punctured plane put $F(x)=f(x)\sin(x/2)$ on $[0,2\pi]$. Its endpoints both vanish. At each interior sample its neighbor average divided by $F(x)$ equals
$$
 E\left(\cos(h/2)\cosh t-\sin(h/2)\cot(x/2)\sinh t\right).
$$
The sign of $t$ agrees with the sign of $\cos(x/2)$ there, and $\cot(x/2)\sin x=1+\cos x$. Thus the gain relative to the first comparison is at least $E\sin(h/2)b(2-v)\ge0.49h(2-v)$. Completing the square yields
$$
 \frac{(LF)_k}{F(kh)}
 \ \ge\ (0.493+0.98)h+0.27v^2-0.49hv
 \ \ge\ 1.46h
 \quad (k\ne0).
$$
The first and last interior rows use the exact zero values. The Lean argument multiplies through by the sine and has no cotangent singularity.

## From rows to the matrix gap

[HarperForm](HarperForm.lean) proves the weighted edge inequality
$$
 2\operatorname{Re}(\overline{u_j}u_i)
 \le f_j |u_i|^2/f_i+f_i |u_j|^2/f_j.
$$
For positive weights this is a square. At a zero weight the corresponding test entry must vanish and its quotient is defined to be zero. Sum over oriented edges $j=i+1$ and shift the second term back one step. A neighbor-average bound $(f_{i+1}+f_{i-1})/2\le(2-\cos(ih)-c) f_i$ at positive entries gives $u^*Lu\ge c\,u^*u$. [HarperClock](HarperClock.lean) applies this once on all vectors and once on the coordinate hyperplane $u_0=0$, checking the two wraps.

[SpectralCut](SpectralCut.lean) resolves the Hermitian matrix in an orthonormal eigenbasis. If the lowest and any other basis eigenvalue were both below $1.46h$, some nonzero linear combination of those two eigenvectors would vanish at coordinate zero and violate the punctured bound. This gives the claimed operator comparison, including multiplicities. The resulting projection can be used directly with the two-plane spin estimate.

## Replay

Run **python3 -I -B harper.py** for independent rational checks of the constants. The Lean proofs establish the bounds without reading that checker. The dependencies are HarperBounds from FormConstants, HarperForm and SpectralCut from PlaneWeyl, HarperClock from HarperBounds and HarperForm, and UniformHarper from HarperClock and SpectralCut. The public theorems are **Harper.uniform_harper** and **Harper.matching_plane** under Actual1655.EvenFlux.
