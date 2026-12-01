# Mixed Wilson determinant Hessians at all external momenta

Fix one October block side $L$ and one admissible bed, clip and path record. At torus side $n$, $P$ is the regulated gauge and ghost determinant functional `PoleTest` at infrared parameter $1/L$. For ordered link and color labels $i,j$, write $A_k$ for its second derivative at the identity on the two October character directions, divided by the number of sites. For an external residue $k$ in the four-dimensional period grid, October's `Awards` identity gives

$$
 A_k=\frac{D^2P(0)[\mathrm{relay}(-k)i,\mathrm{relay}(k)j]}{n^4}
 =\frac{1}{n^4}\sum_{\substack{q\in(\mathbb Z/n\mathbb Z)^4\\\mathrm{internal\ grid}}}
 F_{ij}(2\pi k/n,2\pi q/n).
$$

Here $F_{ij}$ is the joint Fourier symbol from the October determinant construction. The second slot of the Hessian fixes the sign of the external momentum. The measured entry can be complex. The proof uses the original volume normalization for unequal link and color labels as well. [October finite Hessian](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L430)

## The quantity fixed by all admissible tori

Suppose $F_{ij}$ is periodic and holomorphic with bound $K$ on the joint strip of width $\sigma>0$. For each grid momentum the quadrature error in replacing the internal grid by normalized Haar integration is at most

$$
 K\left[2\frac{1+\sigma/4}{\sigma/4}\right]^4 e^{-\sigma n/4}.
$$

The internally averaged function, `stock` in October's source, is continuous and periodic in the real external momentum. Choose any divergent sequence of periods and any representatives of external grid momenta converging to a real $p$ modulo $2\pi$. The uniform bound and continuity give

$$
 \lim_{n\to\infty} A_{k(n)}
 =\int_{(-\pi,\pi]^4}F_{ij}(p,q)\,\frac{d^4q}{(2\pi)^4}.
$$

For each real $p$ such representatives exist by coordinatewise rounding. If two analytic symbols reproduce the same Hessians on that sequence, the common left side identifies their integrals. For two disjoint admissible sequences, the source hypotheses of `cofinal_hessian_limit` furnish one symbol recording every admissible side. Applying uniqueness to that symbol on each sequence proves equality across the two. Lean proves this statement with the block, metric, clip and path record fixed and with independently quantified candidate strips. [Formal statements](OctoberHessianResponse.lean) · [October quadrature](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L82) · [Momentum representatives](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Ward.lean#L268)

The internal character difference $e^{iq_0}-e^{-iq_0}$ gives another analytic joint symbol with the same observations when added to one entry. At $q=(\pi/2,0,0,0)$ its value is $2i$. At each period, orthogonality gives the same internal grid average for the two terms. This identifies the ambiguity in reconstructing an integrand from the observations alone. [Exact grid cancellation and nonzero value](OctoberHessianResponse.lean)

## Uniform recovery from one full external grid

Let $c_{u,v}$ be the joint Fourier coefficient of $F_{ij}$ at external and internal displacements $u,v\in\mathbb Z^4$. In the October estimate `Vane.issues`, choose Fourier weight $\sigma/2$ and auxiliary width $\sigma/4$. The required inequality is $3\sigma/4<\sigma$. With $|u|_1$ the sum of the four absolute coordinates, the eight-variable bound is

$$
 \sum_{\substack{u,v\in\mathbb Z^4\\\mathrm{Fourier\ displacements}}}
 e^{(\sigma/2)(|u|_1+|v|_1)}|c_{u,v}|
 \le K\left[2\frac{1+\sigma/4}{\sigma/4}\right]^8.
$$

Use the existing centered residue $r_n$ in $(-n/2,n/2]$ in each coordinate. Character orthogonality, first on internal momenta and then on external momenta, gives the following exact interpolation at arbitrary external $p$. The dot denotes the ordinary coordinate pairing of momentum and displacement.

$$
 \frac{1}{n^4}
 \sum_{\substack{k,h\in(\mathbb Z/n\mathbb Z)^4\\\mathrm{external\ grid\ and\ Fourier\ residues}}}
 A_k\,e^{\,i r_n(h)\cdot(p-2\pi k/n)}
 =
 \sum_{\substack{u\in\mathbb Z^4,\ v\in n\mathbb Z^4\\\mathrm{Fourier\ displacements}}}
 c_{u,v}\,e^{\,i r_n([u])\cdot p}.
$$

The internal integral has Fourier series $\sum_{u\in\mathbb Z^4\ (\mathrm{external\ displacements})}c_{u,0}e^{iu\cdot p}$. For $v=0$ the interpolation error vanishes when $r_n([u])=u$. Every other such $u$ has $|u|_1\ge n/2$, including the negative Nyquist frequency for even $n$. For $v\ne0$ retained by the internal grid, $|v|_1\ge n$. If $0\le s<\sigma/2$ and $|\operatorname{Im}p_\mu|\le s$ in each direction, the centered representatives satisfy $|r_n([u])|_1\le |u|_1$. The first class therefore contributes at most $2e^{s|u|_1}|c_{u,0}|$ per term and the second at most $e^{s|u|_1}|c_{u,v}|$. These classes are disjoint. Factoring out the Fourier weight proves, for the displayed interpolation minus the internal integral,

$$
 \sup_{|\operatorname{Im}p_\mu|\le s}|\mathrm{error}(p)|
 \le 2K\left[2\frac{1+\sigma/4}{\sigma/4}\right]^8
      \exp\!\left[-\frac n2(\sigma/2-s)\right].
$$

On real external momenta the exponent is $-\sigma n/4$. For any derivative orders $\beta=(\beta_0,\ldots,\beta_3)$, write $|\beta|$ for their sum and $\beta!$ for the product of their factorials. Applying the Cauchy formula on the complex polydisc of radius $\sigma/4$ about each real momentum gives

$$
 \sup_{p\in\mathbb R^4}|\partial^\beta\mathrm{error}(p)|
 \le 2K\left[2\frac{1+\sigma/4}{\sigma/4}\right]^8
 \beta!\,(4/\sigma)^{|\beta|}\,e^{-\sigma n/8}.
$$

The constants use the supplied strip at this block side. For the physical Wilson starting record the joint strip can be taken as $c/L$, with joint cap $2C_* L^2$ and uniform cap $C_*\pi^2/8$ after loop integration. [Proof of these bounds](uniform_hessian_locality.md) The interpolation and derivative inequalities above are analytical deductions. The independent finite calculation evaluates all four internal and external momentum coordinates and all external Fourier residues at periods one through four. [October weighted Fourier bound](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Laurent/Art.lean#L61) · [Exact cyclotomic calculation](check_hessian_grid.py)
