# R176: an unavoidable UV price of raw smoothing and its rational subtraction

D06 Issue #300 / PR #303, Renko6626. Native independent derivation:
ChatGPT Astra, original sign/clipping lane; root verified and wrote the
packet. Exact original AP/P compact Wilson gauge weight and single adjoint
Wilson–Majorana field, parent `95064edbd321f109bf836107f42591346560d976`,
frozen D06 input `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Not a theorem bounding the physical sharp signed normalizer.

## 1. Raw one- to three-order smoothers overshoot sharp on every field

Use the true paired nonnegative $s_i=|\lambda_i(H)|$, $1\le i\le n=6V$,
one value per skew pair, including zeros. Define
$$
M_u=\prod_i\max(s_i,u),\qquad
G_{u,\ell}=\prod_i (s_i^{2\ell}+u^{2\ell})^{1/(2\ell)} .
$$
Write $Z_u^\sharp,Z_{u,\ell}$ for the two complete gauge integrals
and $Z>0$ for the *original signed* normalization. No partition
division is changed. On a torus with every period at least two and
$m\in[-1,1]$, Wilson hopping has zero same-site matrix block, so
$$
2\sum_i s_i^2=\operatorname{Tr}H^2=\|D\|_F^2
 \ge12V(m+4)^2\ge108V .
$$
The seam can change off-site entries, including at period 2, not
this on-site block. By the actual unitary stencil all $s_i\le L$
with a fixed universal $L$; $L=13$ follows by the triangle
inequality for the $m+4$ term and eight spin-projector hops.
For $0<u\le1$, if $k=\#\{i:s_i>u\}$, then
$54V\le k L^2+(6V-k)u^2\le kL^2+6V$, hence $k\ge48V/L^2$.

For every such $s_i>u$, the smooth/sharp multiplier is at least
$(1+(u/L)^{2\ell})^{1/(2\ell)}$. On all remaining values it is
at least one, including at zero. Consequently there is a fixed
$c_\ell>0$ such that
$$
 \frac{G_{u,\ell}}{M_u}\ge\exp(c_\ell Vu^{2\ell})
 \quad\text{on every original field},\qquad
 \frac{Z_{u,\ell}}{Z}\ge
 \exp(c_\ell Vu^{2\ell})\frac{Z_u^\sharp}{Z}.
$$
In the growing geometry $V\asymp N^4,u\asymp a\asymp N^{-1/2}$
this lower bound diverges for $\ell=1,2,3$, with $\ell=1$
paying at least $\exp(cN^3)$. It even holds relative to sharp,
without information about the negative Pfaffian sector. It is a
positive-normalizer obstruction for these *unsubtracted*
smoothers, not for sharp or every normalized covariance. It does not
replace the R171 $v\ll u$ resolved comparison or its $\ell=5$.

## 2. A positive rational counterterm leaves only a shell charge

For $s\ge0,u>0$ set
$$
 r(s)=\frac{u^{2\ell}s^{2\ell}}{(u^{2\ell}+s^{2\ell})^2}
 \in[0,1/4],\qquad
 F(r)=-\log\frac{1+\sqrt{1-4r}}2 .
$$
Then $2\ell\log(g_{u,\ell}(s)/\max(s,u))=F(r(s))$ exactly,
including $s=0,u$. To see this, take $x=(u/s)^{2\ell}$ for
$s>0$ and use
$(1+\sqrt{1-4x/(1+x)^2})/2=\max(1,x)/(1+x)$.
On this interval the positive Taylor series is
$$
 F(r)=\sum_{j\ge1}\frac{\binom{2j}{j}}{2j}r^j,
 \qquad F(1/4)=\log 2 .
$$
For $r<1/4$ differentiate using
$F'(r)=((1-4r)^{-1/2}-1)/(2r)$; extend by monotone
convergence and continuity at $1/4$.
For fixed integer $K\ge0$, subtract the first $K$ summands
from the full spectral logarithm of $G_{u,\ell}$:
$$
 G^{[K]}_{u,\ell}=G_{u,\ell}
 \exp\left[-\frac1{2\ell}\sum_i
       \sum_{j=1}^K \frac{\binom{2j}{j}}{2j}r(s_i)^j\right].
$$
This is positive and smooth even at $s_i=0$;
its logarithmic correction is a rational trace of $H^2$
with the original resolvent poles only. No analyticity statement
for the matrix operator's real-space kernel is assumed. The finite
polynomial in the rational variable is **not** a new ultralocal
gauge action or the physical normalization. The exact remainder obeys
$$
0\le \log(G^{[K]}_{u,\ell}/M_u)
 \le \frac{\log 2}{2\ell}\sum_i (4r(s_i))^{K+1}.
$$
Indeed each tail power $j\ge K+1$ factors out
$(4r)^{K+1}$ and is then bounded termwise by the Taylor
series at $1/4$. This error is symmetric on a log shell:
$4r(s)\le\min\{1,4(s/u)^{2\ell},4(u/s)^{2\ell}\}$ for $s>0$,
and vanishes at exact zero. A fixed ultraviolet band $s\ge s_* >0$
contributes at most $C_{\ell,K,s_*} V u^{2\ell(K+1)}=O(1)$
when $\ell(K+1)\ge4$ on the growing geometry.
Therefore, exactly with the original sharp weighting,
$$
1\le \frac{Z^{[K]}_{u,\ell}}{Z_u^\sharp}
 \le e^{O(1)}\,
 \mathbb E_{\sharp,u}\exp\left[
   \frac{\log2}{2\ell}\sum_{s_i<s_*}(4r(s_i))^{K+1}\right].
$$
The explicit remaining cost is an **exponential moment** of a
soft shell count, not an unweighted or expected rank. In particular
a first moment or a deterministic $O(V)$ count does not imply
the desired bound. Even a bounded ratio here would leave
$B_u=Z_u^\sharp/Z$ open; the signed denominator and tuned source
hierarchy have not been supplied.

## 3. Signed soft flow keeps the higher decay and the lower-order poles

The subtraction also improves the actual orientation derivative, not
just the vacuum weight. Use the scale v in place of u and let
`G=G^[K]_(v,ell)`, `r_v=P/G`. With `x=(s/v)^(2ell)` and
`r=x/(1+x)^2`, define the rational soft weight
```
 f_K(s) = 1 - s (d/ds) log g^[K](s)
        = 1/(1+x) + [(1-x)/(1+x)] sum_{j=1}^K binom(2j,j) r^j/2 .
```
The scalar factor of G is denoted g^[K]. At s=0 use f_K(0)=1.
The poles in the complex H plane lie only at
`H^(2ell)=-v^(2ell)`, possibly with higher order. There is no
singularity on the real axis, nor a pole newly approaching it as K
grows at fixed ell. This concerns the rational score, not the entire
exponential G's complex singularities or a cutoff-uniform real-space
decay estimate.

For s>v, put `y=log(s/v)`. Then `r=1/(4 cosh²(ell y))`.
The derivative of the remaining positive Taylor tail has the same
sign term by term, and its magnitude is at most `(4r)^K` times the
magnitude of the full derivative: differentiate the series in r
and factor out the common `(4r)^K`. The full derivative in y of
`F(r)/(2ell)` is `-1/(1+x)`. This proves
```
 0 <= f_K(s) <= (4r)^K/(1+x)
              <= 4^K (v/s)^(2ell(K+1)),   s>v.
```
Exactly `f_K(v)=1/2` and `f_K(v²/s)=1-f_K(s)` for $s>0$;
the latter follows by substituting 1/x in the explicit rational
formula. Thus 0<=f_K<=1 on the whole real spectrum, using |H|
as its argument; all even powers make this a rational function of
H². The exponent is that of the high-order raw regularizer with
order ell(K+1), **not** its narrower pole angle.

At invertible fields the exact same Pfaffian log derivative as R172
now yields
```
 G d r_v[J] = (1/2) Tr[(P H^(-1)) f_K(|H|) J].
```
As before `P H^{-1}` is the adjugate with the same fixed charge
matrix, including exact zeros. Trace-commutator and oriented
normalization are untouched. In particular on the literal E14
source of the companion note, the pair-count proof gives
```
 (G/M_u)|Y r_v| <= (C_{ell,K}/u)
             [ j_v + n(2v/u)^(2ell(K+1)) j_u ]
```
for `0<v≤u/4`, with unchanged j and signed Z; the
constant includes 4^K. This applies to any fixed truncation,
e.g. ell=1,K=4 (tenth-order high-band suppression while the rational
score has poles only at ±iv). This does not control the sharp
soft-shell exponential moment at a physical-radius v~a or the
original sign expectation. The absolute bound newly prices a
smoother, not a replacement of the two physical source contacts.
