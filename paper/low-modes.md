# How many small singular values can the gluino have?

[Wilson gap](regulator.md) · [An exact zero](flat-modes.md) · [Gauge integral](large-fields.md) · [The two actions](gauge-weights.md)

Use the massless overlap matrix $D$ of [Step 2](../formal/overlay/Paper/Step02.lean)
on $N^4$ sites with four spin components and three adjoint colors.
The gauge field lives on the fine lattice with $(2N)^4$ sites. For
each positive fine plaquette $p$ let $r_p=\|1-U_p\|$ in the defining
representation of SU(2). Suppose $r_p\le1/1000$ everywhere.

For $s\ge0$ count singular values with multiplicity. At each such
gauge field,

$$
\boxed{
\frac{\#\{\text{singular values of }D\text{ at most }s\}}{12N^4}
\le
72\left(15s^2+\frac1{N^2}
      +240\sqrt{\frac1{N^4}\sum_{p\ {\rm positive\ fine\ faces}}r_p^2}
\right)^2 .}
$$

This includes [exact zeros](flat-modes.md). Its curvature term uses the average
of the squared distances over the lattice. A bound by the maximum
would leave a fixed error for the smooth cutoff. The
[measured inverse](valence.md) gives a use of the count at a mass
that tends to zero. Both gauge laws give the same limit for this test.

## Keep the plaquette error where it occurs

Let $T_i$ be the signed two-link shift on gluinos, $i=0,1,2,3$.
Write $l_i=1-(T_i+T_i^\dagger)/2$ and $W=\sum_{i\ {\rm axes}}l_i$,
the positive covariant Laplacian in the Wilson operator. For the
Hermitian Wilson kernel $H_W$ use the [exact square](regulator.md#3-the-lower-bound-without-a-square-root-loss).
Remove its manifestly positive terms and put

$$
E=H_W^2-1-\sum_{i<j\ {\rm axis\ pairs}}
  (1-T_i)^\dagger l_j(1-T_i),\qquad
\rho(x)=\sum_{y\ {\rm matter\ sites}}\|E(x,y)\| .
$$

The norm is the operator norm on spin and color. We also write
$\rho$ for multiplication by these numbers. Since $E$ is Hermitian,
$2\|v(x)\|\|v(y)\|\le\|v(x)\|^2+\|v(y)\|^2$ gives

$$
-\rho\le E\le\rho,\qquad H_W^2\ge1-\rho .
$$

For a positively oriented matter square at $x$ in directions $i<j$,
let $a_{ij}(x)$ be the norm of its adjoint holonomy minus one.
The two paths differ by four elementary swaps. The seam signs cancel.
For the four fine faces $p$ tiling this square, the triangle and
Cauchy inequalities give

$$
a_{ij}(x)\le2\sum_{p\ {\rm in\ the\ square}}r_p\le1/125,\qquad
a_{ij}(x)^2\le16\sum_{p\ {\rm in\ the\ square}}r_p^2 .
$$

The tiles for a fixed orientation and different matter sites have no
fine face in common. A commutator of two signed shifts, forward or
backward, has one possible nonzero block per row. Its row norm is a
translate of $a_{ij}$. Multiplication by another shift on either side
permutes the rows or columns and applies unitary matrices. These
facts also hold at $N=1$.

In the two errors from commuting $1-T_i$ through $l_j$, each
coefficient $1/2$ is multiplied by a sum of absolute coefficients
at most two from $1-T_i$ and one from the commutator. Each of the
twelve mixed commutators and six spin commutators costs one more.
Thus the row sum of $E$ is bounded by a sum of translates with total
absolute coefficient at most $2\cdot6+12+6=30$. Taking its maximum
and its Euclidean norm separately gives

$$
\begin{aligned}
0\le\rho&\le30/125<1/2,\\
\left(\sum_{x\ {\rm matter\ sites}}\rho(x)^2\right)^{1/2}
&\le30\left(\sum_{\substack{x\ {\rm matter\ sites}\\i<j\ {\rm axis\ pairs}}}
 a_{ij}(x)^2\right)^{1/2}
\le120\left(\sum_{p\ {\rm positive\ fine\ faces}}r_p^2\right)^{1/2}.
\end{aligned}
$$

## Compare the two positive operators

Write $A=|H_W|$ for the positive square root of $H_W^2$.
Then $A^2\ge1-\rho\ge(1-\rho)^2$. If $1-\rho-A$ had a
unit eigenvector $v$ with eigenvalue $u>0$, then

$$
0\ge\|(1-\rho)v\|^2-\|Av\|^2
=2u\langle v,Av\rangle+u^2>0 .
$$

Hence $1-\rho\le A\le13$. The last bound is the Wilson norm bound.
The unitary $2D-1=\gamma_5\operatorname{sign}H_W$ gives

$$
D+D^\dagger=2DD^\dagger=2D^\dagger D,\qquad
(2D-1)A=\gamma_5 H_W,\qquad
W=1+DA+AD^\dagger-A .
$$

Expand the following three squares in their displayed order.

$$
\begin{aligned}
15D^\dagger D+2\rho-W
={}&D(14-A-2\rho)D^\dagger\\
 &+(1-D)(A-1+\rho)(1-D^\dagger)\\
 &+(1+D)\rho(1+D^\dagger)\ge0 .
\end{aligned}
$$

All three middle factors are positive semidefinite. In particular
$A$ need not commute with $\rho$.

## A uniform heat bound

Set $L=W+N^{-2}1$. For a spin and color component at a site, indexed
by $i$, the diagonal of $e^{-uL}$ for $u>0$ satisfies

$$
0\le(e^{-uL})_{ii}
\le e^{-u/N^2}
\left[\frac1N\sum_{\substack{0\le k<N\\\rm periodic\ momenta}}
 e^{-u(1-\cos(2\pi k/N))}\right]^4 .
$$

Indeed expand the exponential of the sum of the eight shifts with
coefficient $u/2$ after taking out $e^{-4u}$. Each returning path
has a unitary transport, hence a diagonal entry of modulus at most
one. Replacing these entries by one gives the scalar periodic walk.
Its Fourier vectors have entries of modulus $N^{-2}$ and give the
displayed product. The estimate includes paths winding round any seam.

For $0\le k\le N/2$, $1-\cos(2\pi k/N)\ge8k^2/N^2$.
Pair the two signs and bound the decreasing Gaussian sum by its
integral. The bracket is at most

$$
\frac1N+\frac2N\int_0^\infty e^{-8u y^2/N^2}\,dy
=\frac1N+\sqrt{\frac\pi{8u}} .
$$

With $z=\sqrt u/N$, Cauchy and $\pi<4$ give
$(z+\sqrt{\pi/8})^4\le(1+z^2)^2(3/2)^2$.
Since $(1+w)/2\le e^{(w-1)/2}$ for $w\ge0$, one has
$(1+w)^2 e^{-w}\le4/e$. Thus

$$
(e^{-uL})_{ii}\le\frac9{e\,u^2}.
$$

For $t>0$ let $\mathbf1_{L<4t}$ denote the projection on the
eigenspaces of $L$ below $4t$. For each eigenvalue $\lambda>0$,

$$
\frac{\mathbf1_{\lambda<4t}}{\lambda}
\le e\int_{1/(4t)}^\infty e^{-u\lambda}\,du .
$$

Apply this to the diagonal decomposition and integrate the heat bound.

$$
(L^{-1}\mathbf1_{L<4t})_{ii}\le36t .
$$

## Count the modes without a volume factor

Let $P$ project onto the eigenspaces of $D^\dagger D$ at eigenvalues
at most $s^2$. On its range the preceding inequalities give
$\langle v,Lv\rangle\le\langle v,Vv\rangle$, where $V$ is diagonal
in site, spin and color with values

$$
V_i=15s^2+N^{-2}+2\rho(x)
$$

at site $x$. Choose an orthonormal basis $f_\alpha$ of
$L^{1/2}\operatorname{ran}P$. Its size $k$ equals the rank of $P$
because $L$ is strictly positive. Take $v=L^{-1/2}f_\alpha$ and add
over the basis. With $\mathbf1_{V>t}$ the projection on components
with $V_i>t$,

$$
k\le\int_0^\infty
 \sum_{\alpha\ {\rm basis\ vectors}}
 \|\mathbf1_{V>t}L^{-1/2}f_\alpha\|^2\,dt .
$$

Split the vector inside the norm at the spectral value $4t$ of $L$.
For the high part drop $\mathbf1_{V>t}$ and use
$\int_0^\infty\mathbf1_{\lambda\ge4t}\,dt/\lambda=1/4$.
This part integrates to at most $k/4$. For the low part complete
the basis to the whole space. Summing the squared row norms gives

$$
\begin{aligned}
\int_0^\infty \sum_{\alpha\ {\rm basis\ vectors}}
 \|\mathbf1_{V>t}L^{-1/2}\mathbf1_{L<4t} f_\alpha\|^2\,dt
&\le\sum_{i\ {\rm components}}\int_0^{V_i}
 (L^{-1}\mathbf1_{L<4t})_{ii}\,dt\\
&\le18\sum_{i\ {\rm components}}V_i^2 .
\end{aligned}
$$

Using $\|a+b\|^2\le2\|a\|^2+2\|b\|^2$ yields
$k\le k/2+36\sum_{i\ {\rm components}}V_i^2$.
Each site occurs twelve times. Divide by $12N^4$, apply the
triangle inequality to the Euclidean norm of $15s^2+N^{-2}+2\rho$
over sites and insert the bound on $\rho$. This gives the box.

## The sharp and smooth laws

On the sharp support suppose $0<t\le1/1000$ and $r_p\le t$.
The row estimate gives $\rho(x)\le30\cdot8t=240t$. The fraction of
singular values at most $s$ is therefore bounded pointwise by

$$
72(15s^2+N^{-2}+480t)^2 .
$$

For the smooth law use $\beta=4/g^2$ and the positive massless
vacuum. Under the [cutoff and coupling hypotheses](large-fields.md)
of the finite integral bound,

$$
\frac1{N^4}\mathbb E_{\beta,c}
  \sum_{p\ {\rm positive\ fine\ faces}}r_p^2
\le g^2\left[1232\log2+\frac{14\log2+12\log(1/g)}{N^4}\right].
$$

Apply Cauchy to the expectation of the square root in the box.
The expected fraction is bounded by

$$
72\left(15s^2+N^{-2}+
240g\sqrt{1232\log2+\frac{14\log2+12\log(1/g)}{N^4}}\right)^2 .
$$

Consequently on either sequence with $N\to\infty$ and respectively
$t\to0$ or $g\to0$, the expected fraction below any threshold
$s\to0$ tends to zero. The same conclusion holds for the expected
absolute index divided by $12N^4$. Only the zero modes contribute to
the index. Each contributes $1$ or $-1$.

## What is proved in Lean?

| Calculation | Source |
|---|---|
| Permute and rotate full spin-color blocks | [BlockRows](../formal/overlay/Paper/BlockRows.lean) |
| Compute the six errors of size five | [WilsonRemainder](../formal/overlay/Paper/WilsonRemainder.lean) |
| Bound the Wilson square by a diagonal potential | [LocalWilson](../formal/overlay/Paper/LocalWilson.lean) |
| Compare with the overlap square | [WilsonComparison](../formal/overlay/Paper/WilsonComparison.lean) |
| Bound the periodic walk and restore the seam signs | [PeriodicHeat](../formal/overlay/Paper/PeriodicHeat.lean) and [HoppingHeat](../formal/overlay/Paper/HoppingHeat.lean) |
| Split the spectrum and normalize the low subspace | [HeatLayers](../formal/overlay/Paper/HeatLayers.lean) and [SingularCount](../formal/overlay/Paper/SingularCount.lean) |
| Insert the actual Laplacian and count fine faces | [LatticeCount](../formal/overlay/Paper/LatticeCount.lean) and [LowModes](../formal/overlay/Paper/LowModes.lean) |
| Truncate the inverse, bound its trace and verify invertibility | [Valence](../formal/overlay/Paper/Valence.lean) |

The last two files give **pointwise** bounds, including the two
cutoff hypotheses. The smooth expectation uses the separate
[written gauge-integral estimate](large-fields.md#a-single-plaquette-and-the-large-field-threshold).
The [common limit and the product of two propagators](valence.md)
are written arguments. [Exact finite examples](check_low_modes.py)
test a noncommuting field, signed walks and eight flat zero modes.
