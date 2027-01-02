# The lifted fermion on the complete compact support

## Coercivity without a physical inverse

In the [first block](block.md) the exponent on the original fields
changes by $\lambda^TC P\lambda/2$ with $P=Q^TQ$ of rank $4dV/81$.
Put $L=D_m+P$ and $G=L^{-1}$ when it exists. Work with $d>0$.
For $d=0$ these are empty matrices with unit Pfaffian.

In the centered frames the common transport to the corner cancels
on each internal edge. To compare that edge to an ordinary difference,
commute its step past the higher axes of the path from the center.
There are at most $3,2,1,0$ adjacent switches on the four respective
axes because the coordinate offsets are in $\{-1,0,1\}$. Opposite steps
on the same axis cancel exactly. Each switch costs $1/60$ and each head
occurs at most once per axis. Thus the direct-sum edge error is at most
$\sqrt{14}/60<1/16$ in norm. In these frames $P$ projects onto cell
constants. The three-site free-end path Laplacian has eigenvectors
$(1,1,1),(1,0,-1),(1,-2,1)$ with eigenvalues $0,1,3$. Tensor addition
and the nonnegative remaining edges give, for unit $v$ and
$W=\sum_{\substack{1\le\mu\le4\\\mathrm{axes}}} A_\mu$,

$$
 \sqrt{2\langle W\rangle_v}\ge\sqrt{1-\|Qv\|^2}-1/16,\qquad
 \langle W\rangle_v\ge\tfrac12(15/16)^2-\tfrac12\|Qv\|^2 .
$$

For the second inequality square only when the first right side is
positive. Otherwise the second right side is nonpositive.

Use $S=|H_W|$ and the rational lower endpoint $b=7071/10000$.
Then $(S-b)(7-S)\ge0$. Since $X=(2D-1)S$,
$\|D^*v\|=\|Dv\|$, and $2xy\le(7+b)x^2+y^2/(7+b)$,

$$
\begin{aligned}
 \langle W\rangle_v
 &=1-\langle S\rangle_v+2\operatorname{Re}\langle D^*v,Sv\rangle\\
 &\le1-\langle S\rangle_v+(7+b)\|Dv\|^2+
                         \frac{\langle S^2\rangle_v}{7+b}\\
 &\le1-\frac{7b}{7+b}+(7+b)\|Dv\|^2,\\
 \|Dv\|^2+\|Qv\|^2
 &\ge\frac{(15/16)^2/2-1+7b/(7+b)}{7+b}
   =\frac{2014429375}{190078049312}>\frac1{95}.
\end{aligned}
$$

The real part of $D_m$ is $D^*D+m(1-D^*D)$. Hence for all $m\ge0$
the real part of $L$ and of $L^*$ is at least $c=1/95$, and both
inverse norms are at most $95$. This also proves coercivity of the
compression of $D_m$ to $\ker Q$. For the old corner paths the strip
cost is $\sqrt{56}/60<1/8$. Substituting $7/8$ for $15/16$ already
gives $154379375/47519512328>1/308$ in place of the earlier $1/30000$.
The path change and the improvement of the spectral inequality are
independent. No exceptional region is used for this inverse.

## Resolvents and separated sets

Use $0\le m\le1$, or replace the exponent below by its quotient by
$1+M$ on $0\le m\le M$ with $M>1$ and the $D$-variation cost by
$1+M$ times that cost. Put $\alpha=1/200000$. Conjugate by
$\exp(\alpha\phi)$ for any real 1-Lipschitz function of graph distance,
placing coarse indices at their roots. This changes $H_W$ by at most
$8(e^\alpha-1)$. On the two circles of radius $7/2$ about $\pm4$,
$R(z)=(z-H_W)^{-1}$ has norm at most five by the spectral endpoints,
and the conjugated resolvent at most six by the inverse identity.
The sign is the difference of the Riesz projections. The factor $1/2$
in $D$ thus gives

$$
 \|\Delta D\|\le(7/2)\cdot30\cdot8(e^\alpha-1),\qquad
 \|\Delta P\|\le e^{16\alpha}-1,\qquad
 \|\Delta L\|<c/2 .
$$

Here $\Delta$ is the change on conjugating. For $P$ use its unit row
and column sums of block norms and length at most sixteen. The last
inequality follows from $e^x\le(1-x)^{-1}$ for $0\le x<1$. Thus
$G_t=((1-t)1+tL)^{-1}$, $0\le t\le1$, has weighted norm at most $2/c$,
including $G_1=G$. Transposition or taking adjoints uses the opposite
weight. For a kernel $K$ of weighted bound $B$ and finite sets $X,Y$,

$$
 \|1_X K1_Y\|_{\rm HS}
 \le B\sqrt{4d\min(|X|,|Y|)}\,e^{-\alpha\,{\rm dist}(X,Y)} .
$$

Use distance from $Y$ and the compression rank. The operator bound
omits the square root. A product of two such Hilbert–Schmidt factors
has trace norm at most the product of their bounds. For comparison
on distinct fields use
$R-R'=R(H_W-H_W')R'$ and $G_t-G_t'=tG_t(L'-L)G_t'$.
Only changed links and paths through them enter the middle factors,
with the same contour formula for $D-D'$. This argument requires
neither a path in the collar nor a change of topological class.

## One radius for all nonlinear responses

Use a real orthonormal Lie frame $T_i$ for the invariant kinetic form.
Let $A=1+\sum_{\substack{1\le i\le d\\\mathrm{Lie\ frame}}}
\|\operatorname{ad}T_i\|$. On each link replace its adjoint matrix by
the exponential of the linear combination of $\operatorname{ad}T_i$
with complex coordinates $u_{ei}$ times that matrix on the right.
Use algebraic inverses and transposes. The extension is complex
orthogonal. This chart is for fermion kernels only.

Let $s=\alpha/2$. Charge each series term by its spin-color block norm
times $r^n e^{s\ell}$ for Taylor degree $n$ and a connected path network
of length $\ell$ joining both endpoints and all marks. Count traversals
with multiplicity. Use shortest paths on unmarked kernels. Sum these
charges in a row or column, taking the larger supremum $|K|$.
For $|K|_\bullet$ fix one link coordinate occurring in the term, sum
over **both** endpoints and take the supremum over that coordinate.
Count a term once per fixed coordinate. Joining paths gives

$$
 |KJ|\le|K|\,|J|,\qquad
 |KJ|_\bullet\le |K|_\bullet |J|+|K|\,|J|_\bullet .
$$

With $S_s=((1+e^{-s})/(1-e^{-s}))^4$, the unmarked bounds for $R,G_t$
are $R_*=6 S_s$, $G_*=(2/c)S_s$, by summing over shortest integer lifts.
If $16Ar\le1$, a length-$l\le16$ represented path costs at most
$e^{lAr}$ before the spatial weight and its change at most $3lAr$.
For the constant and marked norms together one may use

$$
 K_H=24A e^s,\quad K_P=81\cdot48A e^{16s},\quad
 Q_*=9e^{8s+8Ar}.
$$

The changes of $H_W,P$ cost at most $K_H r,K_P r$. There are eight
signed hops and at most two through one marked link. A mark of $P$
lies in one cell of $81^2$ paths of weight $1/81$. Both $Q,Q^T$
use at most 81 paths of weight $1/9$ in that cell. This proves the
bound $Q_*$ also when paths share several edges.

Choose

$$
 K_E=14 R_*^2 K_H+K_P,\qquad
 r=\min\{(16 A)^{-1},(2R_*K_H)^{-1},(2G_*K_E)^{-1}\}.
$$

For masses up to $M>1$ multiply the first term of $K_E$ by $1+M$.
The resolvent expansion in $R\Delta H_W$ has marked sum bounded by
$R_*^2 K_Hr\sum_{\substack{j\ge1\\\mathrm{resolvent\ series}}}
 j2^{1-j}=4R_*^2 K_Hr$. Here $\Delta$ now denotes Taylor increment.
Contour integration gives $|L(u)-L|,|L(u)-L|_\bullet\le K_Er$.
The inverse expansion gives simultaneously

$$
 |G_t(u)|\le2G_*,\qquad |G_t(u)|_\bullet\le4G_*^2 K_Er .
$$

For any nonempty derivative multi-index $\beta$ containing the anchor
use $\beta!r^{-|\beta|}$ times the marked bound. Each block has rank
at most $4d$, hence multiplying by $4d$ bounds the trace norm summed
over the two endpoints. Keeping half the exponent for conjugation
leaves the other half for decay in the shortest joining network.
This includes repeated derivatives, separated sets and all average
and inverse factors used below.

## Fine scalar with its constant

The full scalar is $3^{-n_c/2}\operatorname{Pf}(CL)$, with $L^TC=CL$.
Along $(1-t)1+tL$ spin conjugation makes the Pfaffian real and
coercivity makes it nonzero. It starts at one. Thus its log apart
from the prefactor is $\operatorname{Tr}\operatorname{Log}(L)/2$.
Remove only the value at the identity links in the logarithm and
retain it multiplicatively. For the remainder use the diagonal
spin-color trace of $\int_0^1 G_t(L-1)\,dt/2$ minus its flat counterpart.
This follows by differentiation. Its absolute cost per site is at most
$4dG_*(2+(1+7R_*)/2+e^{16s})$ for $m\le1$.
No heat factor or field-dependent scalar is discarded.

Write $E_j$ for the degree-$j$ term of $L(u)-L$ and $B_j=GE_j$.
The first four nonconstant terms are half the trace of

$$
 B_1,\quad B_2-B_1^2/2,\quad B_3-B_1B_2+B_1^3/3,\quad
 B_4-B_1B_3-B_2^2/2+B_1^2B_2-B_1^4/4 .
$$

Expand $\log(1+G(L(u)-L))$ using cyclic order only under the trace.
At a fixed link-coordinate anchor the $j$ choices of marked factor
cancel $1/j$. The entire marked sum is bounded by
$2d\sum_{\substack{j\ge1\\\mathrm{log\ series}}}(G_* K_E r)^j\le2d$.
Thus degrees at least five cost at most $2d\,\delta^5$ at radius
$\delta r$ for $0\le\delta\le1$. Counting every occurrence is allowed
at half radius since $n2^{-n}\le1$ for positive degree $n$.

## Joint Schur polynomial

Substitution $\lambda=\sqrt3 GQ^T\chi+\zeta$ cancels the mixed term
in the block. With left sources $\eta^T F\lambda$ the exact conditional
output before integration of the free links is

$$
\begin{aligned}
 &G_\beta\,3^{-n_c/2}\operatorname{Pf}(CL)
 \exp\{\chi^TA_c\chi/2+\eta^TF M\chi+\eta^TF H_s F^T\eta/2\},\\
 &A_c=3C_c(1-QGQ^T),\qquad M=\sqrt3 GQ^T,\qquad H_s=G C^{-1}.
\end{aligned}
$$

For $D_m v=0$ one has $v=GQ^TQv$. Consequently $Q/\sqrt3$ and
$M$ restrict to inverse maps between $\ker D_m$ and $\ker A_c$.
The centered ordered covariance is $-H_s$. There is no coarse inverse.

Put $U=2G_*$ and $U'=4G_*^2K_Er$. The full and anchored bounds from
the product inequalities are respectively

| Kernel | Full | Anchored |
|---|---:|---:|
| $A_c$ | $3(1+Q_*^2U)$ | $3Q_*^2(2U+U')$ |
| $M$ | $\sqrt3 UQ_*$ | $\sqrt3 Q_*(U+U')$ |
| $H_s$ | $U$ | $U'$ |

For fixed real links the joint skew matrix before applying $F$ has
operator norm at most $B=3(1+c^{-1})+2\sqrt3/c+c^{-1}$ by the block
triangle inequality. Compression bounds every specified coefficient
of degree $2k$ by $B^k$ times its row product. For $q$ specified tags
and the entire remaining coarse exterior algebra of radius $h$ the
bound before the scalar is

$$
 e^{n_c h^2\|A_c\|/2}
 (h\|M\|+\sqrt{\|H_s\|})^q\prod_{i=1}^q\|F_i\|_2 .
$$

Expand the means and noise subsets and use the projective norm of
[the full image](block.md). On the complex chart use the full table
bounds by the Schur test. Gauge-dependent rows are multiplied with their
own derivatives by the product rule, requiring analytic radii only
for tests on which that bound is asserted. Smooth rows still have the
finite coefficient formula. The argument proves the first integral.
A new inverse at a later step must meet its own hypotheses.
