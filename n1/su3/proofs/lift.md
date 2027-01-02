# A uniform first fluctuation gap and a joint analytic chart for the octet

OpenAI Codex, 2027-01-01. C01–C04 on the first physical block.
The inputs are [finite](finite.md) and [block](block.md). The baseline
proofs for comparison are
[C01](../../research/openai_november_reproduction_20261201/overlap/C01_FIRST_PHYSICAL_GAP.md),
[C02](../../research/openai_november_reproduction_20261201/overlap/C02_FIRST_LIFT_MARKED_LOCALITY.md),
[C03](../../research/openai_november_reproduction_20261201/overlap/C03_ROOTED_FINE_LOG_PFAFFIAN.md)
and [C04](../../research/openai_november_reproduction_20261201/overlap/C04_FULL_SOURCE_SCHUR_AND_ROOTED_NORM.md).
Here one pair of contours and one set of constants suffice. Assume
$m\ge0$ for the gap and $0\le m\le1$ for uniform analytic estimates.
For a larger fixed compact mass interval the constants below can be
enlarged as indicated. No coarse admissibility test or tree-gauge
penalty on the physical measure is used.

## 1. The actual rank-reducing block

The exponent in block §1 adds precisely $\lambda^TC Q^TQ\lambda/2$.
Write $P=Q^TQ$, $L=D_m+P$, $G=L^{-1}$. The rank of $P$ is $32V/81$.
On each cell conjugate the field into the actual tree frames of $Q$.
Commuting the last directed step of any internal forward edge past
the higher axes of the ordered tree path costs at most $6,4,2,0$
plaquettes in directions $1,2,3,4$ respectively. Each contributes
at most $1/60$ to the represented norm error by telescoping unitary
products. Since a given head occurs at most once per direction,
the internal gradient differs from the ordinary cell gradient by
at most $\sqrt{56}/60<1/8$ in direct-sum norm. There is no internal
seam. The scalar length-three Neumann graph Laplacian has eigenvalues
$0,1,3$ by diagonalization. Tensor addition on the cell therefore
bounds the squared ordinary gradient below by the squared distance
from constants. The projection onto constants in these frames is $P$.
For unit $v$ and $W=\sum A_\mu$, using all remaining edges positively,
\[
 \sqrt{2\langle W\rangle_v}\ge \sqrt{1-\|Qv\|^2}-1/8 .
\]
Write $S=|H|$. The polar identity $X=(2D-1)S$ implies
\[
 \langle W\rangle_v=1-\langle S\rangle_v+2\Re\langle D^*v,Sv\rangle
 \le1-1/\sqrt2+14\|Dv\|
\]
by normality and finite §2. For $\|Qv\|\le1/16$ the first bound
gives $\langle W\rangle_v>3/8$ and the second gives
$\|Dv\|>(3/8-293/1000)/14>1/171$. Otherwise $P$ alone contributes
more than $1/256$. Since $\Re D_m=D^*D+m(1-D^*D)$,
\[
 \Re L=\Re L^*\ge c I,\quad c=1/30000,\qquad
 \|G\|,\|(L^*)^{-1}\|\le c^{-1}.
\]
This covers the entire support and both skew inverses after multiplying
by the unitary charge matrix. The same estimate holds on compressing
$D_m$ to $\ker Q$. No inverse of the physical massless matrix is used.
This calculation concerns the fermionic Gaussian in the actual block.
A gauge fluctuation inverse would require its own tree fixing.

## 2. Weighted kernels

Use graph distance on the original torus and locate coarse indices at
the roots. Let $a_0=10^{-12}$ and conjugate all kernels by the
endpoint weights $e^{a_0\phi}$ for any real 1-Lipschitz $\phi$.
Each shift changes by at most $e^{a_0}-1$. In particular $H$ changes
by at most $8(e^{a_0}-1)$. On the two positively oriented circles
of radius $7/2$ about $\pm4$, the unweighted resolvent
$R(z)=(z-H)^{-1}$ has norm at most 5 by finite §2.
The weighted one has norm at most 6 by the resolvent identity.
Consequently the weighted $D$ differs from $D$ by at most
$(7/2)\cdot30\cdot8(e^{a_0}-1)$ by the two Riesz integrals for the
sign and its factor $1/2$. The row and column sums of block norms of
$P$ are one and its paths have length at most 16. Its change costs at
most $e^{16a_0}-1$ by the Schur test. The combined change is less than
$c/2$. This proves a weighted bound $2/c$ for $G$ and equally for
$G_t=((1-t)I+tL)^{-1}$, $0\le t\le1$, by accretivity at zero weight.
For $m\in[0,M]$, $M>1$, use $a_0/(1+M)$ and multiply the $D$ change
by $1+M$.

If $K$ has weighted bound $B$, multiplication by site projections on
sets $X,Y$ gives
\[
 \|1_X K1_Y\|_2\le B\sqrt{32\min(|X|,|Y|)}e^{-a_0d(X,Y)}
\]
in Hilbert–Schmidt norm, by choosing $\phi=d(\cdot,Y)$ and using
the rank. Two such factors may be multiplied into trace class by
Schatten Cauchy–Schwarz. For a single block take the operator bound
$Be^{-a_0d(x,y)}$. The estimates for transposes and adjoints follow
by changing the sign of the weight. These arguments apply also to $Q$
by its finite paths. The stronger marked estimates below avoid even
the support-size factor.

## 3. A common radius for all link derivatives

Replace each positive adjoint link by
$\exp(\sum_{a=1}^8 u_{ea}\operatorname{ad}T_a)R(U_e)$,
$T_a=-it^a$. The generator norms are at most
$2\|t^a\|_{\rm op}\le2$, by differentiating conjugation.
Use algebraic inverse on reverse links, and transpose on $Q^T$.
The matrices remain complex orthogonal for complex $u$. The real-link
skew identities extend by the power series. No complex-domain
assumption on the cutoff weight enters here.

Use $s=a_0/2$. For an operator series assign each term a connected
network joining its two endpoints and the endpoints of all its link
marks. Count traversed edges with multiplicity. Charge each term
by its spin-colour block norm times $e^{s\ell}r^n$, with network
length $\ell$ and total Taylor degree $n$. Sum over terms and take
the larger of the maximum row sum and maximum column sum, denoted by
$|K|$. For one fixed link-coordinate mark, sum over *both* endpoints
of terms containing that mark, denoted by $|K|_\bullet$. A term
need only be counted once for that coordinate. Concatenation proves
\[
 |AB|\le |A||B|,\qquad
 |AB|_\bullet\le |A|_\bullet|B|+|A||B|_\bullet.
\]
Repeated derivatives are recovered using Taylor factorials. Unmarked
propagator blocks use shortest paths. Put
\[
 S_s=\left({1+e^{-s}\over1-e^{-s}}\right)^4,\quad
 R_*=6 S_s,\quad G_*=(2/c) S_s .
\]
These bound $R,G_t$ respectively by §2 and summing over shortest lifts
in $\mathbb Z^4$. For $0<r\le1/256$, the absolute Taylor sum on any
length-$l\le16$ path is at most $\exp(16lr)$. Its nonconstant part
is at most $48lr$. Thus for both norms
\[
 |\Delta H|\le K_H r,\quad |\Delta P|\le K_P r,\quad
 K_H=8\cdot48 e^s,\qquad K_P=81\cdot48\cdot16 e^{16s}.
\]
For a fixed mark at most two oriented hops contribute to $H$.
For $P$ the mark lies in at most one cell with $81^2$ paths of weight
$1/81$. For $Q,Q^T$ both full and marked bounds can be taken to be
$Q_*=9e^{8s+128r}$ by counting the 81 paths of length at most eight
and weight $1/9$. These are nonlinear bounds on the actual ordered
products, including coincident marks.

Choose once and for all
\[
 K_E=14R_*^2 K_H+K_P,\qquad
 r=\min\{1/256, (2R_*K_H)^{-1},(2G_* K_E)^{-1}\}.
\]
The contour expansion $R(u)=\sum_{j\ge0}(R\Delta H)^jR$
bounds the change of $D$ in each norm by
$(7/2)R_*^2K_H r\sum_{j\ge1}j2^{1-j}=14R_*^2K_H r$.
Consequently $E=L(u)-L$ costs $\le K_Er$ in either norm.
For larger compact masses insert $1+M$ in the first term of $K_E$.
The inverse series $\sum_{j\ge0}(-G E)^j G$ yields
\[
 |G(u)|\le2G_*,\qquad |G(u)|_\bullet\le4G_*^2 K_E r .
\]
Unmarked $D$ is bounded in this norm by $(1+7R_*)/2$.
For any nonempty derivative multi-index $\alpha$, with any marked
coordinate as anchor, the weighted trace norm of its kernel is bounded
by $32\alpha!r^{-|\alpha|}$ times the anchored bound, since each
endpoint block has rank at most 32. With an exponent $s/2$ in the
conjugation one retains $e^{-s\ell_{\min}/2}$ for the shortest network
joining the specified marks and endpoint sets. This proves separated
trace and Hilbert–Schmidt estimates for all inverse and path derivatives,
also within any product by the displayed product bounds.

## 4. Fine scalar and subtraction

Skewness of $CL$ follows from $D_m^TC=CD_m$ and spin independence
of the real symmetric $P$. Interpolate $I$ to $L$ as in §2.
The Pfaffian stays real by the $J$ relation, nonzero by accretivity,
and starts at one. Hence $\log\mathrm{Pf}(CL)=\tfrac12\operatorname{Tr}
\operatorname{Log} L$ by continuation. The scalar in the actual output
is $3^{-16V_c}\mathrm{Pf}(CL)$. Subtract only its flat value in the
logarithm and keep that constant as an overall factor. No heat terms
are required. On the real chart centre a density for the nonconstant
part is one half of the spin-colour trace of
$\int_0^1 G_t(L-I)\,dt$ on the diagonal minus the corresponding flat
density. The identity follows by differentiating the trace logarithm.
Its per-site absolute value is bounded by $32G_*(2+(1+7R_*)/2+|P|)$
for $m\le1$ using §3 at the centre. More intrinsically, the weighted
bounds on $G_t$ and the link derivatives control its response to
any of the local marks, with the same radius since $tE$ costs no more.

For $E_n$ the homogeneous degree $n$ part of $E$, write $B_n=G E_n$.
The first four contributions to the log are $\tfrac12\operatorname{Tr}$
of the following, using cyclic order:
\[
 B_1,\quad B_2-B_1^2/2,\quad B_3-B_1B_2+B_1^3/3,\quad
 B_4-B_1 B_3-B_2^2/2+B_1^2B_2-B_1^4/4.
\]
They come from the complete convergent series in $G E$ for
$\tfrac12\operatorname{Tr}\log(1+GE)$, with branch fixed at $u=0$.
For any fixed link-coordinate mark the sum over the entire trace,
all degrees and networks, with Taylor and exponential weights, is
bounded by $16\sum_{j\ge1}(G_* K_E r)^j\le16$. Indeed one marked factor
pays both endpoints, the $j$ choices cancel $1/j$, and the spin-colour
trace costs 32. At radius $\delta r$, $0\le\delta\le1$, terms of
total degree at least five thus cost at most $16\delta^5$ per anchor.
For an insertion counted at every occurrence use the smaller radius
$r/2$ and $n2^{-n}\le1$. This treats repeated and distinct edges
in the same physical chart.

## 5. Full tagged Schur polynomial

Use all coarse coordinates $\chi$ and left tags $\eta^T F\lambda$.
Writing $\lambda=\sqrt3 GQ^T\chi+\xi$ cancels the cross term
$-\sqrt3\chi^TC_cQ\lambda$. Integration of $\xi$ leaves exactly
\[
 3^{-16V_c}\mathrm{Pf}(CL)
 \exp\{\tfrac12\chi^T A_c\chi+\eta^T F M\chi+
                 \tfrac12\eta^T F H_s F^T\eta\},\qquad
 A_c=3C_c(1-QGQ^T),\quad M=\sqrt3 GQ^T,\quad H_s=GC^{-1}.
\]
The original gauge weight stays inside the fibre. The ordered centered
covariance is $-H_s$ because the tags are on the left. For a physical
zero mode $v$, $Lv=Pv$ so $GQ^TQv=v$ and $Qv/\sqrt3$ is a coarse
zero mode. Conversely for any coarse zero mode $w$, $v=Mw$ satisfies
$Qv=\sqrt3 w$, $D_m v=0$. These are inverse identifications.
No scalar or coarse Pfaffian is divided out.

Let $U=2G_*$, $U'=4G_*^2K_Er$. Full bounds for $A_c,M,H_s$ are
$3(1+Q_*^2U),\sqrt3 UQ_*,U$, respectively. Anchored bounds are
$3Q_*^2(2U+U'),\sqrt3 Q_*(U+U'),U'$. The product rule in §3 proves
these simultaneously on the determinant chart. They are intrinsic
coordinate-source kernels. Bounded arbitrary rows act by multilinearity
with their actual norms. For link-dependent rows add the product-rule
terms for the row coefficients themselves. Analytic row bounds require
the corresponding analytic row hypothesis, never assumed for arbitrary
smooth tests.

For fixed real links $\|H_s\|\le c^{-1}$, $\|M\|\le\sqrt3/c$ and
$\|A_c\|\le3(1+c^{-1})$. The coefficient of any specified set of
tag and coarse coordinates in the exponential is a Pfaffian of the
corresponding compression of the displayed joint skew form. Before
applying $F$, that form has operator norm at most
$B=3(1+c^{-1})+2\sqrt3/c+c^{-1}$. The row-span argument of temporal
§1 bounds a $2k$-coordinate coefficient by $B^k$ times the product of
its row norms, with no factorial. For a norm retaining the whole
coarse algebra, use the exterior norm of block §4 at radius $h$.
A list of $d$ specified tags costs at most
\[
 e^{16V_c h^2\|A_c\|}
   (h\|M\|+\sqrt{\|H_s\|})^d\prod_{i=1}^d\|F_i\|_2
\]
before the exact scalar and gauge factor. This follows by expanding
the mean and noise subsets and using the same Pfaffian bound for
each contracted subset. The complex chart has the analogous bound
with the full network bounds above by the Schur test. These statements
retain all degrees, including vanishing vacuum and nonzero saturated
terms. They do not establish closure of the interacting next input.
