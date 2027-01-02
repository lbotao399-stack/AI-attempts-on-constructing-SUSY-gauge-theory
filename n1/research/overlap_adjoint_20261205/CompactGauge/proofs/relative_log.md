# Relative logarithm on a retained color index

## Stationary tensors before choosing a ratio

Use one [simple history](history.md) with $j=J_{s+1}$ and $L=L_{s+1}$.
Use the Wilson metric $-\operatorname{tr}_L/l$ of that proof,
where the subscript on the trace denotes the representation.
For the adjoint in an orthonormal basis $(e_i)^a$ the positive
Casimir is $\mathcal C=2lh^\vee/\ell_L$. Write $C_j$ for bounds
independent of the ratio and $C'_j$ for bounds after its choice.
In this calculation $S$ is the actual zero-wave column,
$L^{3/2}$ times the probability average of adjoint transports
on the axis-ordered displacement including the root frame.
The $j-1$ centered boxes give mass $L^{-4}$ on each residue
and a largest coordinate atom at most $1/L$. The physical
ternary measurement of [the paths](network.md) is separate.

On the cover take the stationary centered spin covariance
$K$ without $C^{-1}$ and a stationary adjoint clover mark $G$,
including its Clifford matrix. On an interval of constant
index initialize this mark by the clover with unit curl
reading and apply $L^{1/2} S G$ at stationarity through
third order in links at each step. The factor is included
at *each* step. Use the unit fixed-output covariance of
[the local analytic input](history.md), varying it too at
a nonzero background. Use homogeneous quadratic coefficients
in the fluctuations, including the factorial. Define

* $b_F$ by the linear curl reading of their expectation on
  $L^{1/2} S G$.
* $b_X$ by **half** the relative pole of their expectation
  on $SKS^T$ at coarse identity. For a variation $\delta K$
  of that output the relative pole is the limit of
  $\operatorname{Re}\operatorname{Tr}(i\slashed p
    (\delta K(p,p)-\delta K(-p,-p))/2)/(8d)$,
  for $p$ tending to zero on a fixed ray and $d$ the
  adjoint dimension. The original pole $-2i\slashed p/|p|^2$
  gives one.
* $U$ by the same expectation on $L^{-3/2}S$ applied to a
  constant at zero background. It is scalar by irreducibility.

For $I=\log L/(8\pi^2)$ the result is
$$
 b_F=U-\tfrac32\mathcal C I+O_j(1),\qquad
 b_X=U+\tfrac12\mathcal C I+O_j(1).                                \tag{1}
$$
The bounds in the errors have to precede $L$. In particular
a bound on $U$ in terms of the chosen $L$ cannot be used on
the difference. We give the details of the transfer from
[the conditional calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_deletion_covariance_dec28.md)
and [the regular inverse](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_deletion_tree_dec28.md)
since $d$, the color metric and the history vary.

Use $\mu=1/L$. The penalty on a test of counting norm one
has adjoint bond supremum $C_j\mu^3$ since each edge occurs
on at most $C_j L$ average paths of weight $L^{-4}$.
The frame component has a fixed bound. With the tail 8
completion of [November (9.17)–(9.45)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
the smoothed divergence has that same bond bound. Indeed
four mass resolvents with their mass powers have squared
symbol integral bounded by $C_j\mu^4$, with a further
$\mu^2$ on a final gradient. In the difference of the
completed and auxiliary fine precisions, the factors are
these penalty, smoothed divergence, smoothing mass, frame
and frame-change rows, bounded from the (9.17) norm to
counting norm. The auxiliary fine inverse on this dual
data gives regular bonds bounded by $C_j\mu$ with
first differences bounded by $C_j\mu^2$, and bounded
frame. For the joint solution use (9.20), moving the
difference products to the right for the same conclusion.
The stationary force at second order on regular arguments
has the dual bound since the cubic classical action kills
simultaneous constants. In the local tensor one may thus
replace one argument by its difference from its value
at the root. The cubic force has three bond factors.
These give regular stationary derivatives through third
order. Applying the same estimates after a background
derivative preserves the bounds. The additional gradient
part is zero through the needed momentum jet by (9.26)
and §9.6.5. Consequently the resolvent identity writes
the covariance difference as a fixed number of products
of two endpoint maps from counting vectors to regular
vectors, including the background derivative. The strip
bounds permit the same estimate with one external momentum
derivative. All these estimates are for the local classical
Wilson kernels with the actual component metric. The spin
contribution is outside that Hessian.

For $G$ the linear clover has multiplier $L^2 L^{-2}=1$
on its reading. On the difference from that clover two
fine differences on the lifted potential after the
affine zero cost $C_j/L$ with this multiplier. Complete
the lower Taylor orders by based loops and transport.
The next unmatched tensor annihilates a gradient in
each of its arguments by differentiation of gauge
covariance. The inherited factors at orders $k=2,3$
are therefore $C_jL^{2-2k}$. The new curl terms cost
$C_j\mu^2$ before the weight, using the regular bounds
above. A varied transport costs $C_jL\mu$. This proves
the stationary bounds in decreasing exponential rates,
by taking each inherited bound below $1/4$.

For the spin jets work with the regular matrix
$B=(1-K)^{-1}$ at a flat germ. The lower inverse block of
$$
 \begin{pmatrix} LB&\sqrt L S^T\\-\sqrt L S&1-SS^T\end{pmatrix}
$$
is $(1-SKS^T)^{-1}$ by elimination. First take the identity
off the pole on auxiliary antiperiodic meshes. In the flat
alias decomposition the inverse of a nonprincipal fine
block costs $C_j/(1+|r|)$ on alias $r$ by [the graph](history.md).
The off-diagonal blocks have bounded norm by the row and
residue masses of the averaging weights. At zero, after
eliminating those aliases, the principal matrix has first
row $(0,1)$, first column $(0,-1)^T$ and bounded last entry.
Its first derivative is bounded independently of $L$
since the fine frequency changes by $1/L$. Away from
that ball the lower Schur inverse is the bounded regular
flat output. This gives the full scaled inverse on a strip
fixed before $L$. The unmatched tensors of $B$ at orders
$k=1,2$ have inherited bounds $C_j L^{1-2k}$ by the same
gradient subtraction. Terms generated from lower orders
have a $C_j\mu$ on at least one fine bond, or a differentiated
transporter in the bounded off-diagonal blocks.
Differentiation of the inverse therefore gives pre-ratio
bounds. Use the strip on all routed wave momenta to get
absolute position moments. A length $r$ on an incoming
kernel costs at most $e^{C c_j r/L}$ in these contour
shifts. Choose a rate for each successive order below
the generated rates for both possible incoming indices,
then radii four times the generated bounds. Increase
$L(j)$ so the inherited contributions fit a quarter of
both possible receiving radii. This finite induction
also covers the index transitions. In particular by the
[site identity](tangent.md)
$$
 B_0(p)=-i\slashed p/2+O_j(|p|^2),\quad
 B_{1,\nu}(q,p)=-\gamma_\nu\operatorname{ad}(e_i)/2
                         +O_j(|p|+|q|).
$$
These regular inverses are Taylor calculations only.

## Removing the conditional correction

In all terms except the common $U$ use the auxiliary
fine inverse. For the curl a conditional difference
endpoint costs $C_j\mu^2$ on the first variation by
the constant-potential zero, and a pair of such regular
endpoints costs $C_j\mu^2$ on the second variation.
A differentiated return has bound $C_j$, giving
$O_j(1)$ after $L^2$. For the spin trace let $D_r$
be the diagonal alias blocks of the covariance
difference. Parseval on each endpoint gives
$$
 L^{-4}\sum_{\substack{r\\\mathrm{aliases}}}\|D_r\|
       \le C_j/L^2 ,
$$
since the squared Hilbert–Schmidt norm is bounded
by $C_j L^4\mu^2$ on summing the regular evaluation
bounds over a cell. At $k=(p+2\pi r)/L$ the derivative
of the amputated middle part has bound
$C_j(1+|k|^{-2})$. The last display therefore gives
$C_j(1+|p|^{-2})$, integrable on cell momenta.
On one varied end the single response costs
$C_j(1+|k|^{-1})$. After the endpoint map its
squared Hilbert–Schmidt norm is at most
$C_jL^4(1+|p|^{-2})$. Average on residues and
apply Cauchy–Schwarz against the bounded regular
response of the return. This proves the same error
bound. Two first-order variations on opposite
columns on a single propagator leave no pole, by
integrability of that propagator at fixed $L$.
Two variations on one transporter give $U$ per
end including the frame and all repeated links.

## The two signed paths

We apply the [annular estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_deletion_green_dec28.md)
and [return sums](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_deletion_paths_dec28.md)
to the preceding regular tensors. Here is the calculation
of their leading symbols. In the adjoint Wilson coordinates
$$
 \sum_{\substack{i\\\mathrm{colors}}}\operatorname{ad}(e_i)^2
       =-\mathcal C\,1_d,\qquad
 \sum_{\substack{i,j\\\mathrm{colors}}}
    [e_i,e_j]\,(\operatorname{ad}F)^i{}_j=-\mathcal C F .
$$
The second formula follows by moving the first basis
element through the invariant form. The quadratic
constant-potential part of a completed unit curl is
$[A_i,A_j]$ for plane $ij$. The vector Hessian contributes
$2\operatorname{ad}F_{ij}/|k|^4$ on inversion, since the
commuted gradients and variation of the curvature each
give $-\operatorname{ad}F_{ij}$ before inversion.
The orbital term kills the radial symbol by antisymmetry.
Thus the coinciding quadratic term gives $-2\mathcal C I$.
On the spin line the two inner vertices in the inverse
derivative give $i\mathcal C(\gamma_0-2\omega_0\slashed\omega)/|k|^4$
for $\omega=k/|k|$, by the Clifford sandwich of
[the pole calculation](tangent.md). The normalized
trace against $2i\gamma_0$ gives $-2+4\omega_0^2$
per $\mathcal C$ with mean $-1$. The contribution
per end is $-\mathcal C I/2$.

Let $r$ be displacement from the mark and put
$G_0(r)=1/(4\pi^2|r|^2)$. The linear mixed covariance
for direction $\rho$ against a curl has symbol in position
space, with the Euclidean axis pairing,
$$
 \operatorname{ad}\left(
 \tfrac12(\delta_{\rho j}r^k F_{ki}-\delta_{\rho i}r^k F_{kj})
             +r_i F_{\rho j}-r_j F_{\rho i}\right)G_0(r).
$$
The first two terms differentiate parallel transport
of the scalar inverse at its second end in the radial
potential. The others follow by differentiating the
vector inverse using the transform of $-ik_i/|k|^4$,
equal to $r_iG_0(r)/2$. At the spin end the amputated
response $i\slashed k\gamma_\rho\operatorname{ad}(e_i)/|k|^2$
on the opposite phase gives
$\slashed r\gamma_\rho\operatorname{ad}(e_i)G_0(r)/2$
after contraction. On dyadic radii $b$ from $C_j\mu$
to a small fixed radius, the relative degree error
in these symbols costs $C_j(b+\mu^2/b^2)$ by
(9.43)–(9.45) of November and the regular vertex
bounds above. Momentum derivatives cost $C_j/b$
each. Thus coincident log errors sum to $O_j(1)$.
The mixed errors are bounded by the sum of
$C_j(b^2+\mu^2/b)(1+b|r|)^{-6}$ plus $C_j\mu$
from the inner ball, hence by
$C_j((1+|r|)^{-2}+\mu)$. On that ball the coinciding
spin derivative costs $C_j\mu^{-2}(1+|k|^{-2})$
and the curl costs $C_j\mu^{-4}$ before integration.
The remaining outer region is regular.

Sum on the actual return path with signed step $d'$
from the endpoint towards the root. The mean sum of
$(d'\cdot r)G_0(r)$ away from zero is $2I+O_j(1)$.
Indeed subtract the telescoping difference of
$\log|r|/(4\pi^2)$, leaving a summable $C(1+|r|)^{-2}$
by monotonicity. The first coordinate length $m$
satisfies $\mathbb E\log(1+m)=\log L+O_j(1)$
by the atom bound, $m\le C_j L$ and
$L^{-1}\sum_{\substack{1\le k\le L\\\mathrm{lengths}}}\log(L/k)\le1$
by integration of the decreasing logarithm.
That same bound makes the sum of $(1+|r|)^{-1}$
after the first segment bounded on average.
Thus the background between the endpoint and the
varied link, zero on the first segment in radial
gauge and $O_j((1+|r|)^2)$ elsewhere, costs $O_j(1)$
against the unvaried decay $(1+|r|)^{-3}$.
An origin shift on a reversed link costs the summable
quadratic error. A rotation to the left acts on a
zero contracted bracket. The rooted frame derivative
has row sum $C_jL$, while the average of
$(1+|r|)^{-k}$ from any fixed origin is at most
$C_j L^{-k}$ for $k=1,3$ by summing shells with
weight $L^{-4}$. These pay also the extra $C_j L^2$
of the background frame derivative against the
flat decay. This accounts for the centered frame.

The return direction supplies the minus sign on
the bracket, giving $+\mathcal C$. Signed permutations
average the curl coefficient to
$(-1/4-1/4)/2+1/4+1/4=1/4$, the spin trace to $1/2$.
The two mixed contributions are thus $\mathcal C I/2$
and $\mathcal C I$ per end. Adding the coincident
terms gives (1). This verifies in particular the
[octet coefficients](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/pathlog.md)
with $d=8,\mathcal C=18$.
