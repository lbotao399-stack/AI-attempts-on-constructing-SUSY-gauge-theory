# How the antiperiodic sum gives the logarithm

[The exact transverse response](screening.md#the-two-traces) · [November §121, pp. 987–989](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=987)

Keep both spacings. Each component of matter momentum $p$ is an odd
multiple of the first gauge frequency $q=\pi/N$ modulo $2\pi$.
Adding or subtracting $2q$ on one axis preserves this property.
In the principal cube every such momentum has length at least $2q$.
Below, $r$ denotes the distance to $2\pi\mathbb Z^4$ and $C$ in
inequalities denotes a finite constant independent of $N$.

## The subtraction at nonzero frequency

In the quadratic trace $B_\mu$ replace the two inverses by $4/r^2$
and $4/|p+2ze_\mu|^2$, respectively, and the vertex by its linear part.
The [spin trace](screening.md#the-two-traces) gives the principal term

$$
 B_\mu^{(0)}(p,z)
 =32\operatorname{tr}(T^2)\,
 \frac{p_1^2+z^2+2\delta_{\mu1}p_1z}
      {r^2|p+2ze_\mu|^2}.
$$

Here and in the principal term take $p$ near zero and use ordinary
Euclidean displacements. Let $F^{(0)}$ be the signed combination in
$F$ with these principal terms and no contact term. Set
$x=p_0/r$, $y=p_1/r$, $t=q/r$ and
$d(x,t)=(1+4t^2)^2-16x^2t^2$. Adding the two signs before dividing
by $q^2$ gives the exact rational function

$$
\frac{r^4 F^{(0)}(p,q)}{\operatorname{tr}(T^2)}
=\frac{16(y^2+t^2)(1+4t^2)(x^2-y^2)}{d(x,t)d(y,t)}
 +\frac{8y^2}{d(y,t)}.
$$

For $r\ge4q$ the two denominators lie between $9/16$ and $25/16$.
Each differs from one by at most $9t^2$ and their product by at most
$24t^2$. In the first fraction the difference between
$(y^2+t^2)(1+4t^2)$ and $y^2d(x,t)d(y,t)$ is at most $30t^2$.
Thus, with $\Omega(x,y)=16y^2x^2-16y^4+8y^2$,

$$
 \left| F^{(0)}(p,q)-
        \operatorname{tr}(T^2)\frac{\Omega(x,y)}{r^4}\right|
 \le 1664\operatorname{tr}(T^2)\frac{q^2}{r^6}.
$$

See [Bubble](../formal/overlay/Paper/Bubble.lean) and
[BubbleError](../formal/overlay/Paper/BubbleError.lean).
For $r<4q$ keep the original signed expression. Even the shifted
denominators are at least $4q^2$ on this mesh.

## Removing the principal term

Fix $0<\rho<1/4$ and first take $q<\rho/16$. Subtract
$F^{(0)}(p,q)$ only on $r\le\rho$ and call the remainder $E(p,q)$.
We show that for a fixed function $E(p,0)$ away from the origin,

$$
\begin{aligned}
 |E(p,q)|&\le C r^{-3},\\
 |E(p,q)-E(p,0)|&\le Cq\,r^{-4} &&(r\ge4q),\\
 |E(p,0)|+r|\nabla_p E(p,0)|&\le C r^{-3} &&(r\ne\rho).
\end{aligned}
$$

For $4q\le r\le\rho$, $|z|\le q$, the shifted length lies between
$r/2$ and $3r/2$. Use the following bounds for derivatives of total
order $j\le3$ in $p,z$. The last column bounds the difference of
each factor and its principal expression. Norms are operator norms.

| Factor | Principal expression | Bound on derivative | Bound on derivative of difference |
|---|---|---:|---:|
| $G(p+2ze_\mu)$ | $4\,1_+/\lvert p+2ze_\mu\rvert^2$ | $Cr^{-2-j}$ | $Cr^{-1-j}$ |
| $G(p)$ | $4\,1_+/r^2$ | $Cr^{-2-j}$ | $Cr^{-1-j}$ |
| $R_\mu(p,z)$ or its adjoint | linear part or its adjoint | $Cr^{1-j}$ | $Cr^{2-j}$ |

For the inverse, the [real lower bound](running-band.md#the-real-bound)
and $\omega\le7$ give $H_0(p)|_+\ge r^2/(7\pi^2)$.
Differentiate $G H_0=1_+$ successively. A derivative of order $l$
of $H_0|_+$ is bounded by $Cr^{2-l}$ by Taylor's theorem. The
difference from $r^2/4$ gains at least one power of $r$. In
$G-4\,1_+/r^2=G(r^2/4-H_0|_+)\,4/r^2$ the product rule gives the
first two rows. The last follows by Taylor expansion of the
[smooth vertex](screening.md#from-the-wilson-kernel-to-the-first-vertex).

Subtract the four-factor products one factor at a time. Every
difference gains a power of $r$. With any combination of $j$ derivatives,

$$
 |\partial^j(B_\mu-B_\mu^{(0)})|\le Cr^{-1-j}.
$$

For $C_\mu$ the factor $G(p)$ is independent of $z$ and the second
vertex is smooth, so $|\partial_p^l\partial_z^j C_\mu|\le Cr^{-2-l}$
for $l+j\le3$. Both axis choices agree at $z=0$ in each of these
differences. Apply the identity

$$
 \frac{f(q)+f(-q)-2f(0)}{q^2}
 =\int_{-1}^1(1-|s|)f''(sq)\,ds .
$$

Replacing $f''(sq)$ by $f''(0)$ costs at most
$q\sup_{|z|\le q}|f'''(z)|/3$. The contact trace is already even.
These formulas give all three bounds and define $E(p,0)$ by the
second derivatives. Outside $\rho$ the exact symbols are smooth with
bounded derivatives for this range of $q$. At $2q\le r<4q$ use the
product difference directly at $z=\pm q$, without differentiating along
the segment. The shifted lengths lie between $2q$ and $6q$. The
quadratic difference costs at most $C/q$ before division by $q^2$.
The even contact difference divided by $q^2$ costs at most $C/r^2$.
This proves the first bound there too.

The cube of side $2q$ around each mesh point has radius $2q$. The
number of points with $r\le R$, $R\ge2q$, is at most
$(2(R+2q)/(2q))^4$ by disjoint interiors (using the lifted mesh).
In each shell $R\le r<2R$, $R\ge4q$, replacing $E(p,q)$ by $E(p,0)$
and then by its cell average costs at most $Cq R^{-4}$ per point
away from the jump at $\rho$. With the normalized mesh weights the
cost is at most $Cq$ per shell. There are at most
$2+\log(2\pi/q)/\log 2$ shells. The cells crossing $\rho$ lie in
a strip of thickness $4q$ with bounded integrands. The inner cells
have bounded count, and the continuum integral of $Cr^{-3}$ up to
$6q$ is at most $12\pi^2Cq$. Hence

$$
 \left|\frac1{N^4}\sum_{\substack{p\\\text{matter mesh}}}E(p,q)
 -\int_{[-\pi,\pi)^4} E(p,0)\frac{d^4p}{(2\pi)^4}\right|
 \le C q(1+|\log q|).
$$

## The finite part of the principal sum

Scale $p=q u$ inside the ball. The vector $u$ lies in
$(2\mathbb Z+1)^4$. By homogeneity the principal sum is

$$
 \frac1{\pi^4}\sum_{\substack{|u|\le\rho/q\\\text{odd mesh}}} F^{(0)}(u,1).
$$

Subtract $f(u)=\operatorname{tr}(T^2)\Omega(u_0/|u|,u_1/|u|)/|u|^4$.
For $|u|\ge4$ the error bound above is $C|u|^{-6}$.
Summing shells with radii $R,2R,4R,\ldots$ bounds its tail by
$C/R^2$. The finitely many inner values are well-defined. They
contribute to a constant, independently of $N$.

For $|u|\ge 6$ replace $f(u)$ by $1/16$ times the integral over
$u+[-1,1]^4$. The error is at most $C|u|^{-5}$ by the gradient
bound for this explicit homogeneous function. The tail is at most
$C/R$. The difference between the union of these cells up to radius
$R$ and a round annulus has a fixed inner part and an outer part
within distance two of $R$. The latter costs at most $C/R$.
The total coefficient multiplying the radial integral $dr/r$ is
therefore the integral of $\operatorname{tr}(T^2)\Omega$ on the unit
sphere divided by $16\pi^4$.

On the unit three-sphere use normalized surface measure and denote
averages by brackets. Axis permutation gives $\langle y^2\rangle=1/4$.
Rotating the axes by $\pi/4$ and flipping the sign of one coordinate
give $4\langle y^4\rangle=2\langle y^4\rangle+6\langle x^2y^2\rangle$.
Multiplying the unit-sphere equation by $y^2$ gives
$\langle y^4\rangle+3\langle x^2y^2\rangle=1/4$. Thus

$$
 \langle\Omega\rangle
 =\frac{16}{24}-\frac{16}{8}+\frac84=\frac23.
$$

The area $2\pi^2$ follows by integrating $e^{-|p|^2}$ in Cartesian
and polar coordinates. Since $\log(\rho/q)=\log N+\log(\rho/\pi)$,
the coefficient of $\log N$ is

$$
 \frac{2\pi^2}{16\pi^4}\frac23\operatorname{tr}T^2
 =\frac{\operatorname{tr}T^2}{12\pi^2}.
$$

All discarded tails are bounded by $Cq$ or $Cq(1+|\log q|)$. The
sum of the fixed constants and the integral of $E(p,0)$ is $C_0$
in [the stated bound](screening.md). Increasing $C_1$ covers the
finitely many smaller sides. For the November representation
$\operatorname{tr}T^2=60$ by the [color calculation](november.md#color-and-masses).
Here it is $8$, giving $2/(3\pi^2)$ in $\beta=4/g^2$. Under the
comparison below, a coarseward step of ratio $b$ contributes to the
change of $1/g^2$ with mean leading term
$+\frac{4}{3}\log b/(8\pi^2)$. The coefficient of the **decrease**
has the opposite sign.

## What is needed for the sum over scales

The constant $C_0$ above is for a fixed bare symbol. One must allow
different endpoint constants when the symbol changes. The following
derivation of (121.3) makes the assumptions on that change explicit.

At level $s$ let $n_s$ be the matter side, $V_s=(2n_s)^4$,
$q_s=\pi/n_s$ and $n_{s+1}=L n_s$ for an odd fixed integer $L>1$.
Let $\Pi_s^f$ be the two-phase Hessian of the **whole** real scalar in
§121, including its retained local term, and set
$J_s=\Pi_s^f(q_s e_0)/(V_s q_s^2)$.

1. Suppose that at the trivial field $P$ has the [free symbol
   (118.5)](running-band.md), the graph displacement vanishes and the
   dressed matrix $A$ is gauge covariant. Require uniform bounds
   on the first two link variations, including three momentum
   derivatives, and on the second spatial moment per site of the
   retained scalar Hessian. Exponential bounds on the corresponding
   kernels suffice by differentiating their Fourier series.
2. Suppose that the stationary determinant factorization holds through
   second order at identity, with the same extracted kinetic increment
   $u_{f,s}$ on every forest. The full scalar must be gauge invariant,
   invariant under translations by two links and have zero first
   derivative at identity. Write $k_s$ for the two-phase kinetic
   response in units of $V_s q_s^2$. Require $|k_s-1|\le C/n_s$.
3. Modulo a gauge gradient, require the actual linear interpolant to
   have principal polarization $1$, amplitude $w_0$ satisfying
   $|L^2|w_0|^2-1|\le C/n_s$, and all other amplitudes bounded by
   $Cq_s^2$ in norm. No diagonal assumption on the latter polarizations
   is needed.

**The first condition gives a uniform endpoint bound.** In the
[formula for the free projection](running-band.md#canceling-the-pole),
$D$ has quadratic term $r^2/2$, $H(0)=2$ and $Ad$ has linear part $p$.
This gives the same linear $A_0$ and quadratic $H_0|_+$ as in the bare
calculation. The lower bound for $D/H$ follows from $D\ge 2r^2/\pi^2$
and the uniform upper bound on $H$. These statements concern the
scalar fractions of (118.5).

For the dressed vertex use gauge covariance at the allowed momentum
$p_*=(q_s,q_s,q_s,q_s)$. The gauge parameter $e^{\mathrm i q_s x_1}X$
acts on the matter sites with the extra phase $e^{\mathrm i q_s}$.
Putting $q=q_s$ gives

$$
(1-e^{\mathrm i q})V(qe_1,p_*)=
e^{\mathrm i q}\left[(1\otimes \mathrm iT)A_0(p_*)
 -A_0(p_*+2qe_1)(1\otimes\mathrm iT)\right].
$$

The right side differs from $-\mathrm i qD_1\otimes T$ by at most
$Cq^2$. Since $|1-e^{\mathrm i q}|\ge 2q/\pi$, the difference
between $V(qe_1,p_*)$ and $D_1\otimes T$ is bounded by $Cq$.
The first momentum derivatives then give a bound $C(r+q)$ at both
transfers. On $r\ge4q$ this is at most $5Cr/4$. In the table of
derivatives the extra error in the linear coefficient of $R_\mu$
therefore costs at most $Cqr^{1-j}\le Cr^{2-j}$.
Gauge invariance cancels the longitudinal response of the sum.
The scalar Hessian contributes at most $CV_s q^2$ after subtraction,
by $|1-\cos v|\le v^2/2$ and its second moment. Thus the preceding
shell bounds, using only $|E(p,q)|\le Cr^{-3}$, give

$$
 \left|J_s-\frac{\operatorname{tr}(T^2)}{12\pi^2}\log n_s\right|\le C .
$$

**The second and third conditions give the difference equation.**
The Hessian kills a gauge gradient in either slot by differentiating
gauge invariance and using the vanishing first derivative. The latter
also removes the second derivative of the interpolant from the chain
rule. Its remaining frequencies are
$p_\alpha=(q_s e_0+2\pi\alpha)/L$ modulo $2\pi$, with
$\alpha\in(\mathbb Z/L)^4$. The two phases retain conjugate pairs.
Translating by two links along any axis multiplies a mixed pair by
$e^{4\pi\mathrm i(\alpha_\mu-\alpha'_\mu)/L}$. Since $L$ is odd, these
factors are all one only for equal aliases. Therefore (121.2) becomes

$$
 J_s+k_s u_{f,s}
 = L^2|w_0|^2 J_{s+1}
 +\frac1{V_s q_s^2}
 \sum_{\substack{\alpha\ne0\\\text{aliases}}}
 |w_\alpha|^2\Pi^f_{s+1}(p_\alpha).
$$

For a vector amplitude take $\Pi^f$ on its unit polarization and omit
terms of zero amplitude. At arbitrary unit polarization the first
two matrix variations have uniformly bounded operator norms. Taking
the Hilbert–Schmidt norm of the two inverse factors and the trace
norm of one inverse in the contact term bounds the Hessian per site by
$C(1+\log n_{s+1})$. Indeed the relevant mesh averages are bounded by
those of $C(1+r^{-4})$ and $C(1+r^{-2})$, respectively. Each dyadic
shell costs at most a constant in the former sum and $CR^2$ in the
latter. The scalar contributes a bounded amount per site. The
nonprincipal term therefore has modulus at most
$C_L q_s^2(1+\log n_{s+1})$.

For large enough starting side, $k_s\ge1/2$. Solve the last equation
for $u_{f,s}$ and use the endpoint bound on both $J$'s. This gives

$$
 |J_s+u_{f,s}-J_{s+1}|\le C_L\frac{1+\log n_s}{n_s}.
$$

For any segment beginning at side $n$, the sum of the right sides
is bounded by

$$
 \frac{C_L}{n}
 \left(\frac{1+\log n}{1-L^{-1}}+
       \frac{L^{-1}\log L}{(1-L^{-1})^2}\right).
$$

Only the endpoints remain in the sum of differences. For $j$ steps
the absolute error in (121.3) is at most this last expression plus
$2C$, independently of $j$. This argument gives a bound on a
**signed sum**. It does not give absolute summability of the errors
of individual increments. The latter would need control of the
changes of the endpoint constants.

For the bare operator the required matrix derivatives were derived
[directly](screening.md#from-the-wilson-kernel-to-the-first-vertex).
For a running history the bounds on the displaced graph, the
stationary factorization and the interpolant must hold for the same
map. The [fixed-ratio review](reviews/step12-actual-altered-axis-endpoint-rebinding-dec30.md)
discusses their proposed identification. They are hypotheses here.
