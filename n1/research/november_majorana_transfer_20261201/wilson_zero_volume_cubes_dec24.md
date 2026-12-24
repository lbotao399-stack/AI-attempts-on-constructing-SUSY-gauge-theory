# Two plaquettes and a local Wilson kinetic lower bound

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14.2, C18, D01.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original measure and kinetic form (1)](wilson_zero_volume_target_dec24.md)
at **8a79066df33ac875efd6b8e74ea07e232aff9cda**.
The estimates in §§1–2 work for $\beta\ge1$ independently
of the side. Constants may increase as the chosen probability
exponent increases.

## 1. A conditional small-ball estimate

With every link but one fixed, use one plaquette containing
that link as the variable $U=q_0 1-\mathrm i\boldsymbol q\cdot
\boldsymbol\sigma$ in the defining representation, with
$\boldsymbol\sigma$ the Pauli matrices. Haar is uniform on
the unit three-sphere of real quaternion coordinates.
Left and right multiplication and inversion are orthogonal
coordinate changes. Under either $\mathbb P_{\rm g}$ or
$\mathbb P_m$ the conditional density has the form
$$
        \mathrm{const.}\ e^{h\cdot U} P(U),\qquad
                 |h|\le6\beta,\qquad P\ge0,\quad\deg P\le48.
$$
The dot in the exponent uses the four real coordinates.
There are six incident plaquettes. For the full probability
use $P=p$ with the other variables fixed. Only the twelve
rows at each endpoint can contain the moving adjoint hop
in the skew matrix. Each such entry has degree at most two.
Every Pfaffian term uses disjoint row slots, giving the
stated bound. Exteriors of zero marginal are immaterial.

For every real unit color vector $v$ and $0<b\le1/4$,
$$
 \boxed{\displaystyle
    \Pr\{|\boldsymbol q\times v|\le b/\sqrt\beta
                     \mid\text{all other links}\}\le C b^2 .}        \tag{1}
$$
Here and below the cross product uses the oriented Euclidean
color space. To prove (1), set $r=(1+|h|)^{-1/2}$ and center
at the direction of $h$, arbitrary when it vanishes. In
stereographic coordinates $z$ centered there the sphere
point has entries $(1-|z|^2,2z)/(1+|z|^2)$ up to a rotation.
Consequently $Q(z)=(1+|z|^2)^{48}P(U(z))$ is a nonnegative
polynomial of degree at most 96. The normalizing integral
is bounded below by
$$
                   c e^{|h|} r^3\int_{|y|\le1}Q(ry)\,d^3 y ,
$$
since the Jacobian on $|z|\le r$ is bounded below. The sum
of the absolute coefficients of $Q(r\,\cdot)$ is at most a
fixed multiple of the integral by equivalence of norms in
that finite polynomial space. If $\theta$ is spherical
distance to the center, $\theta\le\pi/2$ gives
$|z|\le C\theta$. For $\theta\ge\pi/2$ divide the degree
96 bound by $(1+|z|^2)^{48}$, which gives at most a constant
times $r^{-96}$ times the same integral. The normalized
density is therefore bounded by
$$
        C r^{-3}(1+\theta/r)^{96} e^{-c(\theta/r)^2}.
$$
This uses $1-\cos\theta\ge 2\theta^2/\pi^2$ and absorbs
the bounded term from $r^{-2}-|h|=1$.

Choose the two transverse coordinates to $v$ among the
three imaginary components. In the region where this pair
has length $\le t\le1/2$, use that pair and the angle of
the remaining two coordinates. The surface element is the
planar element times the angle element, up to normalization,
by direct differentiation. At fixed pair, the remaining
circle has radius at least $\sqrt3/2$, so a spherical ball
of radius $R$ cuts an arc of length at most $C R$ there.
Thus the intersection has measure at most $C R t^2$.
Sum the density bound over shells
$jr\le\theta<(j+1)r$ for nonnegative integers $j$. The
probability is at most $C t^2/r^2$. Take $t=b/\sqrt\beta$.

## 2. Cubes with enough curvature

Tile the torus by side-four cubes. In each take the site
of offset $(1,1,1,1)$ and the positive plaquettes based
there in planes $01,23$. Their bond lists are disjoint.
Call the small cube good if
$$
       \min_{|v|=1}
          \big(|\boldsymbol q_{01}\times v|^2+
               |\boldsymbol q_{23}\times v|^2\big)
                                        \ge b^2/\beta  .             \tag{2}
$$
The minimum uses real vectors. The associated real quadratic
form has the same lower bound on complex vectors.

On failure, take the larger imaginary vector, of length $s$,
and the unit axis $v$ giving the minimum. The component
of the smaller vector perpendicular to the larger has
length at most $2b/\sqrt\beta$. Indeed its projection onto
$v^\perp$ has length at most $b/\sqrt\beta$, and the
projection of its remaining part costs at most
$s\,b/(s\sqrt\beta)$. At $s=0$ use any fixed axis.
Take the union over which vector is smaller. Condition
on all but a bond in the corresponding plaquette, leaving
the other vector fixed, and apply (1) with $2b$.
This gives probability at most $C b^2$ for $b\le1/8$,
also conditional on anything outside the small cube.

Use the nested cubes of sides $L=4\cdot3^k$ through $N$.
Call a cube passing if at least half its small cubes are
good. For any prescribed $A>0$, choose $b>0$ sufficiently
small, once. For either probability and every such cube,
$$
 \boxed{\displaystyle
       \Pr\{\text{cube fails}\mid\text{exterior}\}\le e^{-A L^4}.}  \tag{3}
$$
Condition successively for any fixed subset of the small
cubes. All their failure tests use disjoint internal bonds.
For $n=(L/4)^4$ the union bound is
$2^n(C b^2)^{n/2}$. The estimate uses no independence of
different cubes in the full law.

For $Q$ a passing cube of side $L$ put
$\mathcal E_Q(u)=\tfrac12\sum_{e\ {\rm internal\ bonds}}
|u(x)-T_e u(y)|^2$, where $e$ runs from $x$ to $y$ and
$T_e$ is the original one-bond transport from $y$ to $x$.
Then
$$
 \boxed{\displaystyle
       \sum_{x\in Q\ {\rm sites}}|u(x)|^2
                 \le C_b(\beta+L^2)\mathcal E_Q(u).}               \tag{4}
$$
At a good base site telescope around the two plaquettes.
The spin signs cancel. For real color vectors,
$|(1-\operatorname{Ad}U)v|^2=4|\boldsymbol q\times v|^2$
by the quaternion rotation formula. Apply this also to
the real and imaginary parts in every spin slot. By
Cauchy–Schwarz on each four-edge sum, (2) bounds the sum
of $|u|^2$ on good base sites by $C_b\beta\mathcal E_Q(u)$.
These sites occupy at least $1/(2\cdot4^4)$ of $Q$.
The scalar grid variance of $|u|$ about its cube mean
is bounded by $C L^2\mathcal E_Q(u)$, since the difference
of norms is bounded by each covariant difference. For the
variance estimate, average the squared difference between
two independent uniform sites. Replace one coordinate at a
time, telescope on the corresponding row of $L$ sites
and use Cauchy–Schwarz. The squared cube mean times the
number of good base sites is bounded by twice the sum on
those sites plus twice the variance sum. This proves (4).

## 3. A vacuum lower bound even at zero

Write $Z_{\rm g}=\int d\mu_{\rm g}$. For the periods and
couplings of the target,
$$
                  Z_1/Z_{\rm g}\ge e^{-C_0 V} .                    \tag{5}
$$
Prove this once using (3) with $A=1$. On passage of the
whole torus, (4) gives $K\ge c N^{-2}$ since $\beta\le N^2$.
On every field the covariant heat kernel of $K$ is dominated
in block norm by the scalar periodic walk, as in
[heat weights §2](wilson_heat_weights_dec13.md).
Indeed expand the hopping exponential into paths and
bound each unitary product by one. The scalar symbol is
$\sum_{\mu\ {\rm axes}}(1-\cos k_\mu)$.
At time $1/t$ the trace bound for $0<t\le1$ is
$C(1+N\sqrt t)^4$ by summing the four Gaussian series.
In particular the eigenvalue count of $K$ below $t$
is at most $C(1+Vt^2)$, including all spin-color slots.
Since $\|D u\|\ge\langle u,Ku\rangle$ for unit $u$,
min–max gives the same bound on the singular count of
$D$. On the passing set integrate the count against $dt/t$
from $c N^{-2}$ to one. The negative log sum costs
at most $C(V+\log N)$, so $p\ge e^{-C V}$ there.
Its pure probability is at least $1-e^{-V}$. This proves
(5) with $C_0$ fixed before selecting a stronger exponent
in (3).

The estimate at zero is in the original measure. It imports
no gap for the infinite-volume kinetic operator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
