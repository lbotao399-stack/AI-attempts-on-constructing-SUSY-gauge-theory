# How much of the smooth gauge law survives the sharp cutoff?

[Two gauge actions](gauge-weights.md) · [The physical fields](../formal/overlay/Paper/Target.lean#L49-L78) · [Retained transports](retained.md) · [Verification](verification.md)

Let $\mathbb P_{\beta,c}$ be the gauge probability obtained by
integrating the gluino in the smooth theory with inverse coupling
$\beta\ge0$ and fixed cutoff $c$. For $N$ matter sites in each
direction, let $A_t$ require every fine plaquette to have chord
$r(U_p)=\|1-U_p\|_{\rm op}\le t$. For all sufficiently small $t>0$,
uniformly in $\beta$ and $N$,

$$
\boxed{\displaystyle
 \mathbb P_{\beta,c}(A_t)
 \le\left(1+\frac{e^{-48\beta t^2}}{64}\right)^{-N^4}.}
$$

The sharp theory assigns probability one to $A_t$. The proof uses
a change of variables that leaves **every target insertion** fixed.
It needs no independence of plaquettes.

## A link that the fields do not read

Let $e_j$ be a positive coordinate step and $\mathbf 1=(1,1,1,1)$.
For each matter site $x$, use the positive link in direction zero
starting at

$$
z=2x+\mathbf 1+e_1+e_2
\pmod {2N}.
$$

Its start has two even coordinates. A two-link hop from a matter
site uses positive links starting at $2y+\mathbf 1$ or
$2y+\mathbf 1+e_j$. The field-strength plaquette in the target
uses starts of the same two types. They have at most one even
coordinate. Thus changing the selected link preserves the Wilson
operator, the overlap and every ordered field polynomial, including
the coincident products and all their mixing matrices.

The six positive faces through this link have axes $(0,j)$ and
bases $z,z-e_j$ for $j=1,2,3$. Distinct selected starts cannot differ
by $e_j$, since their difference is even in every coordinate.
Consequently no one of these faces uses a second selected link.
[The parity and face checks](../formal/overlay/Paper/UnusedLinks.lean)
include the periodic seam.

## Cost of leaving six small faces

Suppose all six chords are at most $t$. Left multiply the link by
the [group rotation](../formal/overlay/Paper/UnusedLinks.lean#L108-L125)
of angle $s=\arccos(1-9t^2/2)$ about the first Pauli axis. This
requires $3t\le2$. The rotation has chord $3t$, since
$2-2\cos s=9t^2$. For an affected face let $g,h$ be its old and new
holonomies. Multiplication on either side by a unitary preserves
the operator norm. So does passage to inverses of both matrices.

$$
\|h-g\|_{\rm op}=3t,\qquad
2t\le 3t-r(g)\le r(h)\le3t+r(g)\le4t .
$$

All six leave the closed interval. The formal argument needs
only the lower bound at the forward $(0,1)$ face. Every other
selected neighborhood keeps its previous status.

By continuity choose the radius small enough that
$2c(1)/3<c(u)<4c(1)/3$ for $r(u)\le4t$. Since
$\operatorname{tr}u=2-r(u)^2$,

$$
\frac{e^{\beta\operatorname{tr}h/2}c(h)}
     {e^{\beta\operatorname{tr}g/2}c(g)}
\ge \tfrac12 e^{-8\beta t^2},\qquad
q=\left(\tfrac12 e^{-8\beta t^2}\right)^6
 =\frac{e^{-48\beta t^2}}{64}.
$$

This defines the six-face factor $q$. The [product inequality](../formal/overlay/Paper/MoveWeight.lean)
continues to hold when an unchanged face has zero weight.

## Iterating the change of variables

Write $W$ for the nonnegative integrable density. It can be the
smooth Wilson weight times any nonnegative factor invariant under
these link rotations. For a set of matter sites $S$, let $B_S$
require small chords on their six-face neighborhoods. Take $x$
outside $S$. The rotation at $x$ preserves product Haar probability
$dU$ and sends $B_{S\cup\{x\}}$ injectively into
$B_S\setminus B_{S\cup\{x\}}$. Thus

$$
\begin{aligned}
q\int_{B_{S\cup\{x\}}}W\,dU
&\le\int_{B_S\setminus B_{S\cup\{x\}}}W\,dU,\\
(1+q)\int_{B_{S\cup\{x\}}}W\,dU
&\le\int_{B_S} W\,dU,\\
(1+q)^{N^4}\int_{A_t}W\,dU&\le\int W\,dU .
\end{aligned}
$$

The last line uses [induction over all matter sites](../formal/overlay/Paper/SmallPatches.lean)
and the inclusion of $A_t$ in the last intersection. Two choices
of $W$ give distinct conclusions.

* [Vacuum](../formal/overlay/Paper/SupportCost.lean#L103-L143).
  The oriented gluino integral is nonnegative on the support and its
  weighted integral is positive. Dividing proves the probability bound.
* [Physical insertion](../formal/overlay/Paper/SupportCost.lean#L13-L40).
  Take the absolute value of the complete Berezin coefficient after
  inserting the ordered product. This proves the same integral
  inequality even if the signed integral vanishes. It gives no lower
  bound on that signed integral.

## The mesh in the November argument

If $24\beta t^2\le\log N$, then $q\ge1/(64N^2)$. Hence

$$
\mathbb P_{\beta,c}(A_t)
\le e^{-N^4 q/(1+q)}
\le e^{-N^4/(64N^2+1)}
\le e^{-N^2/65}.
$$

The first inequality uses $\log(1+q)\ge q/(1+q)$.
The [threshold](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/Pressure/Seeds.lean#L25)
at [expected inverse coupling](../formal/overlay/Paper/Flow.lean#L21-L29)
$y$ is $t=y^{-1/2}\exp((\log\log y)^2)$. Eventually
$(\log\log y)^2\le(\log y)/4$, so $0<t\le y^{-1/4}$.

Take a geometric sequence of periods $N_j\ge b^j$ with $b>1$
and an expected inverse coupling $y=x_j$ with the
[gauge increment](../formal/overlay/Paper/Step12.lean#L49-L53)
$x_{j+1}-x_j=4(22/3)\log b/(8\pi^2)>0$. For any smooth inverse couplings satisfying
$0\le\beta_j\le Cj$ eventually, the corresponding thresholds $t_j$
satisfy

$$
24\beta_j t_j^2\le 24Cj t_j^2\le j\log b\le\log N_j
$$

eventually. The [limit and the separating test](../formal/overlay/Paper/SupportLimit.lean)
hold under these explicit conditions. In particular a fixed additive
shift of a growing affine coupling is allowed.

Total variation in the convention $\sup_E|\mathbb P(E)-\mathbb Q(E)|$
for two probability measures tends to one, by choosing $E=A_{t_j}$
and using one as the upper bound. The event reads the whole lattice
and changes with $j$. Step 14 concerns [fixed physical correlations](gauge-weights.md#the-exact-comparison-after-integration).
Their comparison remains open. The [test on the retained matrices](readings.md)
shows why discarding the other fine links alone cannot give a
uniform bound on the normalized second moment.
