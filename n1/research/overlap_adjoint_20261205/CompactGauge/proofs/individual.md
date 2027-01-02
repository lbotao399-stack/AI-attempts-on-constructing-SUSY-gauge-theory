# Summation of the residual local positions

## Three types of single site

Use the [common physical cut](release.md) with a bounded
number of further sites and the same positive distance
from the physical arguments. The fixed window centers
are polynomial in $y$ in number, chosen independently
of these sites. Include the other prescribed fine letters
among the fixed centers. Use a further arbitrary fixed
center if necessary. For each variable site $i$ let
$d_i$ be its nearest distance in fine units to another
site or a fixed center, floored at one. There are
three possible types with polynomial envelopes in $y$.

* $O$ carries an equivariant local column contracted
  with a centered letter.
* $E$ carries that column with a far-left adjoint,
  that is, one multiplication on the retained output.
* $C$ is a gauge singlet minus its unmarked reference
  mean at that site, including a local scalar contraction.
  One can use a bounded Borel stencil on a connected
  walk of length at most $C y^{4/3}$ with fixed thickening.

Use the [local columns](moments.md) separately on the
simple sheets. The coefficient in variation for a
specified assignment, including $j$ other prescribed
adjoints, is bounded for every $\epsilon>0$ by
$$
 C_\epsilon M^{\epsilon-5j/2}
 \prod_{i\in O}d_i^{-17/5}
 \prod_{i\in E}\min(M^{-5/2},d_i^{-17/5})
 \prod_{i\in C}d_i^{-14/5}.                                        \tag{1}
$$
Here $M=H_N$. The comparison uses the true mean,
including the collar and sea. This extends
[the local summation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/onesite.md) with
the reference subtraction on other returns.

In isolation the total over roots of the linear
increment at $s$ and its remaining number has bound
$$
 C_\epsilon M^\epsilon M_{s,N}^{-\sigma},\qquad
 \sigma=17/5,\ 17/5,\ 14/5                                          \tag{2}
$$
in the respective cases. For fixed stencils hold the
first-step coordinates as in [the local calculation](moments.md).
For $E$ keep the adjoint in the third raw list,
as in [the missing-line identity](incident.md).
Both odd inputs are singlets including their column.
There is no odd number. After the first step use the
linear estimate with no child count, with exponents
$7/2,7/2,3$ respectively. Take $C_j L^{-1/10}\le1/2$
eventually. For $C$ on the reference the number already
extracted minus the full mean is the negative of the
evaluation of the remaining increment. Its evaluation
costs a fixed multiple of its norm by geometric decay
and the fixed last levels. On another return use
[the winding comparison](sectors.md) before extraction.
The new error at $l\ge s$ contains the incoming
$M_{l+1,N}^{-14/5}$ times
$C (1+x_l)^C\exp(-c(n_l/b_l)^{2/3})$. The ratio to
the required bound sums over $l\ge s$ by geometric
growth of $H_l$. A bare walk of polynomial size
uses the common chart before this comparison.

For clarity, for length $C y^{4/3}$ use a smaller
cover exponent only on this isolated input,
$$
             \lambda_l=\min(2,2^{N-l}y^{-2/5}).
$$
For at most $C\log y$ steps with $x_l\ge y/2$ the
ordinary unmarked hit costs $B\le y^{-1/2+1/40}$
at fixed spare exponents by [the integrated step](step.md).
In either anchored tree sum the children at an occurrence
of cover $n$ cost $\exp(C(1+b_N)^4 B n)$ by the
exponential divisor. This fits an arbitrarily small
fixed fraction of $\lambda_l n$ eventually. The same
is true at restoration since each omitted component is
recorded once. A fixed power $n^k$ costs another
fraction and $C_k\lambda_l^{-k}$ by maximization.
Projected cover costs $C_j(1+n/L+k'+u/b_{l-1})$ for
$k'$ slots and length $u$. The doubled output rate
on $n/L$ fits the remaining exponent on increasing
the ratios. Use the slot and path reserves of
[the block estimate](inspection.md) on the last two terms.
The six real derivatives and two moments cost at most
a polynomial per step, with other inputs unchanged.
At the first push hold the entire walk as one argument,
using its tree slice, broad protectors, actual hard
arguments and the same Jacobian cancellation as for
one stencil. Its calls and neighborhoods need at most
$C'_j(1+y^{4/3}/b_N)$ balls by cutting along its length.
The log cost is bounded by
$$
 C'_j y^{-2/5}(1+y^{4/3}/b_N)+C(1+\log y)^2.
$$
Dividing by $y$ gives zero in the limit, since
$4/3-2/5=14/15$. This and the missed ratios fit
$M^\epsilon$. Use the full reserve on a later release.
For a proposed release inside this initial interval
keep the bounded site as a fine window, since its
$M_{s,N}^\sigma$ there costs less than any fixed
positive power of $M$.

## Different levels on one history

When the first entry of the minimum in (1) is smaller,
keep this $E$ as an assigned adjoint using its far-left
order. For each other site take the coarsest $s_i\ge r$
with $d_i/M_{s_i,N}>C D$ for the large separation
polynomial $D$ of [the release proof](release.md).
Use $N$ if none qualifies. The previous failed inequality
or $d_i\le C_{D_0} M$ gives
$$
 M_{s_i,N}^{-\sigma}\le C (H_r y^B)^\sigma d_i^{-\sigma}
$$
for a fixed $B$. Inspect from $s_i$ to the first clean
level $l_i$, or the uninspected last level. Keep the
whole physical group in its own simultaneous refinement.
The sites have deterministic locations, and the physical
choices are still on independent test positions.

Make the signed replacements from finer cuts to coarser
ones, using one label for each group. At a successful
site all other sites and fixed centers are at the required
distance in that level's units even when the others
never release. An already inserted action or inspection
projects within a polynomial of its original position,
covered by choosing $D$ last. For the physical group
use the physical gap. The same group's preceding
failures are on strictly coarser levels. Hence mixed
terms pay the spare cover at their joining step as in
the simultaneous proof, with all original determinations
retained. At each replacement, earlier actions with
their tiny radii have the same signed bounds: they are
regular increments or numbers at their own level with
the short support. The estimate using smaller cover
above is needed only for the pure value (2) when
restoring its radius. This proves the successive
comparison on the same histories.

Now use the projected absolute bound of
[the inspections](inspection.md) with (2) at each cut.
The ratio from $s_i$ to $l_i$ costs
$\prod_{l=s_i}^{l_i-1} L_{l+1}^\sigma$. At every level
of this growth or of the physical refinement require
at least one of the indicated failures. Keep just one,
omitting only the bounded number of levels of actions.
Its exponent pays all these factors and the refinement
counts. At the last leaf the remaining raw slots have
the fixed site bound, with remaining assigned adjoints
still at the far left. Summing the polynomial number
of choices of the $l_i$ and decreasing the intermediate
losses gives (1).

## Counting with the nearest distances

Use site weights $a^{5/2},a^{3/2},a^4$ on $O,E,C$
respectively, up to scale polynomials. Choose a nearest
arrow by a fixed tie rule and a dyadic distance $R_i$.
The list has fixed length and there are polynomially
many choices. With target fixed there are at most
$C R_i^4\le C' M^2 R_i^2$ possibilities. Remove vertices
with no incoming arrow first. On a cycle of length $b$
each nearest distance is at most the preceding one,
hence all are equal. Even at a repeated site the count
is at most $C M^4 R^{4(b-1)}\le C'(M^2 R^2)^b$ since
$b\ge2$. With $\theta=\log R/\log M$ the three net
exponents of $M$ are bounded by
$$
 -1/2-7\theta/5,\qquad
 1/2+2\theta-\max(5/2,17\theta/5),\qquad -2-4\theta/5 .
$$
The middle maximum occurs at $\theta=25/34$ and
equals $-9/17$. For counts $u,v,c$ of the three
types the assignment sum is thus bounded by
$$
          C_\epsilon M^{\epsilon-5j/2-u/2-9v/17-2c}.               \tag{3}
$$
All estimates are made before testing individual
assignment signs against an external bounded multiplier.
