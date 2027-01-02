# Two low incident coefficients at the bare endpoint

## Reaching the last steps

Use the [microscopic equations](microscopic.md). In this
proof the products of the rows at $N$ have no new
contractions between the labels in centered order. All
hierarchy subtractions are those of [the diagonal solve](collisions.md).
Write $M_\pm[g]$ for the raw site sum of $\mathsf M_\pm$
of [the tangent](tangent.md) on a profile $g$, with
the signed change to field order on evaluating a word.
Use $Y=G\cdot X_+$, and use a bar for the reflected
chiral row, including the corresponding spin frame.
Keep the $-1$ part of $D_*$ of (6) there in a test
of charge $+1$, and the reflected rule for the other
output. For the short calculation take the selected
cutoffs inside plateaux with at least $2K$ steps
after the last change in smoothing or spin weight,
$$
 y=x_N,\quad K=\lceil(1+\log\log y)^5\rceil,\qquad
 P=\exp((1+\log\log y)^3).
$$
This condition can be imposed also on the finitely
many shifted fits in each diagonal selection by
[the schedule](short.md). The shifts adding an initial
segment leave the last $K$ updates unchanged.
We use $P^A$ with a fixed exponent $A$ large enough
for each list below. The inequalities
$$
 P^{A(K+1)} S_y^B y^{-1/2}+P^A 2^{-K/4}S_y^B=o(1)
$$
hold at each fixed $A,B$ by taking logarithms.

Use the $v_N$ of the ascent in [the collision recursion](collisions.md)
for the following raw pairs. Measure the output profile
derivatives in $a$ units. The estimates are
$$
\begin{array}{c|c|c}
 \text{pair}&\text{possible readings}& |v_N|\\ \hline
 D_*^{[-1]},M_+ & uY &o(1)\\
 D_*^{[-1]},M_- & uY\ \text{only at order four} &o(1)\\
 \bar D_*^{[+1]},a^{-1}[Y]&
 h^{-2}\text{ times charged two-slot vectors at order one}
      &o(g_0^2/t^2).
\end{array}                                                        \tag{1}
$$
The last row includes both charged pairs for $2h^\vee=4$.
Indeed the top of each of the first two pairs is $7/2$.
The last has vector type and charge two, top four, so
no scalar, numerical or curvature output is possible.
There are two ways to put the derivative on the slots
for each admitted chirality, together with the profile
derivatives. One is the vector from the derivative of
the mass and the other uses the symmetric spin pair.
This follows from the two vector copies in
$[1,1](1+[2,0])$ and its reflection by
[the finite rotation test](line.md).

In $\rho_s$ units the three singleton bounds at level
$s$ on $D_*,M_\pm,a^{-1}[Y]$ respectively are
$C P^A M_{s,N}^{v+1/100}$ for $v=-3/2,1,1/2$.
Use the unrelaxed (3) of [the projection](microscopic.md)
on $[-1]$, taking the product of its step constants
over $[s,N]$ only. Indeed in the missing shifts
$\sum_{i<s}\mathcal L_{s,i} z_i$ the extra product
on $[i,s]$ has exponent $-1+2\eta$. Sum it first.
For the pure lowest columns use the forward bounds
of [the ordered matrices](columns.md), with the
end factors $h,t$ telescoped. The forcing at a pair
is therefore bounded by $C P^A M_{s+1,N}^{-1/2+.02}$
in the mass calculation and
$C P^A M_{s+1,N}^{-1+.02}$ in the vector calculation.
The homogeneous factors are $C_jL^{-1/2}$ and
$C_j L^{-1}$. Keeping respectively $-1/3,-1/2$ in
the descending geometric sums, and paying for the
one missing ratio in $P^A$, gives the same bounds
with $M_{s,N}^{-1/3}, M_{s,N}^{-1/2}$ on the
remainders and $z_s$. On the ascent the inverse
costs $C M_{s,N}^{-1/2+.01}, C M_{s,N}^{.01}$
respectively. Thus all levels below $N-K$ together
cost $C P^A2^{-K/4}$, including the final change of
profile unit by at most $b_N^2$.

Above that cut the sum of counterterms is the negative
of the reading of the **unsubtracted connected** pair at
$N-K$ transported back by $\mathcal L_{N,N-K}$.
In fact its coordinates $c_s$ solve
$c_s=L^4\mathcal M_s c_{s+1}+z_s$, with $c_N=0$,
by the same linear transfer on the previously
subtracted columns. Hence the assertion follows
by iterating this identity. This step uses the actual
two-source logarithm at the unmarked fit.

## Vanishing of the two linear readings

Apply [the conditional linear calculation](wick.md)
from the bare end. On the raw spin entries use $M$
there on the first step, and $M-\Pi$ on regular
entries. At each step use the actual linear fixed-output
noise with multiplier $\beta_{s+1}^{-1}$ and the
stationary curl mean. The error after ascent in either
reading is at most $P^{A(K+1)} y^{-1/2}$. For detail,
replace a clover or force by its linear link entry,
keeping the coefficient $2l\kappa/\beta_{\rm bare}$
and the exact bounded $q,x,v$ in the first vertex.
After division by $t$, quadratic and higher terms
cost $P^A t$. Each positive normalized derivative
brings its own weak factor. On a kinetic term the
change of $D$ costs $P^A t$ by its two anchored
chains. The trace, linear replacement and cubic cost
$P^A g_0^2/t$. The failed derivative uses (1) of
[the deletion proof](deletions.md) on the single
undivided density. At later steps the errors are
those of the polynomial comparison in [the window](wick.md),
with the bare raw list replaced by its projected
image. Bound short-list mask and lift changes by
$P^A(e^{-c'_j b_s}+e^{-c'_j S_{x_s}^2})$ as there.
For a given term choose the first join of the two
marks. Before joining use the two linear bounds,
at the join use the contraction or covariance
subtracting the product of the means, and carry
the result as one marked entry. Its reanchoring
requires the fourth distance moment and one more
moment for an affine test. All are bounded by
the reserved exponent of [the common frame](frame.md)
and [the short comparison](wick.md). Step costs,
including the child counts, the linear tests and
the ascents, fit $P^A$. There are at most $(K+1)^2$
choices of join and first error. Both charges of
the mass have the same absolute estimate.

Here is the cancellation in the comparison.
On the first two pairs the only term reaching
the reading has a joining spin contraction
and one uncontracted slot. The external constant
slot and curl lift to constants at every site.
This follows by sampling the zero frequency and
the first derivative on the potential. All other
aliases have higher order zeros. Work on the cover
modulo simultaneous last-cell translations and
fix the first spin position in one cell. Sum over
the first vertex roots. The kinetic multiplier
gives $D(0)=0$. The linear force kills a constant
curl and both divergence stencils telescope.
A first derivative on a constant profile gives
zero. The other factors depend on the spin
position, independent of that first root.
The argument for the additional mass pairing
at order four uses this same zero.

On the last pair the join must be the covariance
of the two linear potentials, leaving both slots
open. Both vertices kill gradients. Use a periodic
tree slice, with $H(e,e')$ the conditional covariance
lifted to the fine edges. It is invariant under
simultaneous last-cell translations with finite
row and column moments at this finite depth.
For the two vertex coefficients $A(o,e),B(z,e')$
on constant spin and profile arguments one has
$$
 \sum_{\substack{o\\\mathrm{roots}}}A(o,e)=
 \sum_{\substack{z\\\mathrm{roots}}}B(z,e')=0 .
$$
For the first vertex use the kinetic zero, the
opposite incidences of the force and the telescoping
derivatives. For the second, opposite edges in
the clover cancel. A lifted affine spin argument
is affine plus a constant by the alias zeros.
Only one vertex changes under such an argument
or a profile moment. Take $o$ in a cell and
$z$ unrestricted. For a change of $A$ first sum
$B$. For a change of $B$ separate the term
$z_\mu B(z,e')$ from the translation kernel of
relative displacements. In this term subtract
the initial coordinate of $e'$ using the zero
sum. The resulting sum in $z$ is translation
invariant. Its image $v(e)$ under $H$ is cell
periodic. Thus
$$
 \sum_{\substack{o\ \mathrm{in\ cell},e\\\mathrm{root,\ edge}}}
   A(o,e)v(e)=
 \sum_{\substack{e\ \mathrm{in\ cell}\\\mathrm{edges}}}v(e)
 \sum_{\substack{o\\\mathrm{roots}}}A(o,e)=0 .
$$
Transpose the covariance for the opposite anchor.
This proves all of (1) since $t^2/g_0^2\le C S_y^2$.
In particular the [two-contact calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/incurl.md)
requires no assumption of distinct mass characters
in this argument.
