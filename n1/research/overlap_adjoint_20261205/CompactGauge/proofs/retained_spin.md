# The spin equation on the whole retained state

## Transposing a deletion onto a retained column

Let $\nu_{i,N}$ denote the output at observation level $i$
in [the joint integral](source_limit.md), with the full
exterior vector before evaluation. Initially work on one
simple reference and use no other marked inputs. For
$\mathcal E_1$ of [the microscopic calculation](microscopic.md)
and $0<\epsilon<1/6$ we prove
$$
 \|\nu_{i,N}(Z\mathcal E_1(f))\|_{\rm TV}
          \le C_{\epsilon,i,D_0}\|f\|_{C^1} x_N^{-1/6+\epsilon}.
                                                                    \tag{1}
$$
Here TV uses the Hilbert norm of the exterior coefficient
and total variation of the measure, including the history
to level zero. A separated-point equation alone leaves
this norm undetermined.

Apply the first deletion of [the two rows](deletions.md)
to a word on the output, retaining the field independent
link measurements. By the [source substitution](frame.md)
one column is deleted. After transposition the initial
spin matrices, with a free adjoint index at the deleted
site, are
$$
              P_\pm(1-D)C^{-1}(G P_+)^T .
$$
Indeed $((1-D)C^{-1})^T=-(1-D)C^{-1}$, with the
additional minus for a deleted physical pair.
In this formula $G$ has its site argument at the
clover, where the spin test is evaluated. First move
that spin test back as a constant in the lifted chain.
The two spin transition signs on that chain cancel.
All ordinary spin slots use the original signs.

Anchor the even marked coefficient at the free color
site. Take the supremum in this root of the regular
norm of [the step](step.md) with six derivatives, two
moments, cover exponent two and the required finite
reserves, retaining the assigned exceptional value
norm. Divide by $t_s$ at level $s$ and denote the
result by $|\cdot|_s$. There is no numerical extraction
on the free color. Let $T_s$ here be the actual linear
transfer on this increment including $L^{1/2}e^{z_s/2}S$
on the free index, with the wave $z_s$ of [the fit](fit.md)
and the column of [the relative calculation](relative_log.md).
The measurement unit $t_s$ is outside the operation.
Write $P$ for the linear curl reading in unscaled links
at zero ordinary slots. Then
$$
 |P A|\le C_j |A|_{s+1},\qquad
 |T_s A|_s\le C_j |A|_{s+1},\qquad
 |T_s A|_s\le(C_j/L)|A|_{s+1}\quad(PA=0).                        \tag{2}
$$
The first two inequalities allow arbitrary dependence
on the color root. The last requires the zero on the
whole linear tensor at every root.

For (2) start with the [one-child bound](columns.md)
at one specified displacement. The new anchor is at
most $2j$ coarse steps from the old one. The factor
on its path before wave change is $L^2$ times a
probability, with no extra sum over children. Include
the actual path, the root frame and their guards, with
the negative copies for the changed masks, before
choosing the short radius. All unmarked hits, failures,
long inputs, wave and curved errors have cost
$L^{-j-2}$ before the $L^2$ by the same delay as
there. An open pair costs $C_j L^{-3}$, a contracted
one satisfies the stronger bound in [the step](step.md).
At zero ordinary slots a flat value vanishes by color.
The linear differential kills gradients, so the affine
potential and the remainder cost $C_jL^{-2}$ and
$C_jL^{-3}$. In a second differential remove a constant
in either argument by the gauge identity at the passive
root, at a further weak factor on a commutator. Two
remaining differences and all higher derivatives are
within $C_jL^{-3}$. These are the anchored estimates of
[the retained transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_deletion_transfer_dec28.md)
with $t_{s+1}/t_s\le1$. On the translation invariant
constant-test channel the plus reading has multiplicity
one, since the spin target is $1+[2,0]$. On the minus
output the target $[1,1]$ permits no curl. This uses the
[finite-group computation](line.md), and $D(0)=0$
leaves the clover coefficient unchanged.

## The marked term with its induced pair

On a constant interval of index and spin weight use
the stationary tree $G_s$ of [the relative logarithm](relative_log.md),
initialized by the clover at its upper endpoint.
Take increments around that stationary point in
a fixed tree slice. For $F=L^{1/2} S G_{s+1}$ let
the subscript $[k]$ mean homogeneous degree $k$ in
the fluctuating increment. Write $A$ for the positive
classical action and $W$ for the unscaled log density
including the Jacobian, stationary loop and occupied
displacement at zero correction. With unit inverse
Hessian as covariance and $B$ the external link field,
take
$$
 Q_s^G=\left[{\mathbb E} F_{[2]}+
      {\mathbb E}\big(F_{[1]}(W_{[1]}-A_{[3]})\big)\right]_{\deg B\le1}.
$$
In the quotient of Gaussian moments the second-order
weight times $F_{[0]}$ cancels. $Q_s^G$ has zero and
two ordinary slots. Read the curl only after pairing
the ordinary slots of an increment with the physical
empty bra on the stationary ket and dividing by the
stationary empty reading in the flat Taylor germ.
Call this linear test $\mathcal R_s$. Take auxiliary
antiperiodic meshes, then the cover limit. If
$\mathcal T_s^G$ is the stationary transfer through
degree one in $B$ including the pairings, then
$$
 \mathcal R_s\mathcal T_s^G H=\mathcal R_{s+1}H,\qquad
 \mathcal R_s Q_s^G=b_{F,s}.                                       \tag{3}
$$

For the first statement use preservation of the bra
by the substitution and the principal affine lift
of the curl. The test is bounded in the rooted
exponential norm with moments. A pair contains at
most one free pole with regular ends, and the linear
response at most two poles at $k,k+p$. A momentum
derivative costs at most
$$
 C'_j\{(1+|k|^{-2})(1+|k+p|^{-1})
              +(1+|k|^{-1})(1+|k+p|^{-2})\}.
$$
Bound by inverse cubes at the two poles. The integral
over either ball of radius $\delta$ is $O_j'(\delta)$
also when they meet. The undifferentiated bounds
use inverse squares summable on the antiperiodic
mesh by shell count. Cut out the two balls before
differentiating. The derivative of the cutoff costs
$C/\delta$ on the same annulus and the error still
tends to zero. The first variation of the stationary
wedge has only a scalar and a pair, by differentiation
of its columns. Thus after this pairing the mean shift
in $Q_s^G$ uses the actual fine empty weight, including
the two-slot term. The linearized shift kills gradients
by gauge covariance and its value at zero vanishes by
color. The analytic or once differentiable symbol of
this linearization therefore kills constants. On an
affine coarse potential only a cell-periodic response
remains. The linear curl convolution annihilates its
mean, and the path weights average uniformly on residues.
The root change multiplies the zero flat value. This
proves the second equality in (3), including the change
to the joint gauge completion, as in [the pair
test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_deletion_pair_dec28.md).

Start with zero at the upper end. Through first external
order solve
$$
 H_s'=\mathcal T_s^G H_{s+1}'+
                   (Q_s^G-b_{F,s}G_s)/\beta_{s+1}.
$$
Then $\mathcal R_s H_s'=0$. The exponential length
norm with two moments of its flat pair is bounded
by $C'_j/x_s$ since the inherited multiplier is
$C_j L^2 L^{-3}$. For the linear pair there is an
additional $L^{-2}$ on the unmatched curl after
completion by projected transports. The generated
terms have bounded sums by the differentiated graph
and slice estimates. For the zero-slot linear part
use (3) to bound the direct curl by the pair bounds
and then (2) on its zero-reading excess. This proves
the same $C'_j/x_s$ estimate there. Realize
$G_s+H_s'$ by the short projected stencil, denoted
by $D_s'$ for this calculation, with the cut errors
and masks of [the tangent calculation](tangent.md).
Then $|D_s'|_s\le C_j,\ |P D_s'-1|\le C'_j/x_s$
since $C'_j h_s^2/(x_s t_s)$ is small after delay.

## Error and wave on one interval

With $\eta_s=1/(x_s\sqrt{S_{x_s}})$ the required
transfer estimate is
$$
 \left|T_sD_{s+1}'-
 (1+z_s/2+b_{F,s}/\beta_{s+1})D_s'\right|_s\le\eta_s .             \tag{4}
$$
Here are details about the spare powers. The regular
correction $E_s$ of the fitted step satisfies
$\|E_s\|+h_{s+1}^2|z_s|\le S_{x_s}^{1/32}/x_s$
on the constant intervals. Indeed the bound before
enlarging to $w_s$ in [the integrated step](step.md)
and [the two resets](fit.md) is
$$
 (C_j/L+p_s g)\|E_{s+1}\|
        +C'_j(1+b_s)^{C'_j}g^2+p_sg^3,\qquad g=x_{s+1}^{-1/2}.
$$
Use the outgoing weight after either reset. Their
extra factors are bounded by the pre-ratio constants
since the short boundary correction costs
$e^{A m}(q_f+e^{-A m})\le2$. The same estimate
holds at a break with its own larger constants and
the weight reduction. Take the inherited factor
below $1/4$ and the delayed pure polynomial below
$S_{x_s}^{1/64}$, including the initial fourth-order
collar residual.

In the step with one mark, omit temporarily the
division by $t_s$. For $q$ classical vertices of
degree at least three and $k$ contracted pairs,
connectivity requires $k\ge q$. Retain terms with
external degree $u$ satisfying $u+2(k-q)\le3$.
At $k=q$ these are the stationary substitution.
For example at affine center with classical residual
$R$ and inverse quadratic part $C$ the shift through
third order on a mark $F$ gives
$[F-F_a C R_a+F_a C R_{aa} C R_a]_{\le3}$ since
$R_a$ starts at two. At $k=q+1$ the same translation
to stationary coordinates gives exactly $Q_s^G$.
The two Taylor calculations agree by translation
on the fixed finite slice, differentiating with
the bound by half its positive Hessian on a smaller
chart. The remaining terms through the homogeneous
degree of $H_s'$ are its stationary transfer.
The local moment majorant of [the step](step.md)
on the connected list with one mark now costs
$p_s g^4$ on the rest. Each further retained
derivative is normalized by its own weak factor.
Lifts of stationary kernels, profile tails and
mask discrepancies fit this bound by their spare
exponential. In taking tag covariances subtract the
common root-fixed stationary term first. Only overlapping
inspections remain with polynomial cost in $1+b_s$.
This uses the common fine frame on the uncut lists.
For an actual $E$ or active wave increment the remaining
covariance uses the linear fluctuation of the mark.
Subtract its deterministic value at fixed tags and
bound the first absolute Gaussian moment, with cost
$C'_j(1+b_s)^{C'_j}g(\|E_{s+1}\|+|z_s|)$.
Large covers beyond $(1+b_s)^2$ use the spare cover
exponent. No extra derivative on $E$ is needed.
After dividing by $t_s$ both errors are $o(\eta_s)$.
The passive wave is $e^{z_s/2}$, giving (4).

For the wave computation use only the positive
two- and four-slot **comparison** $W_s$ of
[the tangent](tangent.md) at identity. Write $w_s^p$
for the test defining $b_X$ on its linear variation
of the centered covariance at
$p=\pi(1,1,1,1)/n_s$ with the two signs.
Then
$$
 |w_s^p|\le C'_j/x_s,\qquad
 z_s/2=-b_{X,s}/\beta_{s+1}
        +(w_s^p-w_{s+1}^p)/2+O(\eta_s).                            \tag{5}
$$
In this formula $p$ denotes the corresponding smallest
diagonal momentum at each endpoint. The remaining
internal pair on the four-slot word costs the
antiperiodic sum of $1+|k|^{-1}$. The two external
poles have even product, so their signed difference
gains $C'_j(1+D)|p|$ from the regular ends and phases
at greatest distance $D$. This proves the bound with
the two position moments. On the incoming comparison,
the response is $S\,\delta K\,S^T$. The principal
alias multiplier squared is $L^{-1}(1+O_j(|p|^2))$,
and the momentum $p/L$ is the fine test. Other aliases
have the high zeros of [the history](history.md).
Thus the term is $w_{s+1}^p+O'_j(1/(n_s x_{s+1}))$.
On the wave derivative the test gives $1+O'_j(1/n_s)$.
On the generated second-order coefficient it gives
$2b_{X,s}+O'_j(1/n_s)$, since the empty first
derivative vanishes by color and the empty second
derivative cancels in the ratio. The error is the
cell-width sum of $C'_j(1+|k|^{-2})$ away from
the cells meeting the pole, whose own cost is
$C'_j n_s^{-3}$. The external difference uses
two bounded derivatives of $\tau K(\tau v)$ on
the ray $p=\tau v$ at zero. Include the estimate
$h_s^2|z_s-\zeta_s|\le x_s^{-11/8}$ of the tangent.
This proves (5) on the tails. In this construction
$n_0$ need only exceed $x^{1/8}$. For the mesh bound
$n_s\ge x_s^{16}$ use $n_s=D_0 n_0 H_s$ and the
logarithmic growth of $x_s$ to start after a fixed
finite prefix. Pay (2) on that prefix.

## Product and arbitrary profile

Divide each step in a constant interval by the
multiplier $\lambda=1+z_s/2+b_{F,s}/\beta_{s+1}$
of (4), within $1/4$ of one. Write $A=aD'_{s+1}+R$
with $a=P A/P D'_{s+1}$ and $P R=0$, and similarly
$a',R'$ for the divided output. From (2),(4)
$$
 |a'-a|+|R'|_s\le C_j\eta_s|a|+(C_j/L)|R|_{s+1}.
$$
The opposite spin type uses just the last bound.
Take $C_j/L<1/8$ after the coordinate changes.
The sum of $C_j\eta_s$ converges by comparison
with $1/(x_s(1+\log x_s)^2)$. The sum of
$|\lambda-1|^2$ is bounded by $C\sum_{s\ge0}
 x_s^{-3/2}$ over the levels, by delay. In the
logarithm the $w_s^p$ terms in (5) telescope.
By (1) of [the relative calculation](relative_log.md)
the remaining term at step $s$ is
$$
 \frac{-2\mathcal C\log L_{s+1}/(8\pi^2)+O_j(1)}
             {\beta_{s+1}} .
$$
Choose $L(j)$ so this numerator error is at most
$\log L(j)/(1+j)$ before choosing the slot weights.
Over $i\le s<r$ one has
$$
 \sum_{\substack{i\le s<r\\\mathrm{steps}}}
       \frac{\log L_{s+1}}{\beta_{s+1}}
        =\frac{8\pi^2}{3\mathcal C}\log(x_r/x_i)+O(1).
$$
Indeed $x_{s+1}-x_s=B_g\log L_{s+1}$ and the deviation
of $\beta_s$ from $9x_s/11$ costs
$C(1+x+(1+\log x_s)^{.01}+x_s/(1+\log x_s)^{30})$
by [the centers](history.md) and [the radii](fit.md).
After division by $x_s^2$ this is integrable. The
right-sum errors from squared relative increments
are summable too. On ramps, breaks and endpoint
conversions include their total log cost per index
among the finite delayed constants. Require growth
past the cube of the entrance $x_s$ on each plateau.
There are then at most $C(1+\log\log x_r)$ indices
and the total extra log cost is at most
$C(1+\log\log x_r)^{11/10}$. Any fixed initial
set of indices has bounded cost. The remaining
numerator errors cost an arbitrarily small multiple
of $\log x_r$ after increasing that initial set.
Thus on constant profiles, allowing all the
changes of index inside the product,
$$
 |T_i\cdots T_{r-1}|_{r\to i}
         \le C_\epsilon x_r^\epsilon(x_i/x_r)^{2/3}.              \tag{6}
$$
The exponent is $2\mathcal C/(3\mathcal C)$.
On arbitrary root-dependent inputs use just (2)
with bound $C_\epsilon M_{i,r}^\epsilon$.

For an arbitrary smooth test write $f_s$ for the
value at the level-$s$ color root. Replacing the
initial clover address by $f_N$ costs
$C'_{J_N} a_N\|f\|_{C^1}$ by the chain moment.
With $f_{s+1}$ at the previous root the error
relative to $f_s$ times the transferred increment
costs $C_j a_s\|f\|_{C^1}|A|_{s+1}$ since the
displacement is at most $2j a_s$ and (2) holds
at each chosen displacement before averaging.
Lift with the antiperiodic sign before taking
the difference. Apply (6) down to the first
difference and the unrestricted estimate
thereafter. At fixed $i$ this gives at most
$$
 C_{\epsilon,i}\|f\|_{C^1}x_N^{-2/3+\epsilon}
 \left(1+\sum_{\substack{s\ge i\\\mathrm{levels}}}
       a_s M_{i,s}^{1/4}(1+x_{s+1})^2\right).
$$
The sum converges by geometric decrease and
$x_{s+1}=x+B_g\log H_{s+1}$. For the deletion
the actual prefactor is $2Z/(ht)$ and one must
remove $M_{i,N}^{1/2}$ from the artificial column
weight in (6). By (4) of [the absolute calibration](bare_limits.md)
this costs at most $C_{i,D_0}\sqrt{x_N}$. There are
finitely many retained words, roots and choices
of deleted letter at fixed $i,D_0$. Each remaining
word is evaluated on the same transferred state.
Sum the marked coefficient in the original packing,
using the vacuum and unmarked estimates of
[the joint limit](source_limit.md) with one
division. This proves (1) for the full exterior
variation. It uses neither a pole expansion in
the actual fluctuating background nor the
vanishing of a product containing a field equation
on an incident support.
