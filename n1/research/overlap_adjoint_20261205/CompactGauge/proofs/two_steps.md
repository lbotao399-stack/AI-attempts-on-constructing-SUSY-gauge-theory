# A quantitative second application with the original conditional data

## The input to the next step

Use [the original measure](finite.md) with $0\le m\le1$, even
terminal extents, spacing $a$ and the fixed collar in
[fiber.md](fiber.md). Use widths three and nine and a fixed jet
order $k\ge5$. We give a two-step theorem. A useful representation
of the first output keeps the conditional integral, including its
field and link coordinates, alongside its evaluated coefficients.
The second operation acts on the current variables alone. The
conditional representation is used to estimate that operation.

Precisely, the input at width three consists of the following data.

1. The full coefficient measure on the current links $U_3$ and field
   $\chi_3$, with a presentation by disintegration on fine Haar
   fibers of the [normalized kernel](block.md). Store all tags, all
   intermediate contacts, the fine parameter list and all choices
   of real frames in this presentation. The stored measure must
   push to **exactly** the given coefficient measure.
2. Use a fine presentation with the kinetic, chart, cutoff and
   stationary bounds of [fiber.md](fiber.md) for $b=3,9$ on the
   same support. Its free scalar, Haar and plaquette factors are
   [the exact factors](integration.md). One may include additional
   even source activities in the fine presentation with weighted
   rooted deviations at most $a_*/32$ after each of the two coordinate
   substitutions, using the smaller common radii below. For the
   physical input this additional list is empty. No smallness
   hypothesis is imposed on a separately re-exponentiated remainder
   of the evaluated first density.
3. In the evaluated presentation keep the support and the numerical
   budgets below, including extracted parameters and remainder.
   Keep all omitted collars on their owners. After extraction
   reassemble the full measure before integration, with the indicated
   coarse labels. Neither the extracted marginal part nor the
   connected expansion on a good set alone is the input.

This is a normed presentation of the actual density. Two presentations
with the same pushforward give identical next coefficients. In
particular inversion of conditioning or a pointwise inverse of the
first output is unnecessary. The following disintegration identity
and bounds establish the hypotheses for the entire first output,
without a closure claim for arbitrary independently assigned effective
actions.

## Disintegration and the second square

Write $\mathcal B_3$ for actual Haar integration at fixed triple
products and the fermionic kernel of width three. At fixed retained
links the free Haar coordinates are the first two links of each
triple and all unretained links. In the next step the product of
three such triples is fixed. The eight free coordinates on this
line consist of six internal ones and two free triple products.
Solve each last link by left translation, and then the third triple
product by the fixed terminal product. Equivalently the first
eight fine links have product probability Haar. This is an equality
of disintegrations on the compact group, valid with every gauge
multiplier. Away from these lines the same triangular changes
remove the now unconstrained products. Per final cell the number
of free link variables before tree gauge fixing is

$$
        81\cdot 320+320=4(9^4-1).
$$

Tree gauge fixing leaves $3(9^4-1)$ free current coordinates of
dimension $d$ and $9^4-1$ orbit variables. In the second estimate
use the one based tree at width nine. If the first presentation
used trees of width three, undo them with their stored Haar orbits
first. This preserves also noninvariant coefficients and the
determinant-one spin action. The actual mean paths have not changed.

With $Q_9=Q'Q_3$, integrate the intermediate field at fixed fine
links, retaining a left tag for every one of its coordinates.
The precision before charge is $3+Q'^T Q'$ and its inverse is
$(1-Q'^T Q'/4)/3$ since $Q'Q'^T=1$. The conditional mean and
ordered covariance are

$$
 \frac{Q_3\lambda}{\sqrt3}+\frac{\sqrt3}{4}Q'^T
       (\chi_9-Q_9\lambda/3),\qquad
 -\tfrac13(1-Q'^T Q'/4) C_3^{-1}.
$$

The scalar factors leave $K_9$ with $c_9=4/9$ by the unit integral
and the composed mean. All changes have even integration dimension.
Hence coefficientwise, with these tag substitutions understood,

$$
       \mathcal B_3(\mathcal B_3\rho)=\mathcal B_9\rho .
$$

The equality is between **full** outputs. At finite boxes the
disjoint expansions and their jets are absolutely convergent with
the recorded reference bounds. One can first undo an extraction
and sum them, then apply compact Fubini. A difference between the
two coordinate choices only changes the variables under this
integral. In particular the gauge-field-dependent entries of the
first logarithm are not frozen at their value on a new saddle.
Every first interaction, including the fourth and higher degrees,
is integrated by this equality. Tags on products or ordered
derivatives at the intermediate step follow by coefficient
selection and differentiation of this same identity.

## Numerical input and output tests

Here are sufficient budgets and a recipe for fixing their constants.
Use the smaller gaps $c=10^{-5}$, weight exponent $10^{-9}$ and
lengths $32,64$ for the two fermion kernels in [fiber.md](fiber.md),
and common smaller radii in [lift.md](lift.md). The supported
coarse face and free log radii are at most $b^2\epsilon,4b^2\epsilon$
respectively, zero outside the former domain. At the next input
$b=3$ they are $9\epsilon,36\epsilon$. At the next output they
are $81\epsilon,324\epsilon$. All represented surrounding face
chords must be at most $10^{-6}$. Impose these inequalities on the
larger chart **before** the first integral. The Hessian interval is
$[h/2,2H]$ as in fiber.md with the minimum lower bound and maximum
upper bound over the two finite sets of switch words. Use $M>2H$
in the whitening polynomial.

For specificity the following choices turn the small-deviation
conditions into finite tests. In the network series use a remaining
exponent $\sigma$ in the original cell count after spending half the
bounds on rooting and derivatives. Take $D_J$ the maximum number of
cells in a dependency neighborhood of a whitening mark, at least
one. Use $s=a_*=\min(1,\sigma)/(8D_J)$, reducing $\sigma$ first
to account for the fixed bounded paths. Take $p_0$ one plus the
maximum short-factor intersection degree. Choose the first $J$
for which $16p_0\max_{ij}\|(E_J)_{ij}\|<1/2$ and the weighted
rooted residual sum of [fiber.md](fiber.md) is at most $a_*/64$
at both widths. For an explicit norm test for a Gaussian
exponential with exponent bounded by $\delta |Y|^2$ on $l$
independent standard coordinates one may use

$$
 \|\exp(\delta |Y|^2)-1\|_{8p_0}
 \le \delta
 \left(\prod_{j=0}^{8p_0-1}(l+2j)\right)^{1/(8p_0)}
 (1-16p_0\delta)^{-1-l/(16p_0)} ,
 \qquad 16p_0\delta<1 .
$$

This follows by $|e^x-1|\le |x|e^{|x|}$ and the Gaussian radial
integral. Apply with the two endpoints only for a residual pair.
The test succeeds since $D_J,p_0$ grow polynomially and the
residual row norm decays geometrically. For a uniform bound at
small periods count repeated incidences in the covering ball.

Use the saturation choice of fiber.md so varying fermion exponentials
cost at most $a_*/64$ at field radius two. Choose the Taylor cutoff
so $8p_0 C_J\delta_0<1/8$ with the maximum third-order remainder
bound over the two compact local charts, including the row sums of
the two whitening matrices. The [short factors](integration.md)
other than residuals now have individual $L^{8p_0}$ deviations
bounded by $B g+B e^{-u/g^2}$ for $g=\max g_0$. Here $B,u$ may be
computed with the following choices. For the Lipschitz changes
use the suprema of first derivatives on the saturated chart times
the absolute row bounds and the $8p_0$ Gaussian length moment.
For a cubic remainder use $C_J$ times the $8p_0$ norm of
$|Y|^3 e^{C_J\delta_0 |Y|^2}$. For a cutoff first varying at
$|Y|=v/g$ use $2^{l/(16p_0)}$ and $u=v^2/(32p_0)$ by the
quarter-square tilt. Take the sum of those upper constants and
one for $B$, and the minimum $u$ for the cutoffs. These are
finite-dimensional positive numbers determined before the volume.
Let $I$ bound the sum of $e^{(s+2a_*)|X|}$ of short labels through
a root. Require

$$
 I B(g+e^{-u/g^2})\le a_*/32 .
$$

Use the same incidence test for the rough events of integration.md
at their enhanced radius, requiring at most $a_*/32$. Choose the
tag radii so the remaining constant-in-free-variable tagged
exponentials have rooted sum at most $a_*/32$. Finally reduce
the jet radius $\rho\le1$ so the sum of all positive-order
charges through $k$ is at most $a_*/32$. For a polynomial
$\sum_{\substack{1\le j\le k\\\mathrm{jet\ orders}}}B_j\rho^j$
of nonnegative majorants take
$\rho\le a_*/(32(1+\sum_{\substack{j\\\mathrm{jet\ orders}}}B_j))$.
The $B_j$ are the marked inverse-tree and local Gaussian bounds
at a reduced spatial exponent. Use the same rule for the tag
charges at a radius with absolutely convergent exponential
series. Positive order is bounded by its radius times the sum
at one, or by the radius ratio at another fixed positive radius.
This order of choices leaves the physical collar fixed for all
jet orders. The total, even including the additional input budget
$a_*/32$, is at most $3a_*/16<a_*/4$.

The two applications of the rooted-tree inequality of integration.md
give disjoint sum at most $a_*/4$ at $s+a_*$ and good logarithm
deviation at most $a_*$ at $s$. For
$R=\delta/(g A)$ with $A$ above both whitening row bounds the
marked rough-site factor at radius $e^{R^2/32}$ costs at most
$2^{d/8}e^{-R^2/32}$. The good logarithm error costs
$a_* e^{-R^2/32}$ and each coarse rough face at threshold
$\theta$ keeps the factor $e^{-c_b'\theta^2/(2g^2)}$ before
the logarithm. Unselected collars have modulus at most one and
all replacements record their omissions. Restore the exact
scalar and quadratic in integration.md. If $E$ is $a_*$ plus
the sums of the reference jet majorants, the bounds for every
extracted entry and the exact complement are

$$
 B_{\rm read}=2E(1+1/s)+2dE\rho^{-2}
              +48l_{\max}d^2 E\rho^{-4},\qquad
 E+N_*D_* B_{\rm read}
$$

with the local representative sum $D_*$ and full entry count
$N_*$ of [extraction.md](extraction.md). Retain the degree
tail $(h_0/2)^j E$ at $h_0\le2$ for $j\ge3$ and the $O(g^2)$
fourth coefficient there by the two-mark bound. On the full
image retain the unlogged bounds with all scalar factors.
These are also the budgets in item 3 at width three. The second
integration uses exactly the same tests at nine by disintegration,
including the same original source measures. No small norm is
inferred for a ratio at a zero of the first marginal.


## Sources at zero mass and the physical divisor

For clarity fix an absolute row-sum budget for [the square-sum
estimate](fiber.md). Take
$U=2\cdot10^5((1+e^{-10^{-9}})/(1-e^{-10^{-9}}))^4$
for the block row and column bounds on $G_b$. Each $Q$ or
transpose costs at most $81$ in block sums. All mean and
noise maps before the last square are obtained by a sum of
at most four products of at most four such factors with
scalar coefficients at most three. For instance the displayed
intermediate conditional mean uses $Q_3,Q'$ and $Q_9$.
A simultaneous scalar entry bound on absolute row and column
sums of the joint quadratic is

$$
 B_0=(1+4d)\,10^6(1+81)^{12}(1+U).
$$

Indeed each block of the final exponent comes from the retained
quadratic, one such affine substitution into $M_b$, two into
$G_b C^{-1}$ or the explicit noise. There are at most four
slot lists. Expanding those products uses fewer than $10^6$
terms including scalar coefficients and at most twelve path
factors per term. This very loose bound is uniform at $m=0$.
The joint coefficient variation at coordinate radii $r$ before
terminal integration therefore costs at most
$\exp(B_0\|r\|_2^2/2)$ in the lifted body units, even after a gauge
pushforward. It includes the original ordered minors.

For each external tag $p$ take rows $f_{p,h}$ on retained
widths $h=1,3,9$ up to the current terminal width $b$.
Use componentwise envelopes and require for each of the two lists

$$
 \sum_{\substack{p\\\mathrm{tags}}} r_p
 \left(\sum_{\substack{h\le b\\\mathrm{widths}}}
                   (ah)^4\|f_{p,h}\|_2^2\right)^{1/2}\le R_0 .
$$

Ordinary rows use $(ah)^{5/2}f_{p,h}^T\chi_h$, summed in $h$.
The squared norm of their substituted radii is at most $9aR_0^2$.
The equation rows before $D_m$ have stack $F$ with entries
$\sum_{\substack{h\le b\\\mathrm{widths}}}
(ah)^{3/2}\sqrt h\,f_{p,h}^T Q_h$. With equation tags $\xi$ shift
$\lambda$ by $s=C^{-1}F^T\xi$ and every integrated intermediate
field by $T_h s$. Evaluate the terminal polynomial at
$\chi_b+T_b s$. The noise kernels are unchanged and
$s^TC D_m=-\xi^T F D_m$ cancels the linear insertion. The remaining
constant cancels exactly the self-correction
$-\xi^TFD_m C^{-1}F^T\xi/2$. The ordinary shifts give the mixed
upper entries $v_p^T C^{-1}v_q$ with
$v_p=\sum_{\substack{h\le b\\\mathrm{widths}}}(ah)^2 Q_h^T f_{p,h}$.
By coisometry the absolute mixed exponent costs at most $3R_0^2$.
Retain all shifts of spectators. For terminal coordinate radii
of counting norm at most $S$ the resulting estimate is

$$
        \exp(B_0(S^2+9aR_0^2)+3R_0^2)
$$

in the same lifted units. The inverse translation can cost
$\sqrt{3/a}R_0$ in counting norm. Thus this translation is
kept as data, not absorbed into unshifted uniform radii. Local
contact and stencil operations of [products.md](products.md)
are finite sums of these coefficient tests with their stated
weights. Their distribution limits there used a narrower mass
window. No positive lower mass is used in this square completion.

Final Berezin translation removes the shift. The scalar becomes
exactly $Z_m$ of [finite.md](finite.md) by the kernel identities.
Excess equations give zero on the linear lists and the balanced
part costs at most $e^{3R_0^2}$ **in physical units**, including at
zero mass. For $m>0$ allow in addition the ordinary exponent cost
$3aR_0^2/(2m)+14aR_0^2$ by the mean-row bound, the three width
noise blocks of norm at most one, and Cauchy over widths. At zero
every residual coefficient is the original saturated minor. The
boxwise comparison of [the temporary mass](finite.md) applies
before or after the exact pushforward. We have used no uniform
absolute inverse estimate at zero. The stronger normalized
small-mass surplus is a separate test.

All substitutions intertwine gauge changes including component
transport. Undo the exact noise exponential and apply the fine
contact correction as in [the retained-scale identity](block.md).
This yields the sector phases of [index.md](index.md), the mass
term and the **negative** terminal left divergence in block.md.
The same argument with varied kernels gives [the bare identity](ward.md)
with all contact derivatives. The calibrated kinetic and current
entries remain measured parameters with their entire remainders.
This proves the two applications with a common collar and a single
conditional presentation. The width-nine gap has not been used
at any larger width.

