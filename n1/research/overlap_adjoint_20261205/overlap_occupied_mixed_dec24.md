# The mixed gauge and occupied cumulant gives the full stationary displacement

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16, C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the [integrand](overlap_occupied_integrand_dec24.md) through
**8f15c87e6345ca37f1adbeaf83f4353275a12f79** and
[November §14.1, (14.6)–(14.9)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
In the localized gauge construction the center of the
Gaussian is the center of an affine square. Its quadratic
term need not be the stationary quadratic term. For the
fermion graph their difference matters already at the
order of two external gauge arguments.

## 1. An ideal calculation with an exterior coefficient

Set the incoming regular and exceptional corrections and
the trial wave to zero. Work first in the unrestricted
Taylor calculation at the identity, at fixed tree choices
on the finite torus. Use the positive sign of the exponent
in integrand (1), including its compensating kinetic term.
Denote this additive unscaled expression by
$$
 W(a,B)=I_s-I_{s+1}+\log\lambda_0-\log\lambda_0(1,1)
                           +u_{f,s}S_{\rm cl,s}+D_0 .                \tag{1}
$$
The coarse links are $e^B$, the fine links $e^a\overline V(e^B)$
as in (14.6). All terms here are unmasked. The scalar
part has zero constant and linear terms by color invariance.
The degree-two exterior part $D_0$ has zero constant by the
free end identity. Use $W_1,W_2$ for the homogeneous
terms in **link logarithms**, working in the even formal
exterior algebra before evaluation. This is possible since
$D_0$ uses the actual complementary-to-occupied matrix
entries, without a choice of occupied basis.

Write $S(a,B)$ for the unscaled classical gauge action
including the block penalty, $A_{\rm id}(0)$ for its
fine slice Hessian and $C_{\rm id}(0)=A_{\rm id}(0)^{-1}$.
The Gaussian center from (14.6) is
$\bar a_{\rm id}(B)=a_{\rm lin}(B)+\nu_2(B)+O(B^3)$
in homogeneous Taylor degree. The stationary fine response
has linear part $a_{\rm lin}$ and quadratic part
$$
     a_2(B)=-C_{\rm id}(0)\partial_a S_3(a_{\rm lin}(B),B) .         \tag{2}
$$
In this formula and below the covariance acts on a
covector to give a vector in the real slice. Derivatives
with respect to the fine argument alone are denoted by
$\partial_a$.

Put $B=\epsilon b$, $a=\epsilon u$ and replace the inverse
coupling in the formal calculation by $\epsilon^{-2}$.
At first order use $c=a_{\rm lin}(b)+Z$ in place of $u$,
with $Z$ a centered real Gaussian of covariance $C_{\rm id}(0)$.
The residual interaction of (14.7) is
$R_{\rm int}=S-A'_{\rm base}-E_{\rm aff}$.
Its first positive-action coefficient is
$\varphi_1=(R_{\rm int})_3(c,b)$ at order $\epsilon$.
Write $\mathbb E$ for the Gaussian expectation at fixed
tags and $\operatorname{Cov}(F,G)=\mathbb E(FG)-\mathbb EF\mathbb EG$.
There is no conjugation.

Compare the **positive** logarithms of the formal integrals
with and without $e^W$, through order two, after the common
flat scalar. Their difference has coefficients
$$
 \begin{aligned}
  &\mathbb E W_1(c,b),\\
  &\mathbb E W_2(c,b)+(\partial_a W_1)\nu_2(b)
    -\operatorname{Cov}(W_1(c,b),\varphi_1)
       +\tfrac12\operatorname{Cov}(W_1(c,b),W_1(c,b)).                \tag{3}
 \end{aligned}
$$
Indeed the first exponential coefficient is $W_1-\varphi_1$.
At order two take the mean of the second coefficient of
the exponent and add half the variance of the first.
The shift in the Gaussian covariance in (14.8) has zero
effect on the mean of a linear polynomial. The shifted
mean produces the second term of the second line of (3).
The Haar and gauge loop terms of order two cancel in
this difference. The computation uses only finite
Gaussian moments.

For the mixed covariance, Gaussian integration by parts
gives
$$
 \begin{aligned}
 \operatorname{Cov}(W_1(c,b),\varphi_1)
   &=(\partial_a W_1) C_{\rm id}(0)
                         \mathbb E\partial_a(R_{\rm int})_3(c,b)\\
   &=(\partial_a W_1) C_{\rm id}(0)
                  \partial_a(R_{\rm int})_3(a_{\rm lin}(b),b).
                                                                        \tag{4}
 \end{aligned}
$$
The extra expectation of the term quadratic in $Z$
would be a color invariant linear functional on each
slice link, hence is zero. This uses the full color
Gaussian at fixed geometric tags. Expanding
$\partial_a E_{\rm aff}(\bar a_{\rm id}(B),B)=0$
to quadratic degree gives
$$
 \partial_a(E_{\rm aff})_3(a_{\rm lin}(b),b)
                       =-A_{\rm id}(0)\nu_2(b).
$$
Therefore the shift in (3) minus (4) is exactly
$(\partial_a W_1)a_2(b)$. With the bilinear second
derivative $\partial_a^2 W_2$ contracted against
the covariance, the two lines of (3) reduce to
$$
 \begin{aligned}
    &W_1(a_{\rm lin}(b),b),\\
    &W_2(a_{\rm lin}(b),b)+(\partial_a W_1)a_2(b)\\
    &\quad+\tfrac12\mathbb E[\partial_a^2 W_2[Z,Z]]
        +\tfrac12\mathbb E[((\partial_a W_1)Z)^2].                   \tag{5}
 \end{aligned}
$$
The last two terms have no external $b$. The last one
can have four exterior legs. It is part of the correction,
even if its projection on the vacuum at one field vanishes.

## 2. Rooting the comparison

For a graph coefficient keep its first output site and
second endpoint. For the scalar root the logarithm at the
diagonal of the Gram logarithm before summing. Keep each
incoming scalar at the parent of its root. In (5) use
the same rooting for the mixed term, applying (4) to
each rooted $W_1$ against the **whole** cubic. The
self-covariance is rooted at its first occurrence. The
trace and nontrace formulas have the uniform rooted
bounds of stationary (4); assigning a fine root to its
parent costs at most $L^4$.

One can make the scalar match of stationary §4 rootwise.
Indeed its generated and inherited degree-two arrays
were formed at these very roots. Use for the subtracted
unit metric the actual rooted quadratic rows of the
gauge base, including the diagonal direct term and
the square of its transported row. Their summed quadratic
action is the same. At zero momentum their common
moment is
$$
          \tfrac12\{c_d\,1+\ell(0)^\dagger\ell(0)\}
                   =\tfrac12\,1
$$
by §7.3 of the manuscript, with $\ell$ here the curvature
row of that section. Base both arguments of a square
at its own row root. The two radii have the exponential
bounds of the two rows. Orientations can be averaged
with the actual transformed roots and path shifts on
**both** sides of the comparison. For a displaced
plaquette in the inherited row use the representation
in stationary §4, subtracting the identically zero
ordinary moment before substitution. The gauge root
is unchanged by the substitution. Winding arguments
also keep their root. These choices give (1) of stationary
as equality of rooted scalar jets with their indicated
centers. For rotations exchanging bands one may first
average complete transformed Gram expressions for the
logarithm. Their sums agree by stationary §2; assign
the diagonal trace of each transformed expression
to its transformed root. Use that same choice to
construct the retained scalar. Invariance of each
rooted stationary trace under a root-fixing change
of fine tree follows by conjugation of its site block.
The thermal winding error is still exponential in the
side by stationary §5.

It follows that the linear term and the $b$-dependent
quadratic term in (5) vanish for periodic spin and cost
$C_L e^{-c_L n_s}$ in the thermal rooted coefficient sums.
No condition of gauge-field flatness away from the
Taylor calculation has been inserted. The terms
independent of $b$ in (5) have bounded rooted sums
with connected exponential weights at fixed $L$.
For the first, contract the two slots of a differentiated
rooted kernel against the exponentially summable
$C_{\rm id}(0)$. For the second, attach the first
differentiated kernel to a covariance, sum its other end
and attach the second differentiated kernel using its
site-hit bound. All three factors have a common
smaller positive rate by stationary §3. These sums
are for the actual kernels, so there is no factor
of the torus volume at a fixed root.

## 3. Tree tags

In taking the logarithm **after** averaging the tree
tags there is also a covariance of the conditional
means. For the ideal mixed term it vanishes: the
conditional mean of the whole first gauge coefficient
is independent of the tree by (14.9), and the first
stationary graph is independent of the tree by the
root-fixing gauge argument. In the self term each
conditional mean is itself independent of the tree.
This argument does not replace the covariance of two
actual localized summands by zero. For the localized
calculation one needs the following stability estimate.

Suppose a list of localized first coefficients at a
fixed root, summed there over its internal labels,
has conditional mean differing from a tag-independent
coefficient by at most $e^{-c_L b_0}$ in absolute
Taylor coefficient sum, uniformly in the tags. Here
$b_0$ is the window size. If each summand reads only
a ball of radius $C_L b_0$ and the second family has
a polynomial bound in $b_0$ per root, the covariance
of the first sum with the second family, summed
over the second root, is at most
$$
                  C_L(1+b_0)^C e^{-c_L b_0}.
$$
For disjoint tag windows the covariance is zero and
the remaining roots number at most $C_L(1+b_0)^4$.
Subtract the tag-independent coefficient at the
first root, then use the triangle inequality on the
two pieces of each covariance. This only needs
independence of the geometric tags across disjoint
windows. In the short smooth sector the repairs
are inactive. The same argument applies to the
self term. Indicator changes in making these local
sums must retain their corrections, as in (14.3).

The cancellation in (5) is the one needed for a bound
of order $g^2$ times a polynomial in the window size,
where $g=\beta^{-1/2}$. Replacing the affine center
by the stationary one just in the expectation of $W$
and still including the mixed covariance would count
the same shift twice.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
