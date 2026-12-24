# The Wilson series with nonlinear patches, rays, corner paths and plaquette readings

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14.2, C18, D01.2–D04.2, D06.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the physical law](wilson_zero_volume_target_dec24.md),
[series (1)–(4)](wilson_zero_volume_series_dec24.md),
[patch (1)–(4)](wilson_zero_volume_patch_dec24.md) and
[mixed (1)–(3)](wilson_zero_volume_mixed_dec24.md)
through **0ff800e5d200ea681d57948fd16673fde32bb078**.

## 1. The joint limit in variation

Let $M^*(W)$ be the matrix of integrals in mixed (3) on the
common graph of mixed §2. Use the same finite lists of
geometries and local functions, with arbitrary finite or
countable sets of spin profiles bounded in $C^1$ on the fixed
box. For scalar tags $y_l$ commuting with all tags, also use
a finite menu of the invariant functions $F_l$ of patch §3
with uniformly bounded $C^1$ profiles $w_l$. The corresponding
readings are
$$
   u_l=a^4\sum_{x\ {\rm sites}} w_l(ax)F_l(X_x),\qquad
   u_l^*=\mathbb E_{\rm G}F_l\int w_l(X)\,d^4X .
$$
The $X_x$ here are the scaled plaquette arrays and $X$ is a
physical position. Retain ordinary products of the scalars,
including repeated labels. Use the coefficient variation of
series §1, multiplying also by the product of the scalar radii
to their respective powers in each term. All radii together
sum to at most $R$, arbitrary but fixed. For $1\le q\le4$,
uniformly in these choices and $0\le m\le1/2592$, $i\ge j$,
$$
 \boxed{\displaystyle
   \frac1{Z_1}\int\left\|
       e^{\sum_{l\ {\rm scalar\ tags}} y_l u_l} Z
        -p\,e^{\sum_{l\ {\rm scalar\ tags}}y_l u_l^*
                         -\xi^TM^*(W)\zeta}
               \right\|_{r,q}\,d\mu_{\rm g}\longrightarrow0 .}       \tag{1}
$$
All lifted supports and paths must fit with the margins of
mixed §2. The list of singular labels on the second term is
empty. The part with at least one mark has bound $C_R a\beta^q$.
The part containing a mark $\le b_1/\beta$ has bound
$C_R e^{-c\beta^2}$. These statements allow the original
sharp labels and retain the determinant phase before grouping.

Indeed take the common event in patch (2) for a fixed integer
power sufficient for all squared column norms and all scalar
readings. This works since the union of the patches has at
most $C a^{-4}$ faces of bounded multiplicity and
$\beta|\boldsymbol q_f|^2\le2\beta E_f$. On this event all
column norms and scalar readings are bounded by one fixed
constant independent of the lists. On its complement a
deterministic bound for all of them is $C\beta^l$ for some
fixed $l$. By series §3 the cost of this complement in (1)
is at most
$$
           C_R e^{C_R\beta^l}\exp(-c a^{-4}/\beta^{k-1})
$$
with a fixed integer $k$, by Cauchy–Schwarz and the divided
second moments there, increasing $l$ as necessary. This is
smaller than $e^{-\beta^3}$ eventually. On the common event
use series (1) and then telescope the two remaining
exponentials. The cost of the latter is at most
$$
    C_R\left(
        \sum_{l\ {\rm scalar\ tags}} r_l|u_l-u_l^*|
       +\sum_{i,j'\ {\rm mixed\ tags}}
                   r_i r_{j'}|M_{ij'}-M_{ij'}^*(W)|\right)
$$
after division by $p$. The expectations vanish uniformly by
patch (4), mixed (3) and Riemann integration. In particular
the choices of profiles in (1) precede integration. Exhaust
the lists and apply the estimates at $2R$ to get a factor
$2^{-n}$ for total degrees greater than $n$ in every bound,
including an error tending to zero times that factor in (1).

Push the signed coefficients onto the common graph. By mixed
(2) replace the vacuum there by product probability Haar $dW$,
since all limiting entries are bounded on this whole product.
The convergence in the resulting joint variation permits
arbitrary Borel tests of modulus one or less on the graph
and marks. In field order with $k$ equations preceding $k$
ordinary insertions and any list of additional scalar
insertions, the limit is
$$
     (-1)^{k(k-1)/2}
       \det [M^*_{i,k+j'}(W)]_{1\le i,j'\le k}
             \prod_{l\ {\rm scalar\ insertions}} u_l^*\,dW .          \tag{2}
$$
The unequal fermion counts give zero. For (2) move the $2k$
left tags through the fields, giving $(-1)^k$ which cancels
the $k$ minus signs in the exponential. Ordering the ordinary
tags after the equation tags gives the displayed sign.
Repeated scalar derivatives remove the corresponding factorials.
Shared segments use a single variable with inversion under
reversal and Haar convolution under subdivision.

For a smooth joint profile $\Phi$ of $b'$ inserted positions
the error is $o(1)\|\Phi\|_{C^{6b'+2}}$ at fixed degree and
geometry. For $b'>0$ use the tensor Fourier expansion with
fixed cutoffs of [clover limits §1](wilson_clover_limits_dec23.md).
Each maximal frequency $J$ costs at most $C(1+J)^{b'}$ in
the product $C^1$ norms. The shell has at most
$C(1+J)^{4b'-1}$ modes and integration by parts gives
$(1+J)^{-6b'-2}$. Thus the same error is summable.
In a term of (2) integrate independently over the scalar
positions and the common positions of the paired insertions.
This also proves compatibility on overlaps of finite lists,
including across different resolutions. The assertion holds on
every admissible fixed physical cube as the spacing decreases,
and on every joint sequence with physical volume tending to
infinity. No relative speed of the two limits is required.

## 2. A contact between an individual face, a clover and its polar factor

For a fixed increasing spatial plane $12$, let $x_f$ be the
Gaussian color vector of the negative quadrant leaf with
the orientation of that plane, $u=x_f/|x_f|$ off zero,
and zero there. Use $Y$ for the clover array and $P$ for its
row polar factor as in [planes (1)](wilson_clover_planes_dec23.md).
The one-color variance of $x_f$ is $1/2$ by integrating
$(u_1+u_2)/\sum_{\rho\ {\rm axes}} u_\rho$ in that note,
where $u_\rho=4\sin^2(k_\rho/2)$ is the Fourier weight.
The four oriented leaves have equal covariance with their
average $Y_{12}$ by reflecting either in-plane axis. Both
orientation signs change together. Thus this covariance per
color is $\kappa$. Every other clover column has zero
covariance with $x_f$ by reflection of an axis in the other
plane absent from $12$. Consequently
$$
   \mathbb E_{\rm G}(Y_{12}\mid x_f)=2\kappa x_f,\qquad
   \mathbb E_{\rm G}(x_f\mid Y)=Y_{12},\qquad
   \operatorname{Cov}_{\rm G}(x_f\mid Y)=(1/2-\kappa)1 .
$$
Using the three-dimensional density $\pi^{-3/2}e^{-|x_f|^2}$
gives $\mathbb E_{\rm G}|x_f|=2/\sqrt\pi$. The $u,Y_{12}$
block of the color metric in (2) is therefore
$$
 \boxed{\displaystyle
       \begin{pmatrix}
         1&4\kappa/\sqrt\pi\\
         4\kappa/\sqrt\pi&3\kappa
       \end{pmatrix},\qquad
       3\kappa-16\kappa^2/\pi>\kappa(3-8/\pi)>0 .}                 \tag{3}
$$

The full Gram matrix for $u,Y_{12},P_{12}$ is strictly
positive definite. The last two are independent as vectors
in real Gaussian $L^2$ by planes (1). The first has strictly
positive conditional variance given $Y$, since $0<\kappa<1/2$.
Moreover $\mathbb E_{\rm G}(u\cdot P_{12})>0$. In fact,
conditionally on $Y$, the mean of $u$ is a strictly positive
multiple of $Y_{12}$ almost surely. For nonzero $Y_{12}$,
align it with the first axis. Reflect the first coordinate
of $x_f$ across zero and pair the two half-space integrals.
The density on the positive half is strictly larger than its
image and the transverse components integrate to zero. Now
$Y_{12}^T(YY^T)^{-1/2}Y_{12}>0$ almost surely. These mixed
entries require the same local Gaussian and are lost by
independently sampling the different types.

## 3. Symmetry and reflection

Translations move all sites, grids, anchors and graph segments
together. For an exactly aligned grid take the translated
origin with that grid. For the subfamily consisting of the
clover array, measurable functions of it in mixed §2, rays
and polygonal observations one has continuous rotation
covariance of the limiting readings. A proper rotation acts
on $Y$ by its right two-form action, on its functions by
change of argument, on the spinor by the spin lift and on
every geometric label by rotation. The centered Gaussian on
the eighteen entries has covariance $\kappa1$, the spin
lift preserves $C^{-1}$ and all equal-anchor and segment
identifications are preserved. For general lattice patches
and the nested prescriptions the same proof works with
lattice symmetries taking the patches and prescriptions to
their images. No continuous two-form transformation of an
individual quadrant leaf is inferred from (3).

Use the antilinear reversal $\Theta$ on positive words with
a fixed margin as in [radial reflection §1](wilson_radial_reflection_dec23.md).
Require also every cell path and connector in such a word
to lie in the same positive region. Use the actual reflected
paths and patches on the negative half, so each half
separately obeys the preceding estimates by the change of
variables. In particular the reversed grid need not use a
new lower corner. The intervals in the two halves have
disjoint supports. The two sets of graph variables are
independent in (2) by (1) of mixed, using private runs in
their own halves. There are no mixed contacts between
opposite halves and no equation correction across them for
small $a$ by range one. For $S=-C\gamma_0$ the identity
$S C^{-1} S^T=-\overline{C^{-1}}$ cancels the reversal sign
of each pair. Reflection invariance of the curl projection
gives conjugation on the scalar and common local factors.
Writing $s(F)$ for the limiting reading including the graph
integral, one obtains
$$
     \lim \langle(\Theta F_i)F_j\rangle
                =\overline{s(F_i)}s(F_j) .                          \tag{4}
$$
This includes the cross terms of the three families,
the scalar insertions, polynomial growth on the patches,
and smooth joint profiles separately in the two halves.
The empty word has norm one. The quotient of this limiting
positive form has dimension one. Equation (3) is a contact
calculation and supplies no separated interaction.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
