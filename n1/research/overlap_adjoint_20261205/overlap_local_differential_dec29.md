# Differentiating one of the sixteen local columns on the fitted law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
Input [6358d958ed7fe00b5da360548487d2c9ba5e6bc5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6358d958ed7fe00b5da360548487d2c9ba5e6bc5).

Keep the assumptions of [Frames](overlap_frame_contacts_dec29.md).
Use the fitted massless SU(2) adjoint Majorana half-overlap, periodic
gauge field, four antiperiodic spin axes, smooth collar, positive
exponent, original orientation, trivial imposed center, zero angle,
all saturations and one signed normalization. Use the actual selected
schedule. The statements about propagation use the hypotheses of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16,
118–120. Only the first differential of one specified column is taken.

## 1. Rank loss

At a fixed site use the columns of
[Moments §2](overlap_spectrum_moments_dec25.md), with the original
negative spatial faces and the zero values at rank loss. For the
fine spacing $a=a_N$, write $y=x_N$, $M=a_0/a$, $g$ for the bare
coupling and $\beta$ for the coefficient in the spatial columns.
Here $g^{-1}+\sqrt\beta\le C\sqrt y$. In this section only,
integrate the finitely many bonds of the stencil by product
probability Haar. Write $X$ for any one unit left link derivative
in [Ward §2](ward20_current_and_defect.md).
For every column $h_v$ without its spin profile,
$$
       \|h_v\|_\infty+\|Xh_v\|_{L^p}\le C_p(1+\sqrt y),
                         \qquad 1\le p<2 .                         \tag{1}
$$
Here $Xh_v$ is the distributional derivative. It is the ordinary
formula on the full-rank set with no additional measure. Any
fixed bounded spin coefficients may be restored. The same bounds
hold for the norm of the full array of first derivatives, using
the supplied invariant metrics. That norm is a gauge singlet.

Indeed use the two negative plaquettes of
[Spatial §2](overlap_slice_target_dec23.md), writing their
unscaled vector parts as $u,v'$ in the convention
$q_0 1-i\boldsymbol q\cdot\boldsymbol\sigma$ there.
Each has a private link. Conditional on all other links they
are independent uniform points on the unit three-sphere. Write
$$
 r=|u|,\qquad n=u/r,\qquad
 w=v'-n(n\cdot v'),\qquad s=|w|,\qquad m=w/s .
$$
The three frame vectors are $n,m,n\times m$. Positive scaling
of the two inputs disappears. Projection onto two orthonormal
coordinates of a uniform point on the three-sphere gives uniform
area on the unit disk. Indeed the squared projected length is
the ratio of one sum of two independent squared standard
normals to that sum plus a second independent copy, hence uniform
on $[0,1]$, with uniform angle. Thus for $0<\eta<1$,
$$
  {\mathbb P}(r\le\eta)\le\eta^2,\qquad
  {\mathbb P}(s\le\eta\mid u)=\eta^2\quad(r>0).
$$
The actual derivatives are
$$
 Xn=(1-nn^T)Xu/r,\quad
 Xw=(1-nn^T)Xv'-(Xn)n^Tv'-n(Xn)^Tv',\quad
 Xm=(1-mm^T)Xw/s .
$$
The cross product takes both derivatives. On $rs>0$ the
three bounds are at most $C/(rs)$, even when the chosen link
occurs in both plaquettes. The two conditional estimates give
$\mathbb E(r^{-p}s^{-p})<\infty$ for $p<2$. Multiply the frame
by cutoffs of $r/\eta$ and $s/\eta$ zero through one and one
from two, with bounded first derivative. The differentiated
cutoffs on their transition regions obey the same $C/(rs)$
bound. Dominated convergence on values and derivatives gives
(1). Setting the product to zero where the first cutoff vanishes
avoids defining $s$ at $r=0$.

For [the row polar factor](overlap_clover_target_dec23.md)
take the array of six *unscaled* clover columns $F$ of Ward §2.
Its polar factor is unchanged by division by $g>0$. Let
$\sigma$ be its least singular value, the minimum of
$|F^T n|$ on the unit color sphere. In each increasing plane
$\rho\sigma'$ take the positive $\sigma'$ bond based at
$v+\hat\rho$. In the four loops of that plane it occurs just
in the first one, and in no loop of the other five planes.
The six loops so selected are conditionally independent Haar
when all other links are fixed. In the generators
$T_i=-i\sigma_i/2$, the contribution of one loop is
$\boldsymbol q/2$, since the clover uses $(U-U^{-1})/8$.
For each fixed unit $n$ one projection of $\boldsymbol q$ has
density $(2/\pi)\sqrt{1-x^2}$ on $[-1,1]$. The other leaves
give fixed offsets. Thus
$$
 {\mathbb P}(|F^T n|\le 2\eta)\le C\eta^6,\qquad
 {\mathbb P}(\sigma\le\eta)\le C\eta^4.                          \tag{2}
$$
For the second inequality use $\|F\|\le 2\sqrt6$ and a net of
mesh $\eta/(2\sqrt6)$ on the two-sphere with at most $C\eta^{-2}$
points, obtained by disjoint caps of half that radius.

At full rank write $F=DP$, $D=(FF^T)^{1/2}$ and $PP^T=1$.
Put $A=(XP)P^T$. Differentiating gives
$$
 A^T=-A,\qquad DA+AD=(XF)P^T-P(XF)^T,\qquad
 XP=AP+D^{-1}(XF)(1-P^TP).
$$
In an orthonormal eigenbasis of $D$ the middle equation divides
by a sum of eigenvalues at least $2\sigma$. Consequently
$|XP|\le C/\sigma$ in the Euclidean matrix norm. The cutoff
argument of the preceding paragraph works with $\sigma/\eta$,
using the Lipschitz bound
$|\sigma(F)-\sigma(F')|\le\|F-F'\|$ on every link flow. A
Lipschitz cutoff is absolutely continuous there, with derivative
bounded almost everywhere by its Lipschitz constant. Integration
by parts along the flow and Haar invariance therefore suffice.
In this case (1) holds even for $p<4$. The unnormalized
columns themselves are smooth with the bound in (1).

## 2. One integrable coefficient at the first step

Use [Borel (1)](overlap_spectrum_local_dec25.md),
[Restricted §2](overlap_joint_schedule_local_dec26.md) and
[Components §§2–5](overlap_occupied_components_dec24.md).
Allow **one** designated marked stencil at a prescribed site
with its value bounded by a nonnegative invariant function $k$
of those fixed links with finite product Haar norm $\|k\|_{3/2}$.
The same argument applies per site before the per-anchor sum.
Use its tensor slots with their original covariance and full
support. The occurrence can contain a bounded number of raw
letters, with both ordered sublists of
[Pairs §2](overlap_local_pairs_dec28.md). All other stencils
in that coefficient still use their value bounds. Then the
first-step estimates on this coefficient hold with an additional
factor at most
$$
                           C_\epsilon M^\epsilon\|k\|_{3/2}         \tag{3}
$$
for any $\epsilon>0$. The small loss is incurred **once**.
This includes a singlet $k$ inserted by itself. The statement
uses polynomial dependence on $y$ and fixed-index constants
controlled as in [Step (3)–(4)](overlap_schedule_step_dec26.md).
Here and below sufficiently late cutoffs may depend on the fixed
list.

To prove (3) use the retained choices of November Lemma 11.1
(pp. 145–147). In particular the integration on p. 146 is first
the Gaussian marginal conditional on tags and frozen variables,
then the reference tags and **product Haar** on the frozen
variables. Predictor likelihoods are in the integrand.
At fixed choices, on the regular non-tree arguments of the
designated stencil retain all its hard protectors. In their
charts the density of the regular argument list relative to
product Haar is bounded above by
$$
                        C_L y^{3d'/2},
$$
where $d'$ counts just those bonds and $L$ is the first ratio.
Indeed the marginal covariance in Lie coordinates before
scaling by $y^{-1/2}$ has eigenvalues bounded below by $c_L$
by Lemma 10.6. The mean is arbitrary in this estimate. The
chart Jacobian and its inverse are bounded on the protected
support. This is a marginal of bounded dimension, regardless
of the dimension of the rest of the component. For the frozen
coordinates the reference law already has density one.

In this last product integral one may take tree bonds equal
to one. For fixed tree tags, a rotation to the slice fixing
its roots sends product Haar on all fine bonds to identity on
the tree and independent Haar elsewhere. Condition on the tree
bonds first to see this on the remaining bonds. Since $k$ is
invariant, its integral to power $3/2$ on this slice is its
original integral. The argument also works for a forest, by
extending the finite calculation over the unused bonds. Apply
these bounds on each selected assignment before summing the
weights of the assignments. Drop further indicators in this
positive integral. All other seed, smooth, tag and mask factors
will use their original bounds separately.

More precisely, in the proof of (12.5) on pp. 152–153 take
Hölder on the **joint** marginal, frozen and reference-tag
law. Keep the pointwise factors outside. Use reciprocal
exponents
$$
                 \frac23+\frac14+\frac1{24}+\frac1{24}=1
$$
on $k$ with its protectors, the product of Gaussian ratios,
the joint tail indicator and the polynomial factors, respectively.
The ratio estimate is still (10.27) at fourth moment. The tail
rate of (12.4) is reduced by a fixed factor. The pointwise seed
estimate (11.5) is unchanged. In the six differentiated orders
hold the Borel arguments as in (12.6). On return to Gaussian
coordinates (12.7) has degree at most twelve. Its twenty-fourth
moment to the power $1/24$ has the same polynomial type by
Lemma 10.6 and the dimension bound there. As in the table
on p. 155 keep exponentials of differentiated ratios in the
fourth-moment factor and only the fixed additional polynomial
in the last factor. The spare cover pays all support powers.
Only the regular case takes these derivatives.

Thus the extra cost on this component is at most a fixed
polynomial in $1+y$ and the delayed constants times
$\|k\|_{3/2}$. Use a square-zero source on the occurrence and
extract its coefficient. There is at most one such component
in any nonzero term. All rooted sums, including sums starting
at a different designated occurrence, are those of Borel §1
and Restricted §2 after decreasing the one radius. One can
first truncate the stencil and pass in the integrated norms
by applying the same bound to its tails. No derivative of
the singular stencil with respect to a coarse link was used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
