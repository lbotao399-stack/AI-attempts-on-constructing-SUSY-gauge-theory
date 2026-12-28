# Relative one-loop coefficient including the coordinate paths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Covariance (1)–(4) and §4](overlap_deletion_covariance_dec28.md)
  **89b056b1ff0df60f4d5663dd315b5c505665f604**.
* [Tree §§1–4](overlap_deletion_tree_dec28.md)
  **44dc7d9495461c004df368a0f6532156cfef6f10**.
* [Green (1)–(5)](overlap_deletion_green_dec28.md)
  **9d63e063d0ffb3567f7f126d66a94dd990c681e0**.
* [Spin history (1)–(6)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Step §§1–4](overlap_window_step_dec25.md)
  **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
* [Stationary §§1–3](overlap_occupied_stationary_dec24.md)
  **be6db9289afcec35ad04616a858153b785a437dd**.
* [Loop (1)–(3)](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.


## 1. The two numbers

On the same cover and step as Tree, use the ideal
stationary conditional gauge covariance at unit
inverse coupling. The following statements are
first-order coefficients in the **covariance**.
They do not impose a smallness hypothesis on an
actual conditional vacuum. Work at the physical
tree tag average, or on a single root-fixing
slice as justified below.

* For the mark apply (2) of Tree. At fixed
  coarse links take the contraction of the homogeneous
  second derivative in the fluctuating gauge arguments
  at stationarity. Include the dependence of the
  covariance itself on the background. Read the
  resulting linear coefficient of the original unit
  curl. Call it $b_F$.
* For the gluino take $S K S^T$ of Tree at zero
  coarse links, with $S$ and $K$ evaluated on the
  **same** fine fluctuations. Read the contracted
  homogeneous quadratic change by Green (5) at
  output momentum and take **one half** of that
  answer. Call it $b_X$. The fractional pole of
  the original flat $K$ is one.

In both operations $S$ has no wave. Write
$U$ for the value of the contracted homogeneous
second coefficient of $L^{-3/2} S$ on a constant
input at flat background, a scalar by color and
the spin-blind rule. It includes the compensating
frame in centered coordinates. Use the same
fluctuation variables for $U,b_X,b_F$.
With $I=\log L/(8\pi^2)$ of Green,
$$
 \boxed{\begin{aligned}
  |b_F-U+\tfrac32 C_A I|&\le C_J,\\
  |b_X-U-\tfrac12 C_A I|&\le C_J,\\
  \left|b_F-b_X+\frac{2}{\pi^2}\log L\right|&\le C'_J ,
                      \qquad C_A=8 .
 \end{aligned}}                                                    \tag{1}
$$
Here $C'_J$ too is fixed before $L$. The first
two estimates are in the joint completion of
Covariance. The difference has the same value on
the physical slice. In particular no estimate of
$U$ separately, uniform in $L$, is used.

## 2. Slice and mean

In the gauge variables use centered coordinates
and the completed covariance of Covariance §1.
At stationary arguments the joint Hessian kills
fine gauge tangents. As in November (9.27),
decompose every joint tangent as a slice tangent
plus a gauge tangent and shift the latter to
complete the square. Since the gauge-completion
map restricts to $G_U$ of (9.8), the projected
Gaussian on the slice has precisely the inverse
slice Hessian. This holds also in a neighborhood
for differentiating the result. For a function
invariant in the joint variables the difference
of the two quadratic readings can therefore
only be its first derivative on the quadratic
coordinate change, averaged in that Gaussian.

For $b_X$ this mean is zero by constant color
covariance. For $b_F$ we spell out the cancellation
at one more external derivative. Choose one tree
per translated cell, with identical choices in
the cells, to express the joint representative
and its slice image. The discrepancy in the fine
links, after undoing the fixed gauge at the input
background, is a tangent with zero flat value
by color. It is covariant under a fixed change
of the background gauge, with the rooted
reprojection on the slice. In detail the group
element reprojecting a perturbed configuration
to the slice is found by fixing the frames and
multiplying tree links from the roots. Under
a fixed fine gauge transformation its old value
is multiplied on the right by the inverse gauge.
Under a coarse transformation it is multiplied
on the left by the corresponding root value
extended through the tree. The joint quadratic
projection in rooted coordinates has these same
laws by (9.26). Consequently, after returning by
the background transformation, its difference
of mean left increments is an adjoint tangent.
In changing from centered to rooted coordinates
the fine variable is unchanged. A resulting
second derivative on the frame contributes
zero to the curl reading since the frame acts on
the value of the mark, zero at flat links, and
its own mean tangent there is zero by color.
Thus the linearized fine mean annihilates
external gradients and is periodic under cell
translations on an affine curl. Exponential
kernels at fixed $L$ permit this test by
differentiation of waves.


For any such fine mean the first derivative of
the mark at identity is a translation convolution
killing a constant potential. Each probability
weight of Tree (2), summed on a fixed residue
class modulo $L$, is $L^{-4}$ since it has a
centered box factor. Hence its average of that
convolution on a period-$L$ array is zero.
Explicitly, if $G_1$ is the linear convolution
and $m$ the mean,
$$
 L^{-4}\sum_{\substack{x\bmod L\\\mathrm{fine\ residues}}}
                  (G_1 m)(x)
   =G_1(0)\left(L^{-4}
           \sum_{\substack{x\bmod L\\\mathrm{fine\ residues}}}m(x)\right)=0 ,
                                                                    \tag{2}
$$
with the symbol at zero on the right.
This proves slice independence for the reading.

The very same argument treats a first derivative
against the one-loop shift of the stationary
mean from the classical cubic, Haar factors,
or changes of local coordinates. For instance
on the tree slice, at fixed coarse argument the
contraction against the cubic by Gaussian
integration by parts is the first derivative
against the inverse slice Hessian applied to
the contracted gradient of the cubic, with
the sign of the exponent. This covector and
the Haar correction are covariant in left slice
coordinates, since each coarse gauge is constant
on the corresponding tree. Both vanish at
trivial links by color. Any covariant quadratic
action correction or analytic scalar density
contributes a mean of the same type. The
stationary background is covariant modulo
fine gauge, so its first-order response to a
coarse gradient is a gauge transform of zero
background. Formula (2) applies. A fermion
scalar differentiated in a massless pair
requires an additional limit argument, given
separately below when used. The argument here
requires only the stationary formal Taylor
coefficients. In particular the tree choices
have not been substituted for the original
measure.

## 3. Path sums

At the origin of the coarse cell let $x$ be
a sampled fine endpoint. Denote the corresponding
probability by $w(x)$, including all $J-1$
boxes, and average over the coordinate orders
of the return path from $x$ to the origin.
The steps between successive sites $z,z'$ of
that path have $d=z'-z$ and $r=z-x$. The
first tangent in the return transport is
$-\operatorname{ad}(a_\rho)$ times $d^\rho$
on the underlying positive bond. For a
negative step this bond starts at $z'$
and the sign is reversed. Moving the argument
of the leading Green terms by one site costs
at most $C_J(1+|r|)^{-2}$ outside the first
two sites. There are at most $C(1+b)$ steps
at distance $\le b$ from $x$, by monotonicity
in the coordinate directions. Thus each of
the following errors summed over a path is
bounded by $C_J$ for the error majorant
$$
            (1+|r|)^{-2}+\mu .
$$
The finitely many near steps use the bounded
coincident estimates of Green.

In leading terms only, discard $r=0$. The
path sum needed below is
$$
 \left| \mathbb E\sum_{\substack{(z,z')\\
                      \mathrm{path\ steps},\ r\ne0}}
                 (d\cdot r)G(r)-2 I\right|\le C_J,                 \tag{3}
$$
where the expectation uses $w$ and the coordinate
orders. Indeed by Taylor's formula for $\log|r|$
each unweighted summand $(d\cdot r)/|r|^2$
differs from $\log|r+d|-\log|r|$ by at most
$C/|r|^2$. The sum thus gives $\log(1+|x|)$
with bounded error, including the zero-length
path. Since $|x|\le C_J L$ and the largest
one-coordinate atom has mass at most $1/L$,
$$
 \mathbb E\left(\log\frac{L}{1+|x|}\right)_+
 \le \frac1L\sum_{\substack{1\le n\le L\\\mathrm{one\ coordinate}}}
                            2\log(L/n)\le2 .
$$
Multiplication by $1/(4\pi^2)$ proves (3).
Signed permutation invariance of these leading
sums replaces $d^\rho r^k$ by one fourth its
trace times $\delta^{\rho k}$ in the Euclidean
coordinates. This reduction is after accounting
for the single-bond placement.

Two further path facts will be used. A rooted
frame differential at the coarse end has
absolute row sum $C_J L$ by Covariance §4.
It is independent of the displacement selected
for the spinor. For $n=1,3$ one has
$$
 \sup_z \sum_{\substack{x\\\mathrm{endpoints}}}
           w(x)(1+|z-x|)^{-n}\le C_J L^{-n}                        \tag{4}
$$
by $w(x)\le L^{-4}$, summing shells through
$C_J L$ and bounding the complement by its
supremum. Also, beyond the first straight
segment,
$$
 \mathbb E\sum_{\substack{(z,z')\\\mathrm{after\ first\ segment}}}
              (1+|z-x|)^{-1}\le C_J.                              \tag{5}
$$
With $m$ the length in the first coordinate
of the given order, monotonicity bounds the
sum by $C_J(1+\log((1+C_J L)/(1+m)))$.
Use the same one-coordinate estimate as for
(3), including $m=0$.


## 4. The curvature coefficient

Take the coarse constant-curl derivative in
the linear stationary representative. The
fine curl is then $L^{-2}$ times the coarse
one. This cancels $L^2$ in (2) of Tree when
using **unscaled fine curl** in Green. The
stationary shift relative to the chosen affine
fine potential is a gradient by Tree §2.

The contribution of the second derivative of
the return transporter times the unvaried
mark is precisely $U$ because the mark vanishes at
zero background and its derivative is the
same constant at every endpoint. Restore the
whole transporter including the rooted frame
in this term. Elsewhere replace the covariance
by $Q_{\rm aux}^{-1}$, treating the centered
frame separately. The cost of this replacement
is bounded by $C_J$ as follows.

* In coarse curl units each of the factors
  in the difference in Covariance (2) supplies
  a regular tangent. The first derivative of
  the mark on it costs $C_J L^{-2}$ by the
  constant-potential zero and regular differences.
  Two derivatives cost the same bound by the
  supremum estimates. With one additional
  smooth background the same bounds follow
  from Tree §2. Each transport differentiation
  costs $C_J$ by the row sums of Covariance §4.
  Inside the contraction each pair of endpoint evaluations is bounded
  by the product of their counting dual norms.
  For a zero moment take a difference in the
  corresponding endpoint before this bound.
  All displacement moments at the mark itself
  are summable. This pays the $L^2$ factor.
  A first frame tangent times the first
  derivative of the mark has the same bound
  for the comparison difference. The auxiliary
  frame identity does not pair with a fine link.
* For the remaining fine covariance, covariance
  under fixed fine gauge transformations permits
  the radial representative of Green centered at
  **each** $x$, after differentiating the full
  transported entry. The argument is at first
  order in the external potential. A gradient changes the background and
  conjugates both tangent endpoints by the fixed
  gauge. The radial potential equals the old
  affine potential plus a constant and the
  gradient correcting its representative.
  At the coarse root keep the corresponding
  frame rotation. It multiplies a zero flat
  color vector. The term $U$ separated above
  is unaffected because the linear curl reading
  is unchanged. This calculation needs no
  gauge change of a physical observation. To check
  the frame term separately use
  $\Phi_y=\widehat\Phi_y c_y(U)$. Under the
  infinitesimal change from one representative
  to the other the left difference on a given
  link conjugates by the gauge at its initial
  site. The differential of $c_y$ can in addition
  change by the derivative of the centering
  rotation. Its flat row has absolute sum at
  most $C_J L$, and the change under a smooth
  unit coarse wave has the same bound, by
  Lemma 9.2 of November. The latter estimate
  suffices, even if the centering rotation is
  field dependent. Alternatively retain the
  frame derivative in the original gauge and
  transform only the two fine slots in its
  expectation. They cost a factor $C_J L^2$
  upon differentiation in fine curl units,
  since the compensating gauge can be taken
  zero at $x$ and has gradient of size
  $C_J L$ on this patch. For the path alone
  the gauge change is exact at its two ends.
  Its rotation at $x$ cancels against the
  rotation of the marked argument. The
  remaining rotation at the root acts on a
  zero flat vector. These calculations apply
  to affine gradients by first differentiating
  the kernel identities on finite waves,
  using the exponential sums at each fixed $L$.

The full second derivative on the mark in this
representative gives $-2C_A I$ up to a bounded
error by Green (2). For a first derivative on
the frame and the other on the mark, apply
Green (1), (4) and the frame row sum. In fine
curl units a background derivative on the frame
itself costs an additional $C_J L^2$, from
the potential bound $C_J L$ on the patch,
against the regular input $1/L$. The product
is bounded because the zero-background covariance
in Green has decay of order three. The centered
to rooted correction uses these same estimates.

For a first derivative on the path and the other
on the mark, any background transport to the
**left** of the varied link multiplies the zero
vector obtained by contracting a bracket against
a color scalar. This includes a background frame
rotation on the left. A background transport
between $x$ and the variation has derivative
bounded in fine curl units by $C_J(1+|r|)^2$.
It is zero on the first straight segment, by
the radial potential. For a reversed link the
order of the background link and its left
tangent may add the single link there, with
the same bounds. Multiply by the zero-background
decay of Green and use (5). These terms therefore
cost $C_J$.

It remains to contract the linear term of
Green (1) with the path. The minus from the
return path and the bracket contraction give
$+C_A$. After the signed permutation average
the coefficient on $F_{ij}$ multiplying
$(d\cdot r)G(r)$ is
$$
 \tfrac12\left(-\tfrac14-\tfrac14\right)
                  +\tfrac14+\tfrac14=\tfrac14.
$$
Hence (3) gives $C_A I/2$ up to a bounded
error. This proves the first bound in (1).


## 5. The fermion coefficient

At a fixed $L$ first extract the external pole.
Flat external columns have principal alias factor
$L^{-1/2}$ at zero in counting-normalized
coordinates and vanish to order $J-1$ on the
other aliases, by Spin history. The fine pole
at $p/L$ has weight $L$, so the fractional
pole is unchanged. The two varied columns
of first order on a single free propagator
give no pole since the conditional covariance has
bounded symbol at fixed $L$ and the one inner
propagator has an integrable singularity.
The second-order column with the other one
flat gives $U$ per end. This term includes
the root, all pairs on the path and every
same-link term. The half trace in §1 leaves
$U$ in the final answer.

For the two variations on the propagator the
two flat external columns allow only the
principal momenta for the pole. In particular
the two internal gauge momenta must add to
zero modulo the **fine** zone, even though
the conditional covariance is invariant only
under cell shifts. For the term with one
variation on each of a column and $K$, the
opposite exterior pole has principal momentum.
After extracting it, the other end is exactly
the probability average in §3 of the single
response computed in Green §3, with the
transport varied once. To justify these
extractions, near each moving interior pole
the nondifferentiated and differentiated
integrands cost respectively $C_L(1+|k|^{-1})$
and $C_L(1+|k|^{-2})$ after amputating the
singular external lines. Use Step §4 before
removing the ball at the pole. A flat
nonprincipal end has its stated high zero,
and there are at most two exterior inverse
factors. At fixed $L$ this also justifies
taking the odd part before the trace in
Green (5).

Here are bounds for the conditional correction
to these two calculations. Use (2) of
Covariance on each cell fiber. With orthonormal
aliases, the fine-fine covariance difference
is a sum of products of two endpoint maps,
each into the $M_v$ ball, and each having
residue evaluation at most $C_J/L$. The
$M_v$ bound for maps alone would not give an
entrywise sum on all aliases. For the latter
we use also their row bounds. If $D_l$ is
the diagonal block of the covariance
difference in alias $l$ at the cell momentum
$p$, Parseval in each endpoint gives
$$
      L^{-4}\sum_{\substack{l\\\mathrm{aliases}}}
                   \|D_l\|\le C_J L^{-2}.                         \tag{6}
$$
Indeed the squared Hilbert–Schmidt norm of
each map is at most $C_J L^4/L^2$ by summing
the squared evaluation bounds over residues
and components. Use Cauchy–Schwarz on the
corresponding alias rows.

For the amputation with both variations on
$K$, the derivative costs $C_J(1+|k|^{-2})$
at internal fine momentum $k=(p+2\pi l)/L$
with centered representatives. This follows
from Tree (5) with the single internal pole.
For $l\ne0$ it is at most $C_J L^2$. For the
principal alias use $C_J L^2(1+|p|^{-2})$
and integrate over the cell zone in (6).
This gives a total bound $C_J$.

For the mixed calculation the open linear
response in Green (3) has norm at most
$C_J(1+|k|^{-1})$. Applied to an endpoint
map of the covariance difference, its
squared Hilbert–Schmidt norm in the whole
cell is therefore at most
$C_J L^4(1+|p|^{-2})$. Average its residue
evaluation norms against $w(x)$. The weights
sum to $L^{-4}$ on each residue, so the
result is at most $C_J(1+|p|^{-1})$. On the
opposite endpoint the path and frame derivative
at any displacement costs $C_J$ by the
regular bound. Their product is integrable
in $p$ with a uniform integral. A term with
a centered frame has the same estimate, with
zero coarse-fine covariance in the reference.
This proves that replacing the joint
covariance by the fine auxiliary one costs
at most $C_J$ in all terms other than the
common $U$.

Use Green (5) for the latter fine propagator
correction, giving $-C_A I/2$ after the half
in §1. For the mixed contraction the rooted
frame derivative costs $C_J$ by Green (4)
and (4) here. On the coordinate path the
two colors give $-\sum_{\substack{X\\\mathrm{color\ generators}}}(\operatorname{ad}X)^2=C_A\,1$
on the adjoint representation, where $X$
ranges over the orthonormal generators of
Gauge §3. The spin trace divided by four
of $\slashed r\gamma_\rho$ is $r_\rho$.
Consequently the leading mixed response
per end is
$$
       \frac{C_A}{2}\mathbb E
         \sum_{\substack{(z,z')\\\mathrm{path\ steps},\ r\ne0}}
                 (d\cdot r)G(r).
$$
The second end has the same real trace by
skewness of $K C^{-1}$, reversal of external
momentum and cyclicity. With (3) the second
bound in (1) follows. The difference is
$-2 C_A I$ within a constant fixed before
the ratio. This is a single-step coefficient.
To use it on the physical measure one must
also transport the local marked fermion
coefficients and account for the actual
kinetic fit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
