# A vanishing quadratic mean for the projected three-hit overlap kernel

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the original law](overlap_repeated_target_dec23.md), the
[incident derivative in (1)](overlap_edge_defect_dec23.md) and
[the donor spin frame](measure_and_chiral.md). The force and
three-gluino parts of the breaking are distinct. This note
concerns the three-gluino part after all three equation hits
are at the anchor and their common color transport is averaged.
It makes no restriction on the support of the gauge integral.

## 1. The projected tensor

For a site $x$ consider the ordered cubic
$$
  \sum_{\substack{\mu\ {\rm axes}\\i\ {\rm orthonormal\ colors}}}
          \gamma_\mu\lambda_x^i
       \big[\lambda_x^T C(\mathcal X_{\mu i}D_m)(x,x)\lambda_x\big].
                                                                    \tag{1}
$$
The original factor out front in $B/g$ is $-g/4$.
The incident variation at $x$ acts by left multiplication
at the outgoing bond and right multiplication at the incoming
one, in the same generator $T_i$. This is exactly the incoming
transport in the definition of $\mathcal X$. Denote by $Y(x)$
any component of the alternating three-slot coefficient of
(1) after averaging a common adjoint rotation of the three
inputs against probability Haar. Equivalently use
$$
 \int R^i{}_l R^j{}_s R^k{}_t\,dg
                  =\epsilon^{ijk}\epsilon_{lst}/6
$$
for the adjoint matrix $R$ of the integration variable,
with the oriented orthonormal color metric. Indeed the sole
copy of the adjoint in the tensor square is the alternating
one, and the squared norm of the volume tensor is six.
This prescription includes each permutation sign of the
three gluino slots. The mixed spin maps $-C^{-1}$ are fixed
external linear maps and can be applied afterwards.
The tensor $Y$ is gauge invariant since the incident color
and the two kernel indices at $x$ all transform at $x$.

For any deterministic $|w_x|\le1$ supported in a fixed
physical box and $1\le h'<\infty$, uniformly in these
weights and the stated masses, we prove
$$
 \boxed{\begin{aligned}
  \left\|a^4\sum_{x\ {\rm sites}}w_x\beta Y(x)
                       \right\|_{L^{h'}(\mathbb P_m)}&=o(1),\\
  \left\|a^4\sum_{x\ {\rm box\ sites}}\beta |Y(x)|
                       \right\|_{L^{h'}(\mathbb P_m)}&\le C_{h'} .
 \end{aligned}}                                                     \tag{2}
$$
Here $\mathbb P_m$ is the full normalized gauge law with
the actual Majorana multiplier. The same statement holds
for the kernel truncated after $\lceil\beta^2\rceil$ terms.
The first assertion involves a **signed** spatial sum. It
does not assert that the pointwise fluctuations of $\beta Y$
tend to zero.

## 2. Hypercubic symmetries of a single series term

Use $H_0$ from [the November frame](plaquette_low_mode_count.md).
For real fields $H=\mathrm{chir}\,H_0$ and
$H^2=H_0^\dagger H_0$. The $n$th nonconstant term of the
[actual series §2](marked_locality.md) is
$$
  (1-m)\,\frac{c_n}{32}\,
    H_0(1-H_0^\dagger H_0/256)^n,\qquad
             c_n=\binom{2n}{n}/4^n,\qquad n\ge0 .                  \tag{3}
$$
The independent scalar term has zero derivative. Write $Y_n$
for (1) projected as above using this term. It is local to a
box of radius $2n+3$ around $x$. For $n<\lceil\beta^2\rceil$
no paths wind and we can keep the spin seam outside this
box. The diagonal block is unchanged by shifting the seam
using real site signs. All symmetries below act on this local
polynomial at the trivial field or on its Taylor coefficients.

Contract the three color indices of the incident derivative
with $\epsilon$ as in §1, temporarily omitting the two spin
factors $\gamma_\mu,C$ and the final spin symmetrization.
This leaves a spin matrix with axis label $\mu$. At identity
it transforms as a vector under signed permutations of the
four coordinate axes, with spin conjugation. Indeed $H_0$
is a sum of scalar second differences and gamma matrices
times skew first differences. Reflection of axis $\nu$
exchanges its two shifts. Conjugation by
$\mathrm{chir}\,\gamma_\nu$ negates $\gamma_\nu$ and fixes
the others. In the marked direction reflection also sends
the outgoing left variation to minus the incoming right
variation and conversely, from
$(e^{s T_i}U)^{-1}=U^{-1}e^{-s T_i}$.
Axis permutations relabel both shifts and marks and act by
the same Clifford conjugation on the gamma matrices. For
instance conjugation by $(\gamma_\mu+\gamma_\nu)/\sqrt2$
interchanges those two gammas and negates the other two,
whose signs can be restored by the preceding reflections.

The sixteen ordered products of distinct gammas form a
matrix basis by trace orthogonality. Parity under reflection
of each axis reads membership of that axis in the product.
Hence a vector of spin matrices fixed in the indicated
sense can have only the form $c\,\gamma_\mu$, with the same
$c$ on all axes. The color volume tensor and the alternating
slot sum symmetrize the three spin slots. The resulting
spin tensor vanishes by
$$
  \sum_{\mu\ {\rm Euclidean\ axes}}
       (\gamma_\mu)^\alpha{}_{(\delta}
                       (C\gamma_\mu)_{\rho\sigma)}=0 .              \tag{4}
$$
For completeness the left side intertwines the symmetric
cube of $(2,1)\oplus(1,2)$ with $(2,1)\oplus(1,2)$ under
the two spin groups. That cube has summands $(4,1),(3,2)$,
$(2,3),(1,4)$ and no copy of either target summand. The
charge is invariant since $\gamma_\mu^T C=-C\gamma_\mu$
implies skewness relative to $C$ for the commutators.
This proves $Y_n(1)=0$ in the actual charge convention.
The same reasoning applies to a signed-permutation-invariant
average of the **quadratic Taylor coefficient** of the
color-contracted spin matrix, since the transformation
laws are linear in the matrix and preserve Taylor degree
in oriented exponential coordinates. That average will
be used in §4. The actual thermal spin measure has never
been assumed invariant under such permutations.

## 3. A quadratic majorant summable over the marked series

The differential of the projected tensor at identity
vanishes. For a variation at any one link it is an invariant
linear functional of its adjoint generator, by simultaneous
constant color conjugation. No such nonzero functional exists.

Let $\rho=1023/1024$. For the original real links,
$|Y_n|\le C\rho^n$ by (3), [marked locality §§1–2](marked_locality.md)
and a fixed-radius Cauchy estimate on the two marked bonds.
The same estimate with a different $C$ holds for small
simultaneous complex logarithms about the identity field.
To see the latter, use the bound in that reference with
room left for an extra complex exponential on the left
or right at the incident link. Taking a smaller fixed disk
makes the sum of generator norms per bond at most $1/2048$,
so the product perturbation is at most $1/2047$ there.
Use inverses for backward hops in this continuation.
The diagonal polynomial only needs the links of its box,
so one can assign identity outside when estimating near
the trivial field.

Gauge-fix that box by ordered coordinate paths from one
corner. Each resulting bond is the boundary product of
its two tree paths and that bond. Moving the last step
through the ordered paths by elementary face moves takes
at most $C(n+1)^2$ moves. Each move changes the unitary
product in norm by the chord of its plaquette. Since
$E_f=1-\operatorname{Tr}U_f/2$, that chord is $\sqrt{2E_f}$.
The largest bond angle after this gauge choice is at most
$C(n+1)^2(\sum_{f\ {\rm in\ box}}E_f)^{1/2}$. Use the shortest
logarithms, with a fixed comparison of angle and chord.
For angles of sufficiently small maximum $\delta$ the
constant and linear cancellations and the Cauchy bound
along the common normalized log direction give
$|Y_n|\le C\rho^n\delta^2$. For larger $\delta$ the
all-field bound already gives this inequality after
increasing $C$. Thus
$$
            |Y_n(x)|\le C\rho^n(n+1)^4
                   \sum_{f\ {\rm in\ box\ at}\ x} E_f .            \tag{5}
$$
All constants are uniform in the gauge support, including
its boundary. No point on a path between distant gauge
components is needed.

For $n<\lceil\beta^2\rceil$ the physical enlargement of
the box is bounded by one eventually. For every fixed
face direction and offset in (5), the absolute sum of
$\beta E_f$ over the given physical box with weight $a^4$
has bounded moments of every fixed order by [clovers (3)](overlap_edge_clovers_dec23.md)
on that one enlarged box. Each face direction has at most
$C(n+1)^4$ offsets. Hence the second expression in (2)
for $Y_n$ is at most $C_{h'}\rho^n(n+1)^8$. Above this
truncation the uniform series tail times $\beta$ tends to
zero, even without (5). This proves the second assertion
and reduces the first assertion to each fixed $n$.

## 4. The mean for fixed radius

Here are the details extending the tilt argument of
[clovers §§2–3](overlap_edge_clovers_dec23.md) to a fixed
component of $Y_n$. Separate real and imaginary parts and
factor out $1-m$, using the fixed coefficient at $m=0$ for
the local polynomial only. Let the link logs be
$-\mathrm i X^i\sigma_i$ in that reference. The quadratic
Taylor polynomial, homogeneous of degree two by §§2–3,
depends only on the linearized curls in its box. Indeed
infinitesimal gauge variation adds a site gradient to
the linearized link variables. Simultaneously scaling
the fields and gauge parameters by a real variable and
taking its second coefficient gives invariance of the
quadratic polynomial under all such additions, because
its linear part is zero. In a rectangular box two link
arrays with the same curls differ by a gradient, obtained
by ordered path summation and elementary square moves.
Thus the polynomial descends to the curl image. Choose
a linear extension of the corresponding bilinear form
to the face coordinates on this fixed finite box. Its
norm is bounded by a constant depending on $n$. On
closed curl data the choice of extension has no effect.

In the tiled comparison of clovers §2 keep a translate of
the observable only when its whole box is retained. For
tile side $\lfloor\beta^{1/32}\rfloor$ the retention frequency
is $1-O_n(\beta^{-1/32})$. Jensen with the reciprocal of
this frequency treats all translates. By (5) and bounded
incidence a sufficiently small real tilt of either sign
in the sum of $\beta Y_n$ is bounded by one quarter of
the internal $\beta$-weighted face energy, for any
deterministic weights of modulus at most one. The same
bad-box cost and open gauge comparison therefore apply.
On the good chart its cubic Taylor remainder costs at
most $C_n\beta d_0^3$ per site, where
$d_0=C\lfloor\beta^{1/32}\rfloor\beta^{-2/5}$
is the log radius in clovers §2. This gives the same
$C_n V\beta^{-1/40}$ error bound as there.

After scaling the logs by $\sqrt\beta$, the quadratic
test is a bounded finite-range quadratic form of the
projected Gaussian curls. Its operator norm is at most
$C_n$ and its squared Hilbert–Schmidt norm at most $C_n V$
by fixed incidence. The Gaussian log moment after centering
costs $C_n Vt^2$ for $|t|\le t_n$, by the eigenvalue bound
of clovers §2. The open and periodic means of the retained
test differ by at most $C_n V/\lfloor\beta^{1/32}\rfloor$
by their projection rank comparison. Each periodic mean
is **zero**. The periodic curl law of the oriented
four-dimensional cube is invariant under every signed
axis permutation around $x$, with the induced permutation
and signs of the link and face coordinates. It is the
orthogonal projection of an isotropic Gaussian onto a
subspace preserved by those permutations. Thus the
averaged second Taylor coefficient is precisely of the
vector type in §2 and (4) kills the corresponding projected
cubic. This step concerns only the periodic Gaussian,
before returning to the massive measure.

Consequently the log moment upper bound is
$C_n V(t^2+\beta^{-1/40})$ in the pure gauge law.
The physical side $d=aN$ satisfies $d^8\beta^{-1/40}\to0$.
Using $t$ of either sign of size $c_n'\epsilon/d^4$
for fixed small deviation $\epsilon>0$ gives an exponential
penalty $c_n''\epsilon^2 V/d^8$. The squared density cost
of [corner pressure (1)](overlap_corner_pressure_dec19.md)
is $o(V/d^8)$ uniformly in the masses. Cauchy–Schwarz
therefore transfers convergence in probability to the
original law. The absolute moment bounds in §3 imply
convergence in every fixed $L^{h'}$ by Hölder with order
$2h'$. Summing with the tail bound of §3 proves (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
