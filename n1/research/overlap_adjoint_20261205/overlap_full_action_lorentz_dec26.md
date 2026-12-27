# Analytic continuation of rotations on every compact positive product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D12 and F07.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Angular (1)–(3)](overlap_full_action_angular_dec26.md)
  **c8fba3ce8c9d555f1e94685377ab3d878ab79918**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Symmetry (1)–(7), §§7 and 9](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Rotations §§1 and 6, (26)–(28)](overlap_rotations_dec26.md)
  **85f13a2f3805d247d5966581607b14f31523f1a6**.
* [Projection to the current multiplet, Lemma 1, Proposition 2, (7), (8), (11)](overlap_higher_projection_dec26.md)
  **b10f9f6848ef295404d57761261cc4d8e24e401d**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

## 1. Positive support cones

Keep the four-space functional of Covariance,
with all its hypotheses. In particular this is
the common massless SU(2) adjoint Majorana
overlap, spin antiperiodic on all four axes,
periodic links, trivial center background,
with the original saturated hierarchy and
its one vacuum. The microscopic limit at each
period precedes the selected volume limit
with vacuum energy density zero.

Use the space $\mathcal H$ of Positive energy
via the onto isometry of Covariance §4. Write
$[v]$ for the class of $T^\circ(v)$ there.
The compact joint test and all the allowed
internal coincidences are included in $v$.
A rotation acts on lists by the ordinary law
of Angular §1. This uses the spin action on
the representatives, with all their multiplicities.
We construct the unitary Lorentz action directly,
including the common neighborhood for the
continuation of the local operations in Rotations
§6. No growth estimate in the number of fields
will be used.

For each $c>0$ take the span $\mathcal D_c$ of
lists represented strictly in the cone
$$
               x_4>c|\mathbf x|
$$
at every position, with compact support there
and with the vacuum included. This is a dense
subspace. Every compact positive list is in this
cone after all sufficiently large forward time
translations. A vector perpendicular to the span
therefore pairs to zero with $e^{-tH}[v]$ for
all sufficiently large $t$ for each such list
$v$. Analyticity for $\operatorname{Re}t>0$
and continuity at zero prove the assertion.
Here $H\ge0$ is the generator of the time
semigroup in Outer. The space $\mathcal D_c$
is invariant under that semigroup, so it is
a core for all positive powers of $H$ as in
Positive energy §3. The union over $c>0$
is the full compact domain $\mathcal D_0$
of that note.

Let $K=\operatorname{Spin}(3)$ be the subgroup
of space rotations and let $\vartheta$ be the
automorphism of $\operatorname{Spin}(4)$ induced
by reflection of the time coordinate. For
small rotations $g$ write $[gv]$ whenever
the rotated support stays in the open positive
half. For $w,v$ in the cone,
$$
  \langle[w],[gv]\rangle
       =\langle[\vartheta(g)^{-1}w],[v]\rangle .                     \tag{1}
$$
Indeed rotate the whole product by $g^{-1}$
in Covariance (1) and use reflection
intertwining. The identity is required only
when both displayed pairs have positive-side
representatives. In particular $K$ acts by
unitaries, strongly continuously by the test
seminorms. The scalar products of moving
representatives are smooth in the angles as
long as their supports remain on their own
sides. This follows from the compact
distribution bounds, including after all
finite substitutions. Smoothness of the class
in norm follows as well, since profile
differentiation has a limit in every test
seminorm on a common compact set and the
norm squared is a continuous form.

## 2. Uniform radius for imaginary rotations

Take a unit spatial direction $\mathbf n$.
Let $R_t$ be the lifted time-space rotation
in this direction, using the sign of
Projection to the current multiplet §1:
$$
    (x_4,\mathbf n\cdot\mathbf x)\longmapsto
    (x_4\cos t+(\mathbf n\cdot\mathbf x)\sin t,
        -x_4\sin t+(\mathbf n\cdot\mathbf x)\cos t).
$$
Thus $\vartheta(R_t)=R_{-t}$. Put
$r=\frac18\arctan c$. For $|t|\le 4r$ all
cone supports remain in the open half.
If $[v]=0$ for a cone representative,
$\|[R_t v]\|^2=\langle[v],[R_{2t}v]\rangle=0$
when $|t|\le2r$. This proves descent on
the cone for these angles. For the real
parameters in this range set
$$
          f(t)=\langle[v],[R_t v]\rangle .
$$
Equation (1) gives
$\langle[R_s v],[R_t v]\rangle=f(s+t)$
when the three positions in angle are
admissible. In particular $f$ is real, and
for $|u|\le 2r$ and $l\ge0$ we have
$$
       f^{(2l)}(u)=
          \left\|\left.\frac{d^l}{dt^l}[R_t v]
                         \right|_{t=u/2}\right\|^2\ge0 .            \tag{2}
$$
Differentiate before setting the two angles
equal. Taylor's formula through degree $2l+1$
at $2s$, at the two arguments $2s\pm r$,
has nonnegative remainders by (2) at $l+1$.
Adding and keeping just the order $2l$ gives,
for $|s|\le r/2$,
$$
  \left\|\left.\frac{d^l}{dt^l}[R_t v]\right|_{t=s}\right\|^2
       \le (2l)!\,r^{-2l}\,
              \frac{f(2s+r)+f(2s-r)}2 .                            \tag{3}
$$
The last mean is bounded uniformly over
$\mathbf n$ and $s$ by compactness for the
fixed test. Since $\sqrt{(2l)!}\le2^l l!$,
the vector Taylor series at zero converges
to $[R_t v]$ for real $|t|<r/2$ by the
derivative remainder bound. Its analytic
radius is at least $r/2$, independent of the
list, its degree, and its test.

For use in the group law we also need the
three parameters together. For real $\mathbf z$
let $R(\mathbf z)$ be the exponential of the
linear combination of the three time-space
infinitesimal rotations with coefficients
$z_k$. On the ray $t\mathbf n$ it is $R_t$.
For $[R(\mathbf z)v]$ the homogeneous Taylor
polynomial of degree $l$ has norm on the
real unit sphere at most $C_v(2/r)^l$ by (3).
The real symmetric multilinear form of that
polynomial has norm at most $l^l/l!$ times
this bound, by the polarization sum with signs
over the $2^l$ sums of unit arguments. For
$l\ge1$ use $l^l/l!\le e^l$, where $e$ here
is the base of the natural logarithm. Complex
extension therefore bounds the term by
$$
      C_v(2e/r)^l
           (|\operatorname{Re}\mathbf z|
                       +|\operatorname{Im}\mathbf z|)^l .
$$
This gives a common complex neighborhood of
zero, with the original values on its real
slice by the ray calculation. It applies
to every cone representative, with no spatial
smoothness beyond that of its joint test.

## 3. The local unitary law

Use first the vectors of $\mathcal D_c$ whose
$K$-orbits span finite-dimensional spaces. They
are dense. Indeed smear each cone representative
over $K$ against a matrix coefficient or finite
linear combination of such. This is still a
finite sum of lists, by taking the component
integrals of the smooth tests on one compact
set in the cone. The orbit of the smearing
kernel is finite dimensional. Such kernels
approximate the identity in their action on
vectors by compact-group approximation, for
example by uniform approximation to each
continuous approximate identity by matrix
coefficients.

For a vector $[v]$ of this dense set, the map
$g\mapsto[gv]$ near the identity continues
holomorphically to a vector $F_v(g)$ on a
common neighborhood in the complexified
rotation group. In fact use the local chart
$g=R(\mathbf z)k$ for $k$ in the complexification
of $K$ near one. This is a chart by the direct
sum of the spatial and time-space generators.
For $k$ real expand $[kv]$ in a finite basis
of its orbit span with cone representatives.
Its matrix coefficients continue using the
finite-dimensional matrix exponential in
spatial logarithm coordinates. Apply §2 to
the finite basis. The radii there are common.
The resulting vector is independent of the
representative, by descent on real rotations
and holomorphic uniqueness.

Let $\bar h$ denote conjugation in the complex
group with compact real form $\operatorname{Spin}(4)$.
For $h,g$ sufficiently near one,
$$
      \langle F_w(h),F_v(g)\rangle
        =\langle[w],F_v(\vartheta(\bar h)^{-1}g)\rangle .             \tag{4}
$$
For real rotations this follows by rotating
the entire pairing as in (1). It then follows
by antiholomorphic dependence on $h$ and
holomorphic dependence on $g$. Choose smaller
neighborhoods so all displayed arguments lie
in the original chart. The connected real
form fixed locally by $h\mapsto\vartheta(\bar h)$
has spatial rotations and imaginary time-space
rotations. Its Lie algebra is the Lorentz algebra:
in vector coordinates replacing $x_4$ by
$-\mathrm i t$ carries these infinitesimal
matrices to real matrices preserving
$t^2-|\mathbf x|^2$, and they span all six.
Use its simply connected cover $SL(2,\mathbb C)$.

For $g$ in this real form (4) with $h=g$
gives an isometry $[v]\mapsto F_v(g)$ on the
dense set. Call the continuous extension
$U(g)$. By (4) with one argument at the identity,
$U(g)^*=U(g^{-1})$, so it is unitary. With
both arguments moving (4) gives
$$
              U(h)^*U(g)=U(h^{-1}g)
$$
by density, a local group law without assuming
invariance of the finite-orbit domain under
boosts. The operators are strongly continuous
by continuity on the dense set and unitarity.
They extend uniquely to the simply connected
group. Explicitly multiply the local operators
for successive small increments along a path.
Subdivision does not change the product by
the local law. A sufficiently fine subdivision
of any path homotopy changes it only by these
local products on small rectangles, and the
group is simply connected. For different $c$
the local actions agree on the dense finite-orbit
vectors of the smaller cone by the real germ
and uniqueness. Thus this is one representation
on $\mathcal H$. Spatial rotations are the
original ones, with a full turn equal to parity,
and the vacuum is invariant.

## 4. The exponential on arbitrary compact products

For direction $\mathbf n$ write
$U(R_{-\mathrm i\beta})=e^{\mathrm i\beta K_{\mathbf n}}$
with $K_{\mathbf n}$ self-adjoint by strong
continuity. For any $[v]\in\mathcal D_c$, even
without the finite-orbit restriction, let
$F_v(t)$ now denote the one-angle Taylor series
from §2. For real $t$ small and finite-orbit
$[w]$ in the cone, (1) gives
$$
       \langle[w],F_v(t)\rangle
                      =\langle F_w(t),[v]\rangle .
$$
Continue, conjugating the angle on the right,
to $t=-\mathrm i\beta$. Using the established
unitaries on $w$ gives
$F_v(-\mathrm i\beta)=e^{\mathrm i\beta K_{\mathbf n}}[v]$
for small real $\beta$. By differentiability
of this unitary orbit to every order,
$[v]\in D(K_{\mathbf n}^l)$ and
$F_v^{(l)}(0)=(-K_{\mathbf n})^l[v]$.
By (3) and the spectral theorem,
$$
     \sum_{l\ge0}\frac{h^l}{l!}\,
               \||K_{\mathbf n}|^l[v]\| <\infty
                              \qquad(0<h<r/2).
$$
In particular $[v]\in D(e^{h|K_{\mathbf n}|})$,
by the increasing scalar partial sums in the
spectral integral. Thus
$$
   \boxed{\displaystyle
       e^{-tK_{\mathbf n}}[v]=[R_t v]\quad (|t|<r/2),
       \qquad U(R_{-\mathrm i\beta})=e^{\mathrm i\beta K_{\mathbf n}} .}  \tag{5}
$$
The left expression has its spectral continuation
for complex $t$ in the strip $|\operatorname{Re}t|<r/2$.
This is the boost construction on the entire
positive form of completed products. In particular
on separated words of the current multiplet
it agrees with Rotations (26). For that comparison
real small angles give the same vectors in the
closed old subspace, and continuation in the
strip gives agreement for the unitary boosts.
No real-time locality of the extra products or
mass gap is assumed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
