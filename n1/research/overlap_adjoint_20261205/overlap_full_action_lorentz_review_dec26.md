# Scientific review of the Lorentz action on compact positive products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D12 and F07. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed Flux,
Pair, Rows, Projection, Orders, Ward and Angular.

**ACCEPT [Lorentz (1)–(5)](overlap_full_action_lorentz_dec26.md)**
at **3e5bd0792d09db3db8eb099817aa2d5e602147a3**
conditional on [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
**1557853631869268666bd7bf68d3ff42cfce6106**
and the other cited inputs. The eight pins match
disk and **9a76333c4bc07a27cc1643f94fd1097ed95661c1**.
Seven besides Covariance match branch
**c72760bff634de901552738f77cff1aa42e2d0a6**.
The four inputs outside the full action series
match main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. The donor
separates sites in (126.22). The coincident terms
use the cited adjoint estimates with one ordered
transfer and the original vacuum on all ranks.
Keep the selected limits with zero vacuum energy
density for the massless SU(2) adjoint Majorana
overlap, periodic links, spin antiperiodic on all
axes and trivial center background.

## 1. Real rotations in the positive form

Use the onto isometry of Covariance §4 on
[Outer (1)](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
Compactness and strict positivity put every finite
list in some $\mathcal D_c$. At any fixed $c>0$,
forward translations eventually put it in that
cone. Orthogonality to $\mathcal D_c$ thus kills
the holomorphic heat pairing on the positive
half-plane and its continuous value at zero.
Heat preserves the cone, so smoothing the input
and approximating it there gives the graph core
as in [Positive energy §3](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**.

[Angular §1](overlap_full_action_angular_dec26.md)
**c8fba3ce8c9d555f1e94685377ab3d878ab79918**
intertwines reflection and the single spin actions.
By [Translations §§3–4](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
and Covariance the reflected products have compact
distribution bounds with all fixed extra derivatives.
A difference quotient on the tests therefore converges
in class norm, repeatedly on each common compact set.
Rotating the entire reflected pairing gives (1).
There is no need to move an individual coincident
insertion. Spatial rotations are unitary on the
quotient and preserve $\mathcal D_c$.

## 2. Taylor bound with a radius fixed by the cone

Use $r=(\arctan c)/8$. For $|t|\le4r$ the time
coordinate after rotation is at least
$x_4\cos(4r)-|\mathbf x|\sin(4r)>0$.
This leaves an open margin even at the endpoints.
Apply (1) to the pair with the same representative
at angle $t$ on both sides. The norm squared is
$\langle[v],[R_{2t}v]\rangle$ for $|t|\le2r$.
This proves descent there even for a null vector.

For $|u|\le2r$ take the two real arguments in a
neighborhood of $u/2$. Rotating the whole pair
gives the scalar function of the sum. Taking $l$
derivatives in each variable gives (2), with no
binomial or sign. More explicitly, for $|s|\le r/2$
the mean of the two Taylor remainders after
degree $2l+1$ equals
$$
 \frac{r^{2l+2}}{2(2l+1)!}
 \int_0^1 (1-t)^{2l+1}
  \big(f^{(2l+2)}(2s+tr)+f^{(2l+2)}(2s-tr)\big)\,dt\ \ge0 .
$$
The arguments stay in the interval of (2).
Odd terms cancel and all even terms are nonnegative.
This gives (3). The mean on its right is bounded
for the fixed representative uniformly in the axis
and in $s$ by compactness. The norm remainder at
degree $l-1$ is bounded by $C_v(2|t|/r)^l$
using $(2l)!\le4^l(l!)^2$.

For the degree-$l$ Taylor polynomial in the three
time-space directions, the signed polarization
sum divides by $2^l l!$. Its $2^l$ arguments have
norm at most $l$ on unit inputs. Thus complexifying
the symmetric form gives the convergent geometric
majorant with ratio
$$
       (2e/r)\big(|\operatorname{Re}\mathbf z|
                       +|\operatorname{Im}\mathbf z|\big).
$$
The prefactor can depend on the representative.
The radius is common, and on real rays the norm
remainder identifies the germ with the rotated
class.

## 3. The common chart and group law

Averaging over $K=\operatorname{Spin}(3)$ stays in
the cone. The union of the rotated supports is
compact there. Integrate the test components in
the finite label spaces of [Symmetry §§1–2](overlap_schedule_symmetry_dec26.md)
**3d37f7dc1b91786a7556e9a66f32785911267f97**.
A matrix coefficient and all its translates lie
in a finite-dimensional space. Approximation of
continuous approximate identities by finite sums
of these coefficients gives density by unitarity.
For these vectors the orbit span has a basis
of cone representatives. In spatial logarithm
coordinates its matrix exponential is entire.
The chart $R(\mathbf z)k$ has invertible
differential by the direct sum at the identity.
The spatial logarithm chart and the bound in §2
give one neighborhood for all such vectors.
A real $k$ preserves the cone, so null descent
applies to the difference between $kv$ and its
basis expansion before continuation.

The scalar product is conjugate linear on the left.
Consequently the real formula continues with
$\vartheta(\bar h)^{-1}g$ in (4), on smaller
neighborhoods chosen for inversion and products
independently of the vectors. On the fixed real
form, the equal-argument case gives isometries
and the argument at the identity gives
$U(g)^*=U(g^{-1})$. Both are isometries, hence
unitary. Pairing with both arguments moving gives
$U(h)^*U(g)=U(h^{-1}g)$ by density. This avoids
any presumption that a boost preserves the vectors
of finite spatial orbit span.

For the sign of [Projection to the current multiplet §1](overlap_higher_projection_dec26.md)
**b10f9f6848ef295404d57761261cc4d8e24e401d**
the substitution $x_4=-\mathrm i t$ in $R_{-\mathrm i\beta}$
gives on time and the chosen spatial coordinate
$$
 \begin{pmatrix}\cosh\beta&\sinh\beta\\
                 \sinh\beta&\cosh\beta\end{pmatrix}.
$$
Together with spatial rotations these give the six
independent infinitesimal Lorentz matrices. Lifting
the local law to $SL(2,\mathbb C)$ and subdividing
a homotopy into small rectangles gives path
independence. For two cone constants, the narrower
cone has a dense set of vectors of finite spatial
orbit span. Uniqueness on its real germ identifies
the actions there and hence on the whole space.
The compact subgroup retains the full-turn parity
and the constant vacuum germ is fixed.

## 4. The unbounded generator

For a general cone vector use the one-angle series
on the right of (1) with conjugated angle in the
first slot. At $-\mathrm i\beta$ the testing vector
is $e^{-\mathrm i\beta K_{\mathbf n}}[w]$.
By density $F_v(-\mathrm i\beta)$ equals
$e^{\mathrm i\beta K_{\mathbf n}}[v]$. Repeated
differentiation of the unitary orbit gives
membership in all the power domains and
$$
 (-\mathrm i)^l F_v^{(l)}(0)
    =\mathrm i^l K_{\mathbf n}^l[v].
$$
The series of norms in §4 is bounded by
$C_v/(1-2h/r)$ for $0<h<r/2$. For the scalar
spectral measure in $[v]$, squares of the partial
sums of the exponential of $h|K_{\mathbf n}|$
increase pointwise and have integrals bounded
by the square of this bound. Monotone convergence
gives the asserted domain. On compact substrips
choose $h$ strictly between the maximal absolute
real part and $r/2$. The exponential bound then
allows all derivatives under spectral calculus.
This proves (5) with the negative real exponent.
On the old separated multiplet vectors it agrees
with [Rotations (26)](overlap_rotations_dec26.md)
**85f13a2f3805d247d5966581607b14f31523f1a6**
in the same orientation by the real interval and
strip uniqueness. Unitarity extends that comparison
to the closed old subspace.

## 5. Checks and scope

I used **git hash-object**, **git rev-parse**, **git ls-tree**,
**git log**, **sed**, **rg**, **python3 -I -B -W error**
and **python3.13 -I -B -W error**. The
[Rotations checker](check_overlap_rotations_dec26.py)
**973e8653962e46d7d90b7e3b568e8326f1456dc9**
passed 8,900 comparisons and the
[Symmetry checker](check_overlap_schedule_symmetry_dec26.py)
**2d2e46cacb66738f05bee529bd5ceaa7a40e8e2e**
passed 25,515 comparisons.

Independent exact tests gave 1,386 Taylor bounds
using geometric spectral weights on the positive
and negative integer rays through derivative order
forty. Of 876 polarization coefficients through
degree nine, omitting the sign product changed 802.
I checked six infinitesimal metric identities,
twelve brackets, 51 continued boost matrices and
1,224 spatial signed conjugations. Reversing the
boost sign changed all 48 nonzero cases. These
are finite checks of the formulas.

The decision covers the Lorentz action and the
spectral continuation on the positive form under
the cited hypotheses. Translation and supercharge
intertwining on the enlarged space require their
own arguments. No real-time locality of additional
products, spectral gap or grade change follows.
This is internal AI review without external human
review or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
