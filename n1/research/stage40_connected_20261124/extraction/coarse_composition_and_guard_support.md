# Complete stationary substitution and guarded coarse shifts

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. Majorana/source composition and deterministic support
estimates for the compact-cycle argument.**

The first result supplies full coarse analytic support for the global
Majorana atoms. The second gives explicit support and Jacobian constants
for the guarded displacement proposed in the compact lane. It does not
by itself justify the contour deformation or the complete complex gauge
cluster expansion. Those require the separate normalized-kernel and
Gaussian arguments.

## 1. Why the complete stationary constant must be substituted

The actual mean is `U_*(bar U)=E(bar U) exp(i u_*(bar U))`, in the
Pauli convention of the original stationary theorem. The staircase
`E` is a local expression: an internal fine link is identity and a
boundary fine link is its actual coarse link. The field `u_*` has
the complete connected analytic representation proved in
[`composed_reference_atoms.md`](../../stage35_followup_20261124/gauge/composed_reference_atoms.md)
and
[`curved_stationary_mean.md`](../../stage35_followup_20261124/kernel_normalization/curved_stationary_mean.md).

Expanding a finite inverse block about the numerical configuration
`U_*(bar U_0)` would not establish finite dependence on the coarse
background: its constant coefficient could still contain that entire
nonlocal mean. We instead expand about the local staircase and
substitute **every connected coefficient of `u_*`, including its
constant coefficients at `bar U_0`**. All subsequent support claims
refer to those actual unions.

Let `B_mean,F_mean` be the enlarged constants called `B,F` in section 6
of the stationary theorem, after its actual connected inverse input.
Let `a_0,rho_0,delta_*` be the positive constants of the composed-reference
theorem. If its fixed coarse curvature/domain parameter is `delta`,
its anchored coefficient bound for each scalar mean coordinate is
`2 B_mean F_mean delta`. Summing the three Pauli coordinates at one
fine link therefore costs at most

\[
                         6B_{\rm mean}F_{\rm mean}\delta.
                                                               \tag{1}
\]

The original mass interval, normalized stationary equation and earlier
coupling restrictions are retained.

## 2. Joint local variables before stationary composition

Use `rho,c,H,lambda,q,N,V_N` of
[`global_compact_majorana_atoms.md`](global_compact_majorana_atoms.md),
equations (3)–(5). Its support parameter is denoted by `a` here.
The same stronger coefficientwise-sup inverse constants are used.
Choose the auxiliary component radius

\[
 s_{\rm aux}\le
       \min\{\rho/(432V_N),\log2/36\}.                       \tag{2}
\]

Fix a real coarse center `bar U_0`. Before composition, introduce
independent local variables for three factors at every nonforest
fine link: the staircase coarse-link increment, the stationary
relative-link variable, and the complex increment about a real compact
fluctuation. Written in their order, these factors are

\[
 E_e(\bar U_0)\,
       \exp(i z_e\cdot\sigma/2)\,
       \exp(i w_e\cdot\sigma/2)\,
       \exp(i t(v_e+\zeta_e)\cdot\sigma/2),
 \quad |v_e|\le2\pi,quad 0\le t\le1.                       \tag{3}
\]

For an internal staircase link set `z_e=0`. For a boundary link it
will be identified with the corresponding original coarse increment.
The variable `w_e` will be the full actual `u_*(bar U)`. The variables
`z_e,w_e,zeta_e` are auxiliary analytic arguments of the exact matrix,
not additional physical fields or an approximation to it.

Give each of these three groups a common complex component radius
`rho/3`. Their total adjoint perturbation has the same majorant
`exp(3 rho)-1` as in the global inverse proof. Thus the full matrix
has the same complex gap `c` and norm bound `H` throughout the joint
polydisc, uniformly over the complete real compact `v` and all `t`.
Each fixed core block depends on at most `36V_N` such coordinates.
The coefficientwise Cauchy cost at (2) is

\[
 (1-3s_{\rm aux}/\rho)^{-36V_N}<2.                          \tag{4}
\]

The endpoint fourth-power count, the geometric inverse representation
and its rooted factors consequently remain exactly those in equations
(4)–(12) of the global atom theorem. The differentiated hopping has
the three exponential majorants `exp(9s_aux)`; (2) and that theorem's
support restriction keep the combined hopping weight below two.
Its explicit generator bound is still less than nine on the full
compact domain, and is `3r` on the centered GOOD component radius
`r<=s_aux`.

This proves the stronger global bounds before substitution, jointly
in all auxiliary variables. The complete source constant `N_eta`
continues to include its actual forest path as in equation (1a) of
the global atom theorem.

## 3. A fixed positive coarse domain for the full mean

Make the following additional positive selections:

\[
\begin{split}
 \delta_{\rm comp}
   &=\min\{\delta_*,\ s_{\rm aux}/(192B_{\rm mean}F_{\rm mean})\},\\
 \rho_{\rm comp}
   &=\frac12\min\left\{
         \rho_0,
         \frac{\delta_{\rm comp}}{100(1+A_2+J)},
         \frac{s_{\rm aux}}{24}
                       \right\}.
\end{split}                                                    \tag{5}
\]

Here `A_2,J` are exactly the derivative constants of the stationary
theorem. The real coarse centers have curvature at most
`delta_comp/2`. In applying that theorem use `delta_comp` as its
fixed positive domain parameter, also at flat centers. Its contraction
proof then gives the full mean series at radius `rho_comp` and
support exponent `a_0`, including every constant atom, with complete
three-coordinate anchored norm

\[
 M\le6B_{\rm mean}F_{\rm mean}\delta_{\rm comp}
                       \le s_{\rm aux}/32.                  \tag{6}
\]

The three-coordinate norm of an original local coarse increment is
at most `3 rho_comp<=s_aux/16`. Thus all substituted field slots are
strictly inside the auxiliary radius with ratio at most `1/16`.
The curvature restriction in (5) is explicit; shrinking only the
coarse Taylor radius would not have made the stationary constant
small. All selections in (2), (5), (6) are independent of the volume
and the coupling. They retain arbitrary allowed compact holonomies.

Choose a final support parameter `beta>0` with

\[
              64\beta\le\min\{a,a_0\},\qquad \beta\le1/64.
                                                               \tag{7}
\]

The actual staircase support conversion is the one of the
composed-reference proof. For an original connected fine support `Y`,
adding its coarse-edge embeddings and forest connectors gives at
most `17|Y|+16` sites. Every added site is within fine distance sixteen
of an original site. A mean coefficient support meets the original
support at the very link where it is substituted. Hence every completed
union is connected and contains all its actual coarse arguments.

The output weight `4 beta` on the locally augmented support costs
at most `exp(64 beta) exp(68 beta |Y|)`, paid by the original weight
`4a`. The attached mean pieces have their own weight, paid from
`a_0`. These are separate reserves.

For an explicit rooting constant define the positive lattice sum

\[
 S_{4\beta}
   =\sum_{n\in\mathbb Z^4}e^{-4\beta|n|_1}
   =\left(\frac{1+e^{-4\beta}}{1-e^{-4\beta}}\right)^4.
                                                               \tag{8}
\]

Periodization is bounded by the same sum. A root in a local staircase
connector costs at most `33^4` possible original roots. A root in an
attached mean piece is treated as follows: reserve `4 beta` from its
support weight for the distance to its original link. Sum over all
twelve fine link/color anchors at each site and then use (8). Its
cost is at most `12 S_(4 beta) M/s_aux` times the original rooted
norm. Multiple substituted slots cause no further factorial: if
there are `n` such slots, the other slot ratios give
`n(1/16)^(n-1)<=1` for every `n>=1`.

Consequently the following deliberately larger constant suffices:

\[
 C_{\rm comp}=e^{64\beta}\bigl(33^4+12S_{4\beta}\bigr).
                                                               \tag{9}
\]

In particular the globally defined Majorana/source variation has
complete coefficientwise compact envelopes, now including all coarse
Taylor coefficients and their true connected supports, bounded by

\[
\boxed{\begin{split}
 \|\text{complete compact variation}\|_{\rm root,4\beta}
       &\le9C_{\rm comp}B,\\
 \|\text{complete centered GOOD variation}\|_{\rm root,4\beta,r}
       &\le3C_{\rm comp}rB,\qquad r\le s_{\rm aux}.
\end{split}}                                                   \tag{10}
\]

Here `B` is the explicit complete Majorana/source constant in equation
(18) of the global atom theorem, computed with the stronger inverse
constants and the auxiliary radius (2). Its complete reference source
polynomial has the bound (23) of that theorem multiplied by
`C_comp`. It remains inside the independent forest Haar integral.
Identification of copied coarse variables only combines coefficients;
their absolute sum is bounded by the uncombined envelope sum above.

Equation (10) is a full coarse-support composition theorem for the
Majorana/source sector. It does not concern a complex continuation of
the normalized scalar gauge-kernel denominator.

## 4. Explicit complete coefficients of stationary displacements

For the compact-cycle argument keep the real center `bar U_0` fixed
and define the actual displacement by its principal analytic matrix
logarithm near the identity:

\[
 A_e(z)=\log\left[
          U_{*,e}(\bar U(z))U_{*,e}(\bar U_0)^{-1}\right].
                                                               \tag{11}
\]

The matrix inside (11) has determinant one, so its analytic logarithm
near the identity is traceless. Write `A_e=(i/2) sum_b A_e^b sigma_b`.
In the norms below sum the
absolute coefficient envelopes of all three scalars `A_e^b`; both
spinor/source statements and this Lie-coordinate convention remain
complete.

The constants in (5) give a direct convergent representation of (11).
In a boundary link its unconjugated product is
`exp(i z_e) exp(i u_*(z)) exp(-i u_*(0))`, in the same Pauli convention;
an internal link omits the first factor. The fixed outer conjugation
by `E_e(bar U_0)` is retained with its local support. Every coefficient
of both stationary factors is substituted, including the constant
coefficients of `u_*(0)`.

Set, only for this quantitative bound,

\[
 \begin{split}
 S&=3\rho_{\rm comp}/2+M,\qquad j=e^S-1,\qquad
 L=-\log(1-j),\\
 R_u&=12S_{4\beta}M,\qquad E=e^{132\beta}.
 \end{split}                                                   \tag{12}
\]

Equations (2), (5), (6) imply `S<1/16`, hence `0<=j<1/2`.
The complete product minus identity has coefficient majorant at
most `j`. The matrix logarithm series therefore has majorant `L`.
For each Pauli coefficient the full fundamental trace costs at most
two, so their sum costs at most six. The local staircase support may
be enlarged to at most 33 sites; attach it once, giving `E`.
The root in that support costs at most `12*33^4` possible fine
link/color anchors. A root in a mean piece costs `R_u`, and the
logarithm derivative majorant is `e^S/(1-j)`. Thus explicit anchored
and rooted bounds at exponent `4 beta` are

\[
\boxed{\begin{split}
 M_{A,0}&=6E L,\\
 R_{A,0}&=6E\left[12\cdot33^4 L+
                              \frac{e^S}{1-j}R_u\right].
\end{split}}                                                   \tag{13}
\]

The actual displacement is zero at `z=0`. Subtract the constant
coefficient separately in each displayed labelled logarithm atom.
The complete sum of those constants is zero by (11), so the sum
remains exactly `A_e(z)`, every support remains unchanged, and each
coefficient norm decreases. After a further positive coarse-radius
reduction to `theta rho_comp`, with `0<theta<=1`, every remaining
coefficient has at least one coarse power. Hence

\[
                   M_A\le\theta M_{A,0},\qquad
                   R_A\le\theta R_{A,0}.                   \tag{14}
\]

All constants in (13)–(14) include the full stationary constant
supports. They are not bounds obtained by treating that background
as a local numerical coefficient. This relative displacement is an
auxiliary lemma. It does not authorize changing the integration
coordinates to a nonlocal stationary center while continuing to
declare a staircase-centered guard local.

### The absolute displacement used by the physical guarded map

For the guarded map use instead the complete original integration
coordinate `U_e=E_e(bar U_0) exp(i v_e dot sigma/2)` and the absolute
displacement

\[
 A_e^{\rm abs}(z)
       =\log\left[U_{*,e}(\bar U(z))E_e(\bar U_0)^{-1}\right].
                                                               \tag{14a}
\]

Its constant is the full transported stationary mean at the real
center and is retained. Near the guard's identity region,
`exp(A_e^abs(z)) E_e(bar U_0)=U_{*,e}(bar U(z))` exactly.
Thus the original integration variables and the guards remain local,
while all nonlocal stationary dependence enters through the explicit
analytic coefficient atoms of (14a).

The product proving (13) now has only one stationary exponential,
so its majorant is smaller. In particular the same `M_A,0,R_A,0`
from (13) bound (14a), including its constant coefficient. There is
no subtraction of that constant and no inference that a coarse
radius reduction alone makes it arbitrarily small.

To make the absolute displacement small, choose `0<xi<=1` and
simultaneously replace the curvature/domain parameter and coarse
radius by

\[
 \delta_{\rm comp}\longmapsto\xi\delta_{\rm comp},\qquad
 \rho_{\rm comp}\longmapsto\xi\rho_{\rm comp}.
                                                               \tag{14b}
\]

The real centers have curvature at most `xi delta_comp/2`.
The stationary theorem then bounds the **full** mean norm by `xi M`;
its constant has been reduced by an actual domain restriction.
The local coarse increment is also reduced by `xi`.
The nonnegative exponential and logarithm majorant series in (12)
give `e^(xi S)-1<=xi(e^S-1)` and
`-log(2-e^(xi S))<=xi[-log(2-e^S)]`.
The same derivative majorant as (13) therefore proves

\[
        M_{A^{\rm abs}}\le\xi M_{A,0},\qquad
        R_{A^{\rm abs}}\le\xi R_{A,0}.                     \tag{14c}
\]

These are fixed positive, volume- and coupling-independent reductions.
For the physical use of the guards below, (14a)–(14c), rather than
the zero-at-base relative formula (14), are the relevant statements.

## 5. Finite guards, every differentiated site, and the Haar Jacobian

Use the original local integration coordinate and the absolute
displacement (14a). The guard is centered at the local staircase
`E(bar U_0)`, not at `U_*(bar U_0)`. Its arguments are the original
integration links. Rewriting it in coordinates centered at the
nonlocal stationary field would require a new support proof and
is not done here.

Use the actual guard neighborhood from the compact construction.
For a nonforest link `e`, include every nonforest variable in every
normalized-kernel support containing `e`. There are at most eight
such kernels, each with 81 paths and three nonforest path positions,
so the resulting neighborhood has at most `1+8*81*3=1945` links.
The relation is symmetric: `f` belongs to the neighborhood of `e`
if and only if the two links share such a kernel, or are equal.

Let the real guard be the product of the scalar cutoff factors in
that neighborhood. The cutoff equals one below squared link
distance `tau`, vanishes above `2 tau`, takes values in `[0,1]`,
and has derivative at most `3/(2 tau)`. Its full support lies in a
radius-two coarse collar, with at most 625 cells or 50625 fine sites.
It is attached to the link anchor, with every support site retained.

For a real SU(2) link the squared fundamental operator distance is
`2-tr_2(E_e^-1 U_e)`. A derivative in each normalized Pauli direction
has modulus at most one, because its generator has norm one half
and the fundamental trace costs two. Summing all three directions
of all 1945 variables therefore proves

\[
 \sum_{f,b}|\partial_{f,b}\chi_e|
       \le5835\frac3{2\tau}=\frac{17505}{2\tau}.             \tag{15}
\]

These are derivatives in the full real integration variables. The
same bound holds in ordinary real exponential coordinates by the
unitary Duhamel formula. The guard and every one of its derivatives
have the same complete support.

Let `M_A,R_A` now be complete three-generator anchored and rooted
coarse coefficient envelopes at any support exponent `beta` no
larger than that in (7). Since a fine root is in the guard collar
of at most `625*81*12=607500` possible link/color anchors, direct
support union gives

\[
\begin{split}
 \|\chi_e A_e\|_{\rm rooted,\beta}
    &\le e^{50625\beta}(R_A+607500M_A),\\
 \|A_e\,d\chi_e\|_{\rm rooted,\beta}
    &\le\frac{17505}{2\tau}
                 e^{50625\beta}(R_A+607500M_A).
\end{split}                                                    \tag{16}
\]

These bounds include a root on the guard collar as well as a root
on the complete stationary atom. They do not root every factor
independently with an exterior-volume cost.

For the exact guarded left multiplication

\[
                 F_{z,e}(U)=e^{\chi_e(U)A_e(z)}U_e,
                                                               \tag{17}
\]

the left Maurer form satisfies the identity

\[
 F_{z,e}^{-1}dF_{z,e}
      =U_e^{-1}dU_e+\operatorname{Ad}(U_e^{-1})A_e\,d\chi_e.
                                                               \tag{18}
\]

There is no derivative of `A_e` with respect to `U`: all its
arguments are coarse parameters. Its exponential commutes with
its own Lie generator, which proves (18) exactly. Summing the
three output entries of the real adjoint matrix costs at most
three. The block matrix correction `J` to the complete Haar
Jacobian therefore has the sufficient row, column and rooted
coefficient-envelope bounds

\[
\begin{split}
 J_{\rm row}
   &\le\frac{52515}{2\tau}e^{50625\beta}M_A,\\
 J_{\rm root}
   &\le\frac{52515}{2\tau}e^{50625\beta}(R_A+607500M_A).
\end{split}                                                    \tag{19}
\]

The column count is legitimate with the same constant because the
1945-link relation is symmetric. At most 1945 row-link anchors
can involve any fixed column link. All three coordinate columns
are included in (15). The bound in (19) is deliberately larger
than either individual count.

If `J_row<=1/4`, the full trace series gives a connected logarithm
with every determinant coefficient retained:

\[
 \log\det(\mathbf1+J)
       =\sum_{n\ge1}\frac{(-1)^{n+1}}{n}\operatorname{Tr}J^n,
 \qquad
 \|\log\det(\mathbf1+J)\|_{\rm rooted,\beta}
       \le\frac43J_{\rm root}.                            \tag{20}
\]

Each product is a closed chain of actual Jacobian blocks, so its
support is connected. Its `n` possible root placements cancel the
factor `1/n`; summing the remaining geometric series proves (20).
Every nonzero block includes a differentiated guard, so it is
supported on a cutoff transition, not in the deep GOOD region.

For the physical absolute map use the simultaneous domain reduction
(14b), for example with

\[
 \xi\le\min\left\{1,
       \frac{\tau e^{-50625\beta}}{105030M_{A,0}}
                  \right\},                                \tag{21}
\]

to ensure `J_row<=1/4`. Further positive simultaneous reduction makes any specified
rooted logarithm target in (20) hold. None of these radius choices
depends on the fine volume or the coupling.

## 6. Rooting a complete composed scalar atom and its energy envelope

The scalar compact construction has 486 Wilson plaquettes and four
normalized kernels anchored per coarse cell. Its full guarded support
for one primitive atom lies in a radius-three coarse collar. A safe
support size and primitive incidence are therefore

\[
 |W_l|\le7^4\cdot81=194481,
 \qquad
 \#\{l:x\in W_l\}\le490\cdot7^4=1176490.
                                                               \tag{22}
\]

Here a primitive means one of those 490 original scalar atoms;
its full support and normalization are retained. The following
lemma specifies the extra hypothesis needed when importing a
scalar analytic estimate. Assume its complete coefficientwise
compact envelope, with all displacement/mean slots temporarily
independent, is at most 128 at doubled slot radius `2r_sub`.
The actual complete maps substituted into those slots have
anchored coefficient norm at most `r_sub`. Let `R_maps` be the
sum of their rooted norms in the complete three-coordinate
convention. Frozen-base copies are counted too. Local coarse
variables and the real integration variables in `W_l` are not
silently counted as additional nonlocal maps.

Then the complete composed scalar rooted norm at exponent `beta`
is bounded by

\[
\boxed{
 128\cdot1176490\,e^{194481\beta}
                    \left(1+\frac{R_{\rm maps}}{r_{\rm sub}}\right).}
                                                               \tag{23}
\]

To prove (23), attach `W_l` once to the union of the chosen map
supports. A root in `W_l` gives the first term using (22).
For a root on a map piece, mark its substituted input leg. The
complete derivative majorant costs at most `128/r_sub`: for
`n` map slots the unused radius ratio supplies
`n 2^(-(n-1))<=1`. For a fixed original slot anchor there are at
most 1176490 possible primitive atoms containing it in `W_l`.
Sum the rooted map coefficients, obtaining the second term.
Every support union is connected at the original slot anchor.
This proof is coefficientwise and remains valid for products
with the complete Grassmann/source coefficient algebra.

In the compact construction the actual scalar bound must first
be proved at this doubled **independent-slot** budget. A bound
after substituting the mean, without this derivative margin,
would not prove (23).

Here is its precise energy version. Suppose the primitive
constant and first fine derivatives have been subtracted
exactly, and subtract its constant coarse coefficient separately
in each label. Let the final nonconstant coarse radius be a
fraction `theta<=1` of the proved radius. Assume the primitive
fine-coordinate estimate has radius `r_1`, with a separate
doubled margin for the map slots. In the deep guard region,
its entire remaining Taylor series then has coefficientwise
quadratic-energy envelope `128 theta/r_1^2`. Outside that region,
the compact bound used by the guard construction gives
`16 theta(256+1024/r_1)/tau` multiplying the complete sum of the
squared guard coordinates. The factor sixteen converts its
transition distance to that energy; it is not an omitted
normalizing factor.

Keeping these two primitive energy estimates as explicit
hypotheses, their complete rooted coefficient envelope is at
most

\[
\boxed{\begin{split}
 &\theta\,1176490e^{194481\beta}
 \left[\frac{128}{r_1^2}
              +\frac{16(256+1024/r_1)}{\tau}\right]
              \left(1+\frac{R_{\rm maps}}{r_{\rm sub}}\right).
\end{split}}                                                   \tag{24}
\]

One may take `r_sub=r_1` if the independent-slot bound has
actually been verified there. The fine-coordinate Taylor
remainder and the marking of a map slot use separate radius
reserves, so the latter costs the same factor `1/r_sub`.
For contour and mean formulas involving each map and one frozen
copy, `R_maps=2(R_A+R_u)` is a sufficient explicit choice.
Equations (23)–(24) control roots in distant stationary supports,
which the finite primitive incidence alone did not control.
They do not assert the primitive energy hypotheses or normalized
kernel zero-free domain in their absence.

## 7. Exact scope

The theorem supplies full coarse Taylor supports for the complete
Majorana/source density and exact finite-guard support and Haar
Jacobian bounds. It retains the original source reference inside
forest Haar integration and includes the whole stationary constant.

A contour proof must additionally show that (17) defines an admissible
homotopy for the actual holomorphic compact integrand, avoids every
normalized-kernel zero on that homotopy, and has bounds sufficient
for the same full connected marked gauge norm. A complex Gaussian
continuation must keep its exact scalar determinant normalization.
Those statements do not follow from (10) or (20), and they are not
claimed here. Their completion, together with the exact extraction
theorem, is still needed for the full C12/C13 analytic scope.
