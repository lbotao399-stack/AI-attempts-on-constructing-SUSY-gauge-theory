# An explicit common mass, coarse-field and complete-source domain

25 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). Author: ChatGPT, GPT-6 Astra Pro, coordinating
`/root` agent. Task `cliff40-16`, Issue150, frozen B08, Wilson–Majorana.
Main base: `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
Separate internal AI review is recorded in `review/`; no Lean declaration
or external human review is asserted.

## 1. Result, existing ingredients and exact physical law

The result is an explicit specialization of the existing complete
one-copy expansion to the **actual bare mass parameter**, together with
its coarse-field response. It supplies one positive spatial exponent
for all mass, retained-field and original-source degrees at the first
step, and a volume-independent mixed mass/body response. The earlier
open ball of complete fine interactions already qualitatively contains
small quadratic mass perturbations. We do not claim a new general
cluster theorem or the first qualitative existence of a mass disk.

Use the full first normalized 81-path gauge kernel and the original
increasing-coordinate forest Majorana average of
`complete_compact_quartic.md` at
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b` (PR53). Its scalar law is

\[
 d\mu_{\rm av}(U\mid\bar U,m)=
 \frac{e^{-S_W(U)/g^2}\prod_{\bar e}K_g(\bar U_{\bar e}\mid U)
        \mathcal W_f(U,m)\,dH(U)}
 {\int e^{-S_W(U)/g^2}\prod_{\bar e}K_g(\bar U_{\bar e}\mid U)
        \mathcal W_f(U,m)\,dH(U)},
 \qquad
 \mathcal W_f=\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C},
 \quad L=D_W(U,m)+Q^\dagger Q,\quad G=L^{-1}.
 \tag{1}
\]

The full fine domain is compact, including its rough complement, and
the temporal fermions are antiperiodic. All four spinor and all three
adjoint-color coordinates remain. The complete source logarithm before
gauge integration is the existing expression

\[
 q_2=-\frac12\chi^TC(3I-3QGQ^\dagger)\chi
       +\sqrt3\,\eta^TFGQ^\dagger\chi
       -\frac12\eta^TFGC^{-1}F^T\eta .
 \tag{2}
\]

The source map `F` contains the original independent forest Haar
rotations and all their endpoints. The unnormalized density contains
`3^(-6 V_c) W_f exp(q_2)`; this factor is not altered. Its complete
gauge integral, not a finite-degree replacement, is studied below.

Fix a real mass `m` with `|m| <= 1/2592` and a real coarse center in
the intrinsic small-curvature rectangle of the actual-law proof.
Use the stronger one-copy parameter domain of
`one_copy_parameter_selection.md` on current main. It chooses the
finite whitening degree `N`, the positive exponent `b`, radius `r`,
and `v_N=(2R_N+5)^4` **before** coupling and volume, with

\[
 3bv_N\le3a/64,\qquad
 \varepsilon_{\rm original}\le b/4.
 \tag{3}
\]

Here `a` is the compact connected-support exponent; the second bound
is the complete sum of all decorated bad-block and weak-factor norms
with weight `exp(3b times support size)`. It includes every original
source at the positive radius prescribed by that theorem and retained
Majorana radius exactly two. An already admitted post-Majorana
complete factor may be kept if it is independent of the mass
displacement in this coefficient algebra; the bare input has no
such correction. A fixed interaction in the original fine fermions
generally acquires mass dependence after their Gaussian integration,
so that different situation is not covered by the ratio below.
We do not assume control of a new mass-dependent generated correction.

The deterministic mass atoms come from
`complete_source_mass_jets.md` at
`ba1906d3a787dd9e1a6137e9a1fffe980f33e77b` (PR166), equations
(3), (5), (7), (12), (15)–(16a). Their integration uses the existing
`one_copy_connected_logarithm.md`, especially (9), (10), (16)–(18).
Every exact source pin and blob identity is in `source_registry.json`.

The law in (1) is not the tagged October `StepData` law. This note
does not transfer either estimate to that law. The independent
`../native_body_face/` theorem works directly with that other kernel.

## 2. Complete analytic mass displacement before gauge integration

Keep the original compact integration variables, source coordinates,
forest choices and the real-center whitening fixed. Let `delta` be
the complex displacement of the existing bare mass. The inherited
row and rooted atom norms obey

\[
 \operatorname{row}(AB)\le\operatorname{row}(A)\operatorname{row}(B),
 \qquad
 \operatorname{root}(AB)\le
 \operatorname{root}(A)\operatorname{row}(B)
 +\operatorname{row}(A)\operatorname{root}(B).
 \tag{4}
\]

The compact inverse theorem supplies the uniform majorants

\[
 \operatorname{row}(G)\le\frac{32}{11}B_{16},\qquad
 \operatorname{root}(G)\le\frac{384}{121}V_N B_{16}.
 \tag{4a}
\]

The constants `B_16,V_N` in (4a) are the inherited compact-inverse
construction's constants, independent of volume and coupling; its
support count `V_N` is not the whitening volume `v_N`. When choosing
the radius and prices below, use these fixed right-hand sides for
every occurrence of the row and rooted inverse bounds. This specifies
one radius for the entire admitted family.

Products join their complete supports at the summed matrix endpoint.
The norms include every support coefficient, every compact center and
the actual thermal seam signs. For
`|delta| row(G) < 1`, the exact convergent identities are

\[
 \begin{aligned}
 G(m+\delta)&=\sum_{n=0}^{\infty}(-\delta)^nG(m)^{n+1},\\
 \log\mathcal W_f(m+\delta)-\log\mathcal W_f(m)
 &=\frac12\sum_{n=1}^{\infty}
       \frac{(-1)^{n-1}\delta^n}{n}\operatorname{Tr}G(m)^n.
 \end{aligned}
 \tag{5}
\]

The scalar logarithm is the branch continued from the positive
Pfaffian at `delta=0`. The trace is the full twelve-dimensional
spin/color trace at every site. It closes the support and costs six
after its factor one half; it is not bounded as an unrooted scalar
independently of volume.

For a proposed radius `r_m` with `r_m row(G) <= 1/2`, (4)–(5) give
the following bounds on the **complete absolute power series**, not
only on values at a point:

\[
 \begin{aligned}
 \operatorname{row}(G(m+\delta)-G(m))_{r_m}
 &\le2r_m\operatorname{row}(G)^2,\\
 \operatorname{root}(G(m+\delta)-G(m))_{r_m}
 &\le6r_m\operatorname{root}(G)\operatorname{row}(G),\\
 \operatorname{root}(\log\mathcal W_f(m+\delta)
                       -\log\mathcal W_f(m))_{r_m}
 &\le12r_m\operatorname{root}(G).
 \end{aligned}
 \tag{6}
\]

For example, the exact second series is
`root(G)[(1-r_m row(G))^(-2)-1]`. The factor six follows from

\[
 6-\frac{2-x}{(1-x)^2}
       =\frac{(1-2x)(4-3x)}{(1-x)^2}\ge0,
       \qquad 0\le x\le\frac12.
 \tag{7}
\]

The temporary real variable `x` in (7) is just
`r_m row(G)`. It is used only to verify this scalar inequality.

Use the already named scalar and full-source mass prices
`J_s=6 root(G)` and `J_{partial_m q_2}`. At retained radius `h=2`
and the unchanged positive original-source radius `r_eta`, the latter
is the explicit right side of the mass-atom theorem (12) at `n=1`
(also the companion quartic theorem (5)):

\[
 \begin{aligned}
 J_{\partial_m q_2}={}&
 72h^2\,243e^{162a}
  [2\operatorname{root}(G)\operatorname{row}(G)
                    +2\operatorname{row}(G)^2]\\
 &+144\sqrt3\,hr_\eta e^{3s}\,9e^{81a}
  [2\operatorname{root}(G)\operatorname{row}(G)
                         +\operatorname{row}(G)^2]\\
 &+144r_\eta^2e^{6s}\operatorname{root}(G)\operatorname{row}(G).
 \end{aligned}
 \tag{8}
\]

The symbol on the left denotes this sufficient bound, whether or not
it is optimal. The compact coefficient radius `s` is the inherited
one. Equation (6) bounds the complete displacement of (2) by

\[
 \operatorname{root}(q_2(m+\delta)-q_2(m);h,r_\eta)_{r_m}
                       \le3r_mJ_{\partial_m q_2}.
 \tag{9}
\]

Indeed its three brackets are bounded respectively by
`6 root(G) row(G)+4 row(G)^2`,
`6 root(G) row(G)+2 row(G)^2`, and
`6 root(G) row(G)`. These are bounded by three times the
corresponding brackets in (8), including its original-original
contact. Both rooted `Q` placements are present in the first
bracket; the rooted single `Q` is present in the second.

Combining (6) and (9), the exact even logarithmic density ratio

\[
 \log\frac{\mathcal W_f(m+\delta)}{\mathcal W_f(m)}
                 +q_2(m+\delta)-q_2(m)
 \tag{10}
\]

has complete rooted norm at most
`r_m(2J_s+3J_{partial_m q_2})` at exponent `a`.
Exponentiating (10) gives the exact full mass ratio. All generated
source degrees of that exponential are retained. The mass-independent
factor `3^(-6 V_c)` cancels in this ratio and remains in the parent
unnormalized density.

## 3. Explicit positive radius and one common all-degree bound

Choose

\[
 \boxed{\displaystyle
 r_m=\min\left\{
 \frac1{2\operatorname{row}(G)},\quad
 \frac1{162v_N(2J_s+3J_{\partial_m q_2})},\quad
 \frac{b}{1296v_N(2J_s+3J_{\partial_m q_2})}
                 \right\}.}
 \tag{11}
\]

Every constant is the fixed uniform bound of the named input
theorems. Thus `r_m` is strictly positive and independent of volume
and of `g` within the one-copy coupling interval. It is a sufficient
local displacement radius; it need not reach an actual tuned mass.
For a real family the center and physical endpoints must still
satisfy the admitted mass domain. Complex continuation in the disk
does not enlarge a claimed real-history intake.

The exact finite whitening sends an original complete support to
at most `v_N` times as many cells, and a transformed root costs
at most `81v_N` original roots. Its complete potential sum is at most

\[
 81v_Nr_m(2J_s+3J_{\partial_m q_2})\le\frac12.
 \tag{12}
\]

For each even atom, `||exp(A)-1|| <= ||A|| exp(||A||)`.
Since `exp(1/2)<2`, the new mass Mayer family has rooted norm

\[
 162v_Nr_m(2J_s+3J_{\partial_m q_2})\le b/8.
 \tag{13}
\]

Its globally bounded factors are inserted as new weak labels in
the **frozen real-mass** one-copy identity. They are not inserted
into a newly postulated complex-mass probability law. The original
hard domain, decorated bad components, all forest Haar variables,
Jacobians and external scalar factors remain exactly as before.
In particular the external retained Gaussian is frozen at
`q_{chi chi}(U(v),m)`; every part of its mass displacement is in
(10). This avoids losing the derivative of a moving reference.

For simultaneous coarse responses, use the exact original-variable
ratio from `original_variable_coarse_response.md`. At real center
`bar U_0`, its complete exponent for each oriented edge is

\[
 \frac4{g^2}\,
 \frac{\operatorname{Tr}
 \{[e^{-ia_e\cdot\sigma/2}-I]\bar U_{0,e}^{-1}M_e(U)\}}2.
 \tag{14}
\]

The `a_e` in (14) are that source theorem's full coarse Pauli
coordinates and `M_e` is its average of all 81 fine transports.
The normalized kernel denominator is independent of the coarse
argument and cancels only in this ratio. No denominator is omitted
from the original law. Its already proved radius and support price
are

\[
 \begin{aligned}
 B_{\rm response}&=648v_N e^{486bv_N},\\
 \sigma_{\rm coarse}(g)
 &=\frac23\log\left[1+\frac{g^2}{4}
             \min\left\{\frac12,\frac{b}{16B_{\rm response}}\right\}
                  \right],
 \end{aligned}
 \tag{15}
\]

with full coarse-response Mayer sum at most `b/8`.
All mass and coarse factors are even and commute with the complete
source factors. Equations (3), (13), (15) therefore give

\[
 \varepsilon_{\rm joint}\le b/4+b/8+b/8=b/2\le b.
 \tag{16}
\]

The two tree inductions (9) and (10) of the cited one-copy proof
use only `epsilon <= b`. Their more conservative stated sufficient
condition `epsilon <= b/4` is not a hidden extra requirement; the
same extension to added response factors was already used in the
coarse-response theorem. Both inductions give their claimed bounds
with the actual `epsilon_joint` in (16).

Consequently the exact integrated factor `Xi` has a connected
logarithm satisfying

\[
 \boxed{\displaystyle
 \sup_x\sum_{P\ni x}e^{b|P|}
 \sum_{I,\alpha,\beta,n}
    |[(\log\Xi)_P]_{I,\alpha,\beta,n}|
       2^{|I|}\prod_l\rho_l^{\alpha_l}
       \sigma_{\rm coarse}(g)^{|\beta|}r_m^n
                                  \le b/2.}
 \tag{17}
\]

Here `I,alpha,beta` have exactly the complete retained,
original-source and coarse-coefficient meanings of the cited
coarse-response theorem; `n` is the ordinary power of the mass
displacement. Coefficients include their Taylor factorials. The
support `P` contains every original endpoint, coarse mark, mass
atom and connecting support. The same `b` occurs at every degree.
No limit in fermion degree is taken before a spatial estimate.

Equation (17) proves a nonzero **lifted body normalizer** on the
open joint mass/coarse polydisc: its scalar logarithm is absolutely
convergent and its exponential equals the exact scalar integral.
This conclusion follows from the actual expansion; it does not
assume positivity of a complex measure. At real parameters the
branch agrees with the positive original body.

The complete body-normalized source logarithm is exactly

\[
 q_{\chi\chi}(U(v),m)
       +\log\Xi(\chi,\eta,\delta,a)
       -\log\Xi(0,0,\delta,a).
 \tag{18}
\]

Subtracting the body removes only the source-empty coefficients of
the same exact series. Every nonempty coefficient and contact
retains (17). For example the coefficient norm of its mass
derivative at the center is at most `b/(2r_m)`; at mass order `n`
the price is `n! b/(2r_m^n)`. With a specified coarse multi-index
`beta` the corresponding price is
`n! beta! b/(2r_m^n sigma_coarse(g)^|beta|)`, with all remaining
retained/source coefficients still summed. The external quadratic
in (18) is fixed, so its mass-displacement derivative is zero;
its entire physical mass change was already included in (10).

These are fixed-center response representations. The coefficients
can depend on the entire real center through its stationary field
and whitening matrix. Equation (17) does not assert intrinsic
finite-support dependence of those base-field coefficients, nor
membership of a generated next-step input.

## 4. A coupling-independent mixed physical body response

There is a stronger first mixed response than the direct Cauchy
price from (17). It follows from the actual smooth covariance
theorem, whose two fluctuation derivatives cancel the exact
`4/g^2` in the kernel. This section uses the intersection of the
one-copy domain and the replica domain; it is still a strictly
positive coupling/curvature rectangle with volume-independent
constants. The one-copy and replica whitening choices may be
different; each is used only for its own exact estimate.

Write `H(bar U,m)` for the unnormalized body integral in the
denominator of (1). For a specified edge, vary its real connection
as `bar U_e(s)=bar U_e exp(sA)`, where `A` is any anti-Hermitian
traceless two-by-two matrix of operator norm one. The parameter
`s` in this paragraph is the path parameter, not the compact
coefficient radius used in (8). To avoid confusing the two, all
derivatives below are written as `partial_A` for this path at zero.
The bounded real trace observable is

\[
 Y_e=-\frac12\operatorname{Tr}(A\bar U_e^{-1}M_e(U)).
 \tag{19}
\]

Differentiation is performed at fixed original fine links.
`Y_e` is independent of the bare mass. The full Pfaffian score
and the two exact derivative identities are

\[
 \begin{aligned}
 \partial_m\log\mathcal W_f&=\frac12\operatorname{Tr}G,\\
 \partial_A\log H&=\frac4{g^2}\mathbb E_{\rm av}Y_e,\\
 \partial_m\partial_A\log H
 &=\frac4{g^2}\operatorname{Cov}_{\rm av}
                 \left(Y_e,\frac12\operatorname{Tr}G\right).
 \end{aligned}
 \tag{20}
\]

The covariance includes subtraction of the mean score. Its
unsubtracted moment would have an extensive contribution.

In the exact forest coordinates every one of the 81 kernel paths
contains at most three nonforest increments. This is the literal
count in `compact_cycle_homotopy.md`, Section1, and
`complete_reference_budget.md`, Section2. A unit Euclidean
Pauli-coordinate derivative of each increment exponential has
operator norm at most one half, including on any real hybrid
configuration by Duhamel's formula. Hence the sum of all fine-link
sensitivities of (19) is at most `3/2`. For the replica change
`u=v+gT_N phi`, with both row and column sums bounded by `B_T`,

\[
 \|\partial_{\phi_i}Y_e\|\le g b_i(Y_e),\qquad
                    \sum_i b_i(Y_e)\le\frac32 B_T.
 \tag{21}
\]

The symbols `b_i(f)` are the deterministic directional sensitivity
bounds already used by the replica theorem. No source or color
direction is averaged out in obtaining them.

For the mass score, equation (12g) of the pinned mass-atom theorem
uses the original constants

\[
 M=2592,\quad\lambda=\frac1{512M},\quad
 A_G=128M^2e^{4\lambda},\quad
 \beta=\min\{\lambda,\eta/2\},\quad t=t_0/(2B_R)^2.
 \tag{22}
\]

The `eta,B_R,t_0` in (22) are the replica theorem's fixed weighted
matrix exponent, the constant giving inverse-whitening bound
`2B_R`, and its moment parameter. The matrix exponent `eta` is
different from the original fermion source `eta` in (2), as in the
source notation; their roles are fixed by the citations.
That theorem, at mass-derivative order zero, gives

\[
 b_j\left(\frac12\operatorname{Tr}G\right)
       \le6 A_GB_T\sum_z e^{-2\beta\operatorname{dist}(z,j)}.
 \tag{23}
\]

Distances are the original periodic fine-site distances, with
link initial vertices and the conservative endpoint conversion
already paid in `A_G`. Put
`S_u=((1+exp(-u))/(1-exp(-u)))^4`, the inherited upper bound
for the site sum at rate `u>0`. A periodic quotient cannot
increase this infinite-lattice upper bound. There are at most
four nonforest link orientations at any fine initial vertex.

The actual replica connectivity budget is at most `1/4`. Its
smooth covariance theorem therefore has coefficient
`sqrt(32B)/(t sqrt(3))` and rate `kappa/2`. Substituting
(21)–(23), summing **every** score site first and then all four
link orientations, gives

\[
 \begin{aligned}
 \left|\operatorname{Cov}_{\rm av}
          \left(Y_e,\frac12\operatorname{Tr}G\right)\right|
 &\le
 \frac{\sqrt{32B}}{t\sqrt3}\,g^2
       \left(\frac32B_T\right)
       (6A_GB_T S_{2\beta})(4S_{\kappa/2})\\
 &=\frac{36\sqrt{32B}}{t\sqrt3}
         A_GB_T^2S_{2\beta}S_{\kappa/2}\,g^2.
 \end{aligned}
 \tag{24}
\]

Consequently

\[
 \boxed{\displaystyle
 |\partial_m\partial_A\log H|
 \le\frac{144\sqrt{32B}}{t\sqrt3}
                A_GB_T^2S_{2\beta}S_{\kappa/2}.}
 \tag{25}
\]

The bound is independent of volume and of positive coupling in
the stated rectangle. A coarse Pauli generator divided by two
has half this price. All spin/color modes and the full score
were used. The independent forest source orbits have no effect
on this source-empty body observable and integrate exactly to
one; they remain present for (17)–(18).

For any piecewise continuously differentiable real coarse path,
held fixed together with its endpoints during mass differentiation
and contained in the same admitted intrinsic domain, integrate
(25) edge by edge. The bare-mass derivative of the log-body
contrast between its endpoints is bounded by the right side of
(25) times
`sum_e integral ||bar U_e^(-1) d bar U_e||` along that path.
This is an actual mass/body cross-response. It is not the
triangular derivative with respect to a trial output coordinate
in the abstract reset theorem.

## 5. Interface to B08 and remaining estimates

The explicit radius (11), the all-degree common-exponent estimate
(17), and the genuine normalized response (25) can now be used
as quantified suppliers for this first canonical physical law.
The scalar mass derivative and all source contacts have been
paid on the same law; there is no volume-sized trace estimate
hidden in the response constant.

The following requirements for the frozen B08 criterion remain:

1. The actual generated history must enter a common admissible
   family at every step, including intrinsic base-field locality
   and the full higher-degree interactions.
2. The original gauge-invariant Ward mass condition must be
   compared with the chosen renormalization mass on that same
   history, with current, finite-volume and normalization errors.
3. Both bare-coupling faces and the coupled parameter derivatives
   must enforce fixed physical output coupling. Equation (25)
   does not prove a nonzero diagonal coupling gain or either
   endpoint sign.
4. The signed physical normalization after the full retained
   Majorana integral and the `z` normalization must satisfy the
   required common bounds. A nonzero lifted body alone does not
   establish these.

No B08/C16 completion, new route score, repeated-scale theorem
or fixed-output interacting trajectory is claimed.

## 6. Finite verification

`verify_joint_mass_coarse_domain.py` verifies the exact generating
sums and rational budget inequalities, a full four-spinor,
three-color Pfaffian/Schur fixture, all three source-kernel mass
derivatives, and normalized mass/coarse response negative controls.
It tests the finite algebra it executes. The common analytic
domain and spatial bounds are proved above from the pinned
actual-law theorems, not inferred from that finite calculation.

