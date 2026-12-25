# The measured Ward zero and the complete local scalar on one trajectory

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap B08.5 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [action](overlap_charged_action_dec25.md),
[scalar](overlap_charged_scalar_dec25.md),
[ball](overlap_charged_ball_dec25.md),
[bare](overlap_charged_bare_dec25.md) and
[refit](overlap_charged_refit_dec25.md) through
**ede20e89b30184498f5bfbed01ecae6b9dcaf3cd**.
We apply [B08.5](../../milestones/B08_refinement_1_1.md)
to the adjoint overlap measure. We claim the
exact-root alternative on this interacting
family. The comparison below is local in
the mass parameter.

## 1. One family and one physical prescription

Use [trajectory (1)–(9)](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**.
The gauge links are periodic, with trivial
center background. The single adjoint
Majorana has periodic space and antiperiodic
time. Use the original smooth collar, Haar
probabilities and positive Grassmann exponent
with the half-normalized $D_m$. Put
$$
 \begin{aligned}
 d&=3^i,\qquad n_s(i)=d/a_s,\qquad
        a_s=(n_0 L^s)^{-1},\qquad 0\le s\le N,\\
 \beta_{\rm bare}&=\beta_N-2\kappa
    =x_*-2\kappa-
       \sum_{\substack{0\le j<N\\\mathrm{levels}}}(u_{g,j}+u_{f,j})
      +\sum_{\substack{0\le j<N\\\mathrm{levels}}}
                   \Delta_j(\boldsymbol\beta),\qquad
                       m=0 .                                      \tag{1}
 \end{aligned}
$$
Here $n_0=32\cdot3^{j_0}$, $L$ is the fixed
large power of three and $\kappa$ is the bare
collar slope. The two kinetic data are the
actual line Hessian $\beta_0=x_*$ and projected
wave $W_{\pi/n_0}=0$ read in trajectory §1.
The former is gauge invariant by the constant
color independence and the Hessian on gauge
orbits in reset §3, the latter uses the
singlet kinetic coefficient at flat links.
Use the real target of
[target §2](overlap_division_target_dec24.md)
after the further countable exclusion in
[residue §4](overlap_charged_residue_dec25.md),
blob **b20784ba5ae0c2c7493fca72f976bfabae291ab4**.
This is one nonempty full-measure choice in
the indicated interval. No individual target
value is asserted computable by this selection.

Use the [original prescription](ward_mass_response.md),
blob **bfeb3590a2e32586bb552a71563ea9ea547b0acd**,
at **both** $t=n_N(i)/3$ and $t=(3a_N)^{-1}$
on the tail of residue §4. In physical units
these are $d/3$ and $1/3$ respectively.
All factors are independently integrated
over the same law. Use the separated clover
probe $\chi$ and the spatial sums of
$\chi,S_4,T_4$ with exactly the two trace
maps there, the latter currents differenced
at $t+1,t-1$ with coefficient $1/2$. The
order is sink, then probe. Write
$$
 \begin{aligned}
 P&=s_2\tau_1-s_1\tau_2,\qquad
 \delta=c_1\tau_2-c_2\tau_1,\qquad
 A=(s_1 c_2-s_2 c_1)/\delta,\\
 \frac{\mathfrak m}{a_N}
     &=\frac{P}{a_N\delta}
       =\frac{2m}{a_N}+
               \frac{b_1\tau_2-b_2\tau_1}{a_N\delta}.               \tag{2}
 \end{aligned}
$$
Here $b_i$ with a spin-trace index are the
full defect readings with $2m\chi$ removed,
as in that prescription. The current
coefficient $A$ is fitted, never suppressed.
Equation (2) uses the original uncorrected
finite currents and their exact defect.

Reapply the full response directly on (1).
For each complete ordered test $O$, between
any finite differentiable choices of the
two bare parameters, its normalized derivative
is
$$
 \langle\dot O+O L_{\rm ins}\rangle
           -\langle O\rangle\langle L_{\rm ins}\rangle,\qquad
 L_{\rm ins}=\tfrac12\dot m\,\lambda^T C(1-D)\lambda
  +\tfrac12\dot\beta_{\rm bare}
          \sum_{\substack{p\\\mathrm{plaquettes}}}\operatorname{Tr}U_p .
$$
Here $\lambda$ is the microscopic fermion.
This follows by differentiating the compact
gauge integral of the finite polynomial. A
parameter-dependent compensator is included
in $\dot O$ and a constant gauge normalization
cancels. Coefficient extraction uses the left
source sign $(-1)^{k(k-1)/2}$ for $k$ odd
rows and all contacts of action (3).
A link derivative differentiates every
transport and the smooth weighted collar.
Inserting the exact unit kernels before
differentiation gives the same answer by
finite integration. Repetition proves the
mixed responses, wherever the integrated
denominators are nonzero.

No estimate at a different prescribed $K_0$
is imported. The real massless partition is
strictly positive at every finite cutoff by
[measure §5](measure_and_chiral.md).
The two-row cofactors on any singular field
vanish since the nullity is at least four
by quaternionic pairing and the untwisted
index. The separated equal-chirality contact
vanishes on invertible fields. The higher
cofactors are retained, also upon differentiation.
Trajectory (7) and residue (6) therefore give
on (1)
$$
   c_1=s_2=\tau_2=0,\qquad
   \delta=-c_2\tau_1\ne0,\qquad
   P=0,\qquad \partial_m P\ne0 .                                   \tag{3}
$$
The derivative in (3) is the **interacting**
finite-regulator conclusion of nonidentity
and joint target selection. The positive
lower bound in residue (5) was on the
weak-coupling residue. It is not used as
a lower bound on (3).

## 2. Equality of the two zero conditions

Use either the fixed kinetic parameters of
ball §4 or the simultaneous exact fit of
refit (1)–(4). In the two cases write $f$
for the corresponding signed coefficient
$\mu_0/a_0$, as a function of the physical
parameter $u$ there. It is a dimension-one
coefficient of the full renormalized local
logarithm. At scale $s$ the analogous
coefficient is $\mu_s/a_s$. Its action
on a complete local mass insertion, including
the induced fourth-degree contraction, is
scalar (5). The opposite-type short constant
has no independent invariant coefficient.
Action §4 removes both same-type tensors
at the critical point at **every** scale,
including their long supports and all
higher-degree reductions. This gives more
than vanishing of one spin trace. The
positive signed tangent and thermal pair
test of scalar (2)–(4) distinguish this
coefficient from a pure source contact.

For the chosen path set
$$
 H(u)=\mathfrak m(u)/a_N,\qquad
 h_1=H'(0)
   =\frac{b_N(0)}{a_N}
         \frac{\partial_m P(0)}{\delta(0)}\ne0 .                   \tag{4}
$$
Use $b_N(0)=b_N$ for the tangent in scalar
(3). The bare gauge variation drops out
because $P(\beta,0)$ vanishes identically,
and $m'(0)=b_N(0)$ also under refitting.
We now specify sufficient conditioning
without a uniform unscaled determinant floor.

Take a closed disk of radius $R>0$ inside
the analytic parameter domain, with $R$
also within (5) of ball or (4) of refit.
Let $Z$ be the physical vacuum along the
path and $\delta_{\rm u}=Z^2\delta$,
$P_{\rm u}=Z^2 P$ the products formed from
undivided readings. These products mean the
polynomial continuations before any division.
They are holomorphic by §1. For any such
function $Q$ let $M_Q$ be its maximum modulus
on the disk. For $Q=Z,\delta_{\rm u}$ take
$$
 R_1=\min\left\{\frac R2,\frac{R|Z(0)|}{4M_Z},
      \frac{R|\delta_{\rm u}(0)|}{4M_{\delta_{\rm u}}}\right\}.
$$
The geometric Taylor bound at $|u|\le R_1$
makes each modulus at least half its value
at zero. Hence $H=P_{\rm u}/(a_N\delta_{\rm u})$
is analytic there and has a finite maximum
$M_H>0$ there. For
$$
    |u|\le R_2=\min\left\{\frac{R_1}2,
                          \frac{|h_1|R_1^2}{4M_H}\right\}
$$
the sum from Taylor degree two gives
$|H(u)-h_1 u|\le 2 M_H |u|^2/R_1^2
\le |h_1u|/2$. This proves the precise
relation
$$
 \boxed{\displaystyle
   H(u)=\frac{2\mu_0(u)}{a_0}
        \frac{H(u)/u}{2f(u)/u},\qquad
   \frac{|h_1|}{6}\le
       \left|\frac{H(u)/u}{2f(u)/u}\right|
                           \le \frac{3|h_1|}{2}.}                  \tag{5}
$$
Here $\mu_0(u)$ denotes evaluation along the
path. At zero use analytic continuation of
the two difference quotients. The bounds
follow from $1/2\le|f(u)/u|\le3/2$.
Thus the multiplier is an analytic unit
at each required cutoff, including the
common fitted solution. Intersect the two
radii for the two sink choices. In the
physical part of this neighborhood
$$
 \mathfrak m/a_N=0
    \quad\Longleftrightarrow\quad u=0
    \quad\Longleftrightarrow\quad
               2\mu_0/a_0=0 .
$$
The factor two is the half-overlap conversion
of scalar §4. Both sides are in the original
physical length units. There is no approximation
of a Ward defect by its free value.
## 3. Source and locality domains on this same path

Here the needed estimates are on the critical
path $u=0$. We specify which ones are local,
which use division and which are exact finite
identities.

1. At every depth and period the full
   unmarked integration is [startup (1)](overlap_occupied_startup_dec24.md),
   [reset (1)](overlap_occupied_reset_dec24.md)
   and trajectory (4), with the actual
   clipped rows, regular exponent, reference
   displacement and disjoint exceptional
   assignments. The locality proof of
   action §3 applies to its projected
   logarithm on the chart. On the entire
   measure the arrays are the untruncated
   ones, with six derivatives on regular
   domains and values on the flagged domains.
   A support reaching a fixed physical
   distance $\Delta>0$ costs, on a fixed
   box $B$, at most
   $C_B L^{4s}\exp(-c\Delta L^{19s/20})$
   by [continuation (1)](overlap_division_continuation_dec25.md).
   This is summable in $s$. The same
   statement at reduced rate holds for
   the projected local kernels by action
   §3 and the bare calculation. No inverse
   of a vanishing pointwise Pfaffian or
   exceptional line has been used.
2. For the measured polynomial at any
   finite cutoff use [chain (1)–(5)](overlap_occupied_chain_dec24.md)
   and [joint (1)–(4)](overlap_division_joint_dec24.md),
   blob **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
   The physical gauge map is the original
   triple link. At every ternary width $h$
   up to $3^J\le d/(32a_N)$, the ordinary
   and equation rows are
   $(a_N h)^{5/2}f_h^T\chi_k$ and
   $(a_N h)^{3/2} h^{1/2} f_h^T Q_hD\lambda$
   with $h=3^k$ here denoting the width,
   distinct from the letter weight.
   Use the two counting bounds of joint
   (1), and the profile extensions there.
   The equation self-contraction is
   removed as there. The mixed coefficient
   is $v_p^T C^{-1}v_q$ for equation
   then ordinary rows, with
   $v_h=(a_N h)^2Q_h^T f_h$ before summing
   widths. The fine ordinary contraction
   uses $a_N C^{-1}$ and the shared birth
   on widths $h,h'$ adds
   $a_N(\min(h,h')-1)C^{-1}/2$.
   These signs refer to left sources.
   Continuation §3 transmits every old
   contact and the new mixed contacts
   before gauge projection, with the new
   noise exponent $(\eta')^TC^{-1}\eta'/6$.
   Every coordinate can be tested by a
   nonzero multiple, and the inverse
   Berezin map gives every complementary
   coefficient. In particular the full
   connected and amputated source identities
   of [Legendre §§1–4](full_source_legendre_axial_dec07.md),
   blob **6bf054b919411cb4bde43e428df8ca2a752c26c7**,
   apply directly at (1), since they use
   no coupling restriction. Their (17)
   gives $2/\ell$ for quadratic amputation
   at physical spacing at least $\ell>0$.
   This is separate from the locality proof
   for (4) of action.
3. Keep all 24 and six current and pair
   coordinates, their inverse transport,
   coincident preimages and diagonal
   scalar terms in continuation §2.
   Their respective single, quadratic,
   higher and residual scalar bounds at
   scale $s$ are
   $Cr L^{-9s/100}$, $Cr^2 L^{-2s/25}$,
   $Cr^2 L^{-s/25}$, $C_B r^2 L^{-11s/25}$.
   Use the same compact profiles, supports
   and link tests, including the gauge
   marks of that section. Ball (1)–(3)
   add the physical mass marks at the
   microscopic end without any nonlinear
   change of the bare mass. In (6) all these
   additional mass variables are set to zero.
   Their joint local estimates in ball do
   not claim a new bound for nonzero mass
   with arbitrary later noisy tags. For
   the critical joint observations use the shrinking
   physical birth and all incident terms
   of continuation §3. For every allowed
   continuation the common integrals use
   their actual vacuum, without separate
   conditioning on each gauge fiber. In
   particular continuation (4) bounds the
   **whole** coefficient sum with its radii by
   $$
      C e^{C_B r^2+(M+w_0+C K r)V_0}
       + C\left(a_N^{\varepsilon/2}
           +L^{-N/12}+x_N^{-6}+L^{-(t-1)/40}\right),                \tag{6}
   $$
   where $t=\lfloor(\log_L\log x_N)/8\rfloor$
   now labels the mixed birth and
   $V_0=n_0(i)^4$. The same sum at half
   radii from degree $k$ gains $2^{-k}$.
   This bound is independent of ultraviolet
   depth at fixed physical period after the
   specified onsets. It retains the whole
   rank sum and the joint noise. It is for
   the physical tests used in the construction.
   The raw two-spin fit (2) itself only
   requires the exact finite response and
   (3)–(5), so its unsmeared bare rows
   have not been inserted into (6).
4. Use the common subsequence, fixed
   classes, larger widths, gauges, rays,
   ordered products and distributions of
   [limits §§1–5](overlap_spectrum_limits_dec25.md)
   and [witness §§1–3](overlap_spectrum_witness_dec25.md).
   The measured continuation and actual
   local reading are connected by (1)–(3)
   of action, with the real column used
   at each occurrence. An auxiliary column
   never replaces a measured tree. The
   limits here are at fixed physical torus.
   The countable exclusion in §1 is made
   **before** any extraction depending
   on the real target.

For clarity about removal of the microscopic
spacing, for every fixed $s,i$ the complete
intrinsic positive-degree logarithms at that
resolution can be retained on the weak chart
in this extraction. Embed the projected
tensors by the orthogonal projections into
the finite ambient site exterior space there.
Every degree is bounded with its gauge jets
through six on a smaller common neighborhood
by action §3, since $x_s$ and the number of
sites are now fixed, with uniform band and
displacement estimates. The graph projection
and the coefficient tensors therefore admit
a simultaneous subsequence on compact
subcharts by Arzelà–Ascoli through order
five. One may retain the field-dependent
scalar difference from identity in the same
way by subtracting the extensive constant
and using the prescribed scalar rows. Take
a countable exhaustion and diagonalize over
$s,i$. This can be done together with the
analytic scalar limits in ball §4 and
refit (4), by Cauchy on smaller disks.
The zero and the inverse inequalities are
closed under this convergence. The tensors
with forbidden charge stay identically
zero. There is no requirement that the
reference resolution be the last possible
one: any fixed $s$ is retained and
$a_s b(x_s)$ tends to zero with $s$.
We use no convergence of a scalar body
before compensation and no logarithm on
a branch with zero scalar.

In particular the actual bare trajectory
has zero additive mass shift, and
$$
    n_N(i)\mathfrak m
       =d\,\mathfrak m/a_N=0,\qquad
        \mu_s/a_s=0\qquad(0\le s\le N).                            \tag{7}
$$
All these equalities hold before the
limits, hence also on every permitted
diagonal. The derivative and denominator
radii in (5) can shrink with cutoff and
period. They suffice because (7) is exact.
No claim is made about arbitrary approximate
zeros outside these radii, the existence
of a particle pole or a mass gap. The
volume dependence in (6) remains for
C14.2 and C18. This proof is for this
adjoint overlap family only.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
