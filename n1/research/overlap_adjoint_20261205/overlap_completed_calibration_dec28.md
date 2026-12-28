# The two independently calibrated equation directions on completed physical tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E07.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **e757989b575f4c0a457f935f9986632a39b7870d**.

Use the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturation strata and one original signed vacuum division. Keep
the increasing schedule, almost-every-coupling and zero-energy
selections and the cutoff limit at fixed selected period before the
period limit. Assume the cited adjoint estimates with their hypotheses,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Designated (1)–(7), §§1–5](overlap_completed_designated_dec28.md)
  **d6ff61d0e6aea0ba98b254749cbf60b75dc095aa**.
* [Forest (1)–(3)](overlap_completed_forest_dec28.md)
  **662224b72c0a9c638e19117d4f50bffc18bae78c**.
* [Inverse (2)–(3)](overlap_local_contact_inverse_dec28.md)
  **28e779ee52c51cc72137d4a8a29db88c6a46b362**.
* [Count §1](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Near (1)–(5), (8)](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [WardLimits (1)–(7), (9)–(12)](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [Deletion (1)](overlap_retained_deletion_dec28.md)
  **7ca6b569683ff28e9a5744b371f5eec95c9c5f27**.
* [DD §§2–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Rank (3)–(7)](overlap_gluino_rank_dec27.md)
  **76b427dfbee7982027d47cee8a6b7d04c1da9512**.
* [Projection (2)–(7)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Scalar (1)–(3)](overlap_equation_scalar_dec28.md)
  **79e6063d5b4a42716f1f194a244271719432d972**.
* [Products (1)–(11)](overlap_equation_products_dec28.md)
  **c4b120b2973f67b1abafc546cf7f96de0f134bde**.
* [Decay (1), §§3–4](overlap_deletion_scalar_dec28.md)
  **6e605e09e924e816c5b2839b5e166a61bc95f332**.
* [Coefficients (2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Application (6)–(8)](overlap_equation_application_dec27.md)
  **dec450381688d2fd4f7a8bd12cf6a28cea29098d**.
* [Hybrid (1), §§2,4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Batches (1)–(5)](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Events (1), (6)](overlap_original_current_events_dec27.md)
  **066f39f36f9cdcb43d754ad9b3caa4b87225b948**.
* [Sewing (2)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Schedule §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Prescription §4](overlap_original_current_prescription_dec27.md)
  **ead8c229f462735691838a261f357c34e3747886**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [PhysicalWard §§1–3](overlap_original_current_ward_dec27.md)
  **5ebe06f7204ec638758fd011d6a364b08e2ecc68**.

## 1. The two coefficients

Fix the detector in Rank (3)–(5) once for each reflected output.
Its interior level stays fixed when the event level $q$ varies.
Take the null vector $U_*$ there, the coefficient functionals
$\alpha_1,\alpha_2$ at reference spacing $a_r$ of Projection,
the current multiplier $Z_N=k_1/(a_N\Lambda_N)$ and the relative
link coefficient $q_N$ of Products. For the gluino and gauge
equations $\mathcal E_1,\mathcal E_2$ with both charge inputs, use
$$
 \begin{aligned}
 \beta_N(U_*)&=a_r^4(\alpha_1(U_*)+\alpha_2(U_*)/q_N),\\
 \lambda_N(U_*)&=a_r^4\alpha_2(U_*)/(Z_Nq_N),\\
 R_N&=q_NZ_N\mathcal E_2-Z_N\mathcal E_1 .
 \end{aligned}                                                     \tag{1}
$$
Write $a=a_N$, $M=a_0/a$, $y=x_N=x+(11/(3\pi^2))\log M$.
At each sufficiently large selected period $d$, beyond its cutoff
threshold, Scalar (2) and Decay (1) give for every $\epsilon>0$
$$
 \frac{|\beta_N(U_*)|}{Z_N}\le C_{\epsilon,d} M^\epsilon,\qquad
 \frac{Z_N}{|\beta_N(U_*)|}\le C_{\epsilon,d}y^{-1/6+\epsilon}.
                                                                    \tag{2}
$$
Constants here include the fixed detector. Coefficients (2) gives
$q_N\to1$. Thus the two rows $\beta_N(U_*)\mathcal E_1,R_N$ have
determinant $\beta_N(U_*)q_N Z_N\ne0$ in the original basis.
Their determinant does not establish independence of the limiting
observations. Rank gives that test separately. Indeed
$m_B(U_*)=0$, $m_A(U_*)m_B(V_J)\ne0$ for the two fixed readings
$m_A,m_B$ and the current vector $V_J$ of Rank. These observations
use the detector in that theorem. No rank assertion on a vacuum
with only elementary measurements is required here.

Take the physical polynomial list $I$ of WardLimits §1 with its
initial changes, retained prescription at $t$ and arbitrary fixed
finite weights, derivatives and coincidences. Use its full
measured list $K$, including shared births, bounded deterministic
local profiles, transported rows on both square budgets and the
joint Borel tests of the common graph $W_0$. We extend the two
limits of Products (2) to this family in §4. Only one distinguished
microscopic equation continues. Its contacts with the measured
positions are treated separately below.

## 2. A positive spacing power on each nonempty designation

Use the coefficients $Y_L$ of Designated on $K$, requiring the
measured labels in $L$ to come from Near (2). First perform the
combined equation square correction and discard entire scalar
records of Near (1) touching $L$. Take the physical occurrence
$U=Z_N\mathcal E_1$. Use the actual physical to local numbers $P$,
the signed matching $\mathcal C$ with the exact passive response
(single shift less its number), and the direct transported equation
terms $D_L$ of Designated (1). Use exact complements for all three,
with their inherited restrictions, ordering and draws. At fixed
$q,t,d,I,K$ and smooth compact physical test ball, for every
$\varnothing\ne L\subseteq K$ we have, for some $c>0$,
$$
 \boxed{\displaystyle
 \frac{|\beta_N(U_*)|}{Z_N}
   \left\|\left[e^{-P}\mathcal C Y_L-D_L\right]_K\right\|_{\rm inv}
   \le C_{q,t,d,I,K}M^{-c}
        \prod_{\substack{i\in K\\\mathrm{measured\ rows}}}
                                 \|f_i\|_{\rm row}.}                \tag{3}
$$
Here $f_i$ are the measured profiles and the norm is the
invariant variation of Designated, also allowing the indicated
finite-level singlet operation. In (3) $D_L$ can instead act on
the order zero Taylor term of Designated (6). Each placement
retains its own coefficient.

To prove this, remove the local mixed exponential $e^{B_L}$ as
in Designated (4). Two facts improve the rate there.

1. The physical row is linear. There is no numerical triple,
   including in the restoration. The passive response uses its
   exact stencil. The single-shift difference in Inverse is
   identically zero by Designated §2.
2. In the sector with no unpaired path the main assignment of
   Inverse (3) requires an empty active local list. Every measured
   position would then be in a scalar record, including the
   restored $B_L$ pairs. All these records avoid $L$. Thus this
   assignment is absent. This argument applies on each complement
   of $B_L$ because $L$ is still present. There is no comparison
   of gauge averages on an untouched physical row in this sector.
   The error of Inverse (3) gains $2/15$ powers before losses.

For clarity, with $m$ unpaired paths the prices of Designated (5)
for $m\ge2$ give at least $3/4-1/2=1/4$ after the physical cost.
One output multiplication gains at least $3/8+3/2-1/2=11/8$.
With one ordinary path hitting the slot and active local labels
the margin is $3/8-1/2+2/15=1/120$. With a centered path and
local ordinary labels one gains at least $1$ against the same
loss $1/2-3/8$. With only local equations active use the last
paragraph of Designated §2 to remove the half power. With no
active local label Forest (1) supplies the positive power
$\min(1/100,1/(10(b+1)))$ for $b$ widths counted there.
This last bound uses the physical singlet read with $W_0$ fixed.
The loss from the widths and scalar placements is at most a
polynomial in $1+y$ in addition to arbitrarily small power losses.
The direct term has one slot. For its Taylor error divide the
difference by $a$ on the retained displacements, as in Designated
§4. This cancels the extra $a^{-1}$ there. The same margins apply,
including the terminal rotation with the color-independent
Taylor difference, and the tails allow every power.

Take the minimum of these positive margins over the finite
restrictions and width counts. Use less than half the minimum
for all losses together, including the first inequality of (2).
Restore the bounded $e^{B_L}$ and use Designated §5 for joint
tests and actual close factors. This proves (3). The same
unscaled proof holds for the linear clover currents, with the
extra physical derivative where needed. Multiplying the general
$y^{-1/30}$ estimate of Designated (2) by the first bound in
(2) would not give (3).

The inverse of (3) has the direct contribution, the actual
numbers and the positive passive matches. Each consumes $U$.
Scale the whole restricted expression once. In particular no
coefficient depending on the cutoff multiplies a limiting
replacement for its complement.

## 3. The continuing term at a physical separation

Use the coefficient $\nu_q$ of WardLimits with the original
polynomial operations on $I$. On each record let $A$ be its
unpaired set, the positions used in Near (2). Multiply only
these ends by $G_A$ of WardLimits (2), leaving the scalar
records fixed. Suppose the distinguished test has a positive
physical gap from all remaining physical arguments, and take
$t$ sufficiently late for this gap. On the same unit balls, for
each $p>0$,
$$
 \boxed{\displaystyle
   \|\nu_q(\beta_N(U_*)\mathcal E_1,I)\|_{\rm TV}
                  \le C_{p,q,t,d,I,K}M^{-p}.}                      \tag{4}
$$
Use variation on the common measured graph after the physical
evaluation. The unmeasured version also holds. There is no gap
condition from a scalar pair or from the interior of a gauge path.

Indeed at fixed links use the row $u$ of Deletion for
$Z_N\mathcal E_1$ and the half-overlap $D$. In Near (2) the
physical source is $D^T u$. Write $C$ for the charge matrix,
$r=\sqrt a V^T\eta$ for the ordinary column, $F^T\xi$ for the
equation column before $D$, and $z=B_t^T\zeta$ for the retained
output. The columns in the following display have the fine-site
factors of Near (3) on $r,F^T\xi$ only. The factor linear in
the distinguished source multiplying the remaining word on the
left is
$$
 \frac{\beta_N(U_*)}{Z_N}
 \left(u^TC^{-1}r+u^TDC^{-1}F^T\xi+
                              u^T(1-D)C^{-1}z\right).              \tag{5}
$$
In fact deletion in the centered word gives
$u^T(1-D)C^{-1}(r+z)$ and the direct part gives
$u^TDC^{-1}(r+F^T\xi)$, with the same ordered deletion sign.
This is Deletion (1) applied to Near (2) at each root. It is a
polynomial identity for arbitrary finite columns. It therefore
passes to every stated row, also for the two different uses of
the same elementary source in Near (1) and (2). Equivalently
fix the scalar record first and extract only its complement in
(5). Mixed birth terms, noise choices and the shared square
subtraction are then unchanged. No kernel line was divided out.

The first summand vanishes by the fine end gap. In the second,
the half-overlap kernel to the equation end is exponentially
small. In the third, extraction of the output deletes just one
surviving retained slot. A slot already used by a mixed block
cannot be deleted again. At fixed $t$ each surviving slot read
by $I$ has the buffer of DD §2. In detail, a neighborhood of
width $8b_l a_l$ at level $l$ leaves at least
$(8b_{l+1}+2)a_{l+1}$ after the step, with $b_l$ as there.
Take the initial buffer and stencil radii smaller than half the
physical gap by increasing $t$. Terms from a numerical block
supply no slot. The remaining columns reach only microscopic
letters in the enlarged supports of the retained fields.
Conditional probabilities on unused draws integrate to one.
A draw used also by a measured multiplier can instead be kept
fixed in this support argument. No variation of a link or a
conditional law occurs in (5).

Thus for some fixed $\delta>0$ the nonzero kernels left in (5)
are bounded by $C\exp(-c\delta/a)$ by DD §3. All coefficients may
now be expanded absolutely outside the microscopic word. In Count
(1) the factor $|w_{h,X}|h^{-2}$ on a cell of side $h$ and root
$X$ is at most one. The ordinary and equation half powers, all
sites and widths, ranks, gauge averages and scalar records cost
at most a fixed power of $M$ for a fixed list. The retained
columns have the polynomial counting bound of DD §2. The word
degree is bounded independently of $N$. Apply DD (3) to each
remaining ordered microscopic word, retaining the original
signed division and allowing its bounded history multiplier.
This costs at most a fixed power of $y$. With (2) we obtain
$C M^C\exp(-c\delta/a)$, proving (4). All separation and
buffer arguments can be applied on the finite product boxes
of WardLimits §3. On a joint test the original measured
profile is only multiplied by the extra site factors.

The physical evaluation matters. An arbitrary retained
exterior test could put a letter at the distinguished support
in (5). In particular the detector of Rank is not subject
to (4) when it has such a letter.

## 4. The two products and the full null space

In Products §4 take $V_N$ to be the projection of $U_*$.
Use its single physical batch with $I$, including all initial
changes and numbers. Take its weight $9/2$ in the sense of
that section, so the derivative of a current profile is inside
the singleton. The test derivative on an initial block precedes
the later multipliers. On a term consuming the distinguished
label take the resulting expression entirely at $t$. On a term
where it survives take
$$
      \beta_N(U_*)\mathcal E_1(f)
              +\lambda_N(U_*)J_N(\partial^c f)                     \tag{6}
$$
at $N$, where $J_N$ is the original current and $\partial^c$
the positive central profile derivative. Here $f$ stands for
the entire resulting test in its distinguished argument.
Apply Near (3) also on this term. Thus in $\nu_q$ take
$\partial^c(G_A f)$, with the fine sites held fixed. Subtract
$\lambda_N(U_*)$ times the integrated current
$\mathsf T_{N,q}(J_N,I)$ of WardLimits on the **initial**
derivative, with its original coefficient and division. Call
the result $\mathcal B_N(\beta_N(U_*)\mathcal E_1)$ as in
Products. Use this notation on the enlarged family only for
the prescription specified here and in §5.

Here are the changes from the original coefficient. On the
unchanged physical singleton the leading gluino test is
$G_A F_q\Phi$ for the original joint test $\Phi$ and physical
pair multiplier $F_q$ of Application. Its change is
$-(1-G_A F_q)\Phi$. The two current tests after subtraction
give, before their common scalar,
$$
  \partial^c(G_A F_q\Phi)-G_A\partial^c\Phi
    =-\partial^c((1-G_A F_q)\Phi)+(1-G_A)\partial^c\Phi .
                                                                    \tag{7}
$$
Other terms contain the incident operations of Products §4 and
Application §3. As in WardLimits §2, expand
$1-G_AF_q=1-F_q+F_q(1-G_A)$ on the actual positions. Near (4)–(5)
and (8) recover each elementary incidence in this expansion.
For each such nonempty set use (3) on its own, before any sum
over sets, and its current version with the bounded
$\lambda_N(U_*)$ of Projection (4). The order zero direct
term for a differentiated test uses the differentiated product.
All extra terms are incident, in the sense of Application (7)
and WardLimits (4). In particular if both lists are empty
the original coefficient is unchanged. If just $I$ is empty,
measured contacts may still be present.

For convergence, keep $q,t,d$ fixed first, with $t$ large for
the finitely many margins of the batch. For every surviving
term (4) removes the gluino piece on **both** sides of the
comparison with the bounded discrete measured factor of
WardLimits §4 times the unmeasured insertion. The current
piece has the same comparison by WardLimits (7). Apply that
estimate to the resulting smooth test on each product box,
taking the central difference after multiplication in $\nu_q$.
In its proof the nonempty active sets have the spacing gain
of WardLimits §3 also with this derivative. The empty active
set has $G_A=1$. Thus at this step no current derivative has
been commuted through an event. The unmeasured replacement of
(6) is justified by the exact equality
$$
 \begin{aligned}
 \beta_N(U_*)\mathcal E_1(f)+\lambda_N(U_*)J_N(\partial^c f)
   ={}&a_r^4\big(\alpha_1(U_*)\mathcal E_1(f)
                            +\alpha_2(U_*)\mathcal E_2(f)\big)\\
     &+\lambda_N(U_*)\big(J_N(\partial^c f)-R_N(f)\big).
 \end{aligned}                                                     \tag{8}
$$
Products (5)–(6) compares (8) to the singleton $O(V_N;f)$ on
the unmeasured incoming ket at $t$ with error $C_{t,d}M^{-1/20}$.
Apply the remaining operations of $I$ only now, in their original
order. They are bounded at fixed $t,d,I$. Hybrid (1) gives the
all-original physical comparison at lower fixed $s$ on these
separated groups. The total error per surviving term is at most
$$
 C_{q,t,d,I,K}\big(e^{-c y^{1/40}}+M^{-1/20}\big)
          +C_{q,s,d,I,K}(a_{t-1}/a_s)^{1/20},                     \tag{9}
$$
using (4) with $p=1$. For consumed terms use Sewing (2) and
Hybrid (1) on the one retained group as in WardLimits §4.
For the current subtraction use WardLimits (7) in its original
order. In (9) we still use $\mathfrak m_N$ of WardLimits (7).
Switch it to the discrete measure of Sewing (2) on the shared
graph only **after** the physical comparison. The two measures
differ by at most $C_d y^{-1/60}$ by WardLimits (9), including
the local site means and intervening gauge widths. The physical
batch terms on the fixed basis are bounded at fixed $q$ by
Hybrid and Events. Thus the switch adds at most
$C_{q,t,d,I,K}y^{-1/60}$, giving the common comparison of
WardLimits (10). No bare coefficient enters this switch.
Use the joint orders of WardLimits §3
increased for the declared derivatives. The additional
fine-site variables occur in the smooth multipliers. Their
separate expansion requires no differentiation of a measured
profile.

Thus after the cutoff and retained comparisons the physical
expression is the batch on the projected field minus the
current batch times the inner scalar. The fixed-basis event
error is bounded by $C_{s,d,I}(a_q/a_0)^{1/8}$ by Events (6).
Choose $q$ first for this error, $t$ next for the fixed gaps,
then the cutoff onset for (3), (9), Sewing, and convergence
on the enlarged finite list of Prescription §4. This is a
common diagonal as in WardLimits §5. In particular there is
a uniform bound on the *completed* expressions for each
fixed ball on this tail. Telescoping truncations cost the
larger discarded square norm at each omitted row times the
other norms. The fixed-graph Borel expansions use their
summable tails. This passes to the completed rows of Schedule
and then the local period tests of Volume. The projected vector
has successive limit $U_*$ and the subtracted scalar has
successive limit $\lambda(U_*)=0$ by Rank. Only the outer
zero is needed.

For $R_N$ use the linear combination $q_N$ times WardLimits
(3) for $Z_N\mathcal E_2$ minus (3) there for $Z_N\mathcal E_1$.
This preserves the gauge row including all its deletions and
the common derivative placements. With $\mathfrak m_{J_{\rm meas}}$
the limiting measured coefficient, $T$ the specified physical
product, $J$ the limiting current and $\partial$ the positive
profile derivative, the two limits are therefore
$$
 \boxed{\begin{aligned}
 \lim_d\lim_N\mathcal B_N(\beta_N(U_*)\mathcal E_1)
     &=\mathfrak m_{J_{\rm meas}}\otimes T(O(U_*;f),I),\\
 \lim_d\lim_N\mathcal B_N(R_N)
     &=\mathfrak m_{J_{\rm meas}}\otimes T(J(\partial f),I).
 \end{aligned}}                                                   \tag{10}
$$
For the second line use WardLimits (11). Both lines agree with
Products (2) on the common physical tests. This is an equality
of limits. Reordering uses the sign of the whole permutation
once. Use the reflected calculation for the opposite output.

The same calculation gives the projected product for **each**
$V$ in the null space of Projection §1. In (6), (8) and the
batch use $V$ in place of $U_*$, retaining its own initial and
consumed terms. Omit the final current subtraction when seeking
$T(O(V;f),I)$ itself. Indeed the coefficient ratio
$\beta_N(V)/\beta_N(U_*)$ is bounded on the unit ball by Rank
(6) and $\lambda_N(V)$ by Projection (4). Thus (3), (4), (9)
apply in operator norm on this finite-dimensional space by
expansion on a fixed basis. No inverse of $\beta_N(V)$ is
needed. Restoring the subtraction gives the difference of the
physical product and $\lambda(V)T(J(\partial f),I)$, with
the common measured factor. A null direction with vanishing
singleton readings may still have its own incident blocks
on a composite product. Rank (7) alone would not remove them.

## 5. Keeping the original coefficient of the variation

Use Products (8) with the completions of (10). Explicitly,
$$
 \begin{aligned}
 \mathcal B_N(Z_N\mathcal E_1)
   &=\frac{Z_N}{\beta_N(U_*)}\mathcal B_N(\beta_N(U_*)\mathcal E_1),\\
 \mathcal B_N(Z_N\mathcal E_2)
   &=q_N^{-1}\big(\mathcal B_N(R_N)+\mathcal B_N(Z_N\mathcal E_1)\big).
 \end{aligned}                                                     \tag{11}
$$
Their leading coefficients are exactly the indicated pure
rows. By (2) with $0<\epsilon<1/6$ and (10), the first has
limit zero and the second has limit
$\mathfrak m_{J_{\rm meas}}\otimes T(J(\partial f),I)$.
This extends Decay §3 on common physical tests.

Write $\Delta$ for (11)'s first expression minus the first
equation prescription of WardLimits (3). By the definition of
$\mathcal B_N(R_N)$ the second difference is exactly $\Delta/q_N$.
Hence the change of the variation in the order
$Z_N(\mathcal E_1-\mathcal E_2)$ is $(1-q_N^{-1})\Delta$.
Both separate differences have the **same positive** limit
$\mathfrak m_{J_{\rm meas}}\otimes T(J(\partial f),I)$, supported
on physical incidences by PhysicalWard. This is the common
contact found on the smaller domain in Decay §4.

For the six breaking parts $Z_N b_i$ use WardLimits (3) plus
$e_N^i\Delta/q_N$, with the original gauge coefficients
$e_N^i$ of Coefficients (2). These are incident changes since
the leading pure coefficient cancels in $\Delta$. By Products
§5 the change in the sum less the variation is exactly
$$
  \left(\frac{1}{q_N}
         \sum_{\substack{1\le i\le6\\\mathrm{breaking\ parts}}}e_N^i
                            -(1-q_N^{-1})\right)\Delta
      =\left(\frac{q_N-1}{q_N}-(1-q_N^{-1})\right)\Delta=0 .
                                                                    \tag{12}
$$
Thus WardLimits (12) holds at every such cutoff, with the same
finite current restoration. The six limits are unchanged since
$e_N^i\to0$ individually and $\Delta$ is bounded on the tail.
This preserves the original variation coefficient and the
ordered sum. It does not determine the transformation of each
bare field, insert two simultaneous microscopic equations,
or give separate limits of all unsubtracted inverse terms.
No assessment is made here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
