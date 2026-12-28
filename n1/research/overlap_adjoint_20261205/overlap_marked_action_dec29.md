# Varying specified arguments of a completed polynomial product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **bcc81d35fe4d15415e41fb99c210034f8fbc4871**.

Use the same fitted massless SU(2) adjoint Majorana half-overlap,
periodic links, four antiperiodic spin axes, fixed orientation, smooth
collar, zero angle, trivial imposed center, positive exponent, all
saturation terms and one original signed vacuum division. Use the common
delay, coupling and vacuum selections. The hypotheses of the cited
estimates are in force. In particular [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
pp. 954–955, Proposition 118.6 and Lemma 118.7, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**, transfer the whole
ordered product on common draws. Their separated factorization is not
applied at an incidence.

* [FE (13)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Null (2)–(7), (12)–(22)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Products (3)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Finite (1)–(3)](full_amputated_susy_contacts_dec07.md)
  **73708757cad3fc2c050edf3ba5194a867465bc37**.
* [Breaking (2), (12), (14)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Coefficients (1)–(3)](overlap_local_ward_coefficients_dec28.md)
  **5f5045f046215936ef2077bd1f3862057f91c112**.
* [Contacts (1)–(5), §§2–4](overlap_full_action_contacts_dec26.md)
  **8bfeb1bac0f827d795692e19a75b7237e6197959**.
* [Ward §§1–4](overlap_full_action_ward_dec26.md)
  **607f2d52319db1f4cb2e03dc23d88e2f89852852**.
* [Line (4)–(5), §5](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Weak graph (1)–(5)](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Output (1)–(5)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Incidence (1)–(6)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Current (1)–(5)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Projection (1)–(7)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Rank (4)–(8)](overlap_gluino_rank_dec27.md)
  **76b427dfbee7982027d47cee8a6b7d04c1da9512**.
* [Calibration (1)–(12)](overlap_completed_calibration_dec28.md)
  **c6cecfe8646bb7ec0c93585b7b1e3e3b778b9154**.
* [Curvature (1)–(12)](overlap_completed_curvature_dec28.md)
  **7d10592356da699c89551b909406a988027e417d**.

## 1. Keep the marks before differentiating

Use [Incidence §1](overlap_variation_incidence_dec27.md). At period $d$
and cutoff $N$ let $I$ be any finite ordered list of the polynomial
fields of Null, including their prescribed profile derivatives and
independent composite columns. Take any set $L$ of its positions.
Use independent square-zero sources of the parities of the positions.
Write $\eta$ for the sources outside $L$, $\zeta$ for those in $L$,
and $T(\eta)$ here for the actual cutoff insertion
$T_N(e^{O(\eta)})=e^{\mathsf d+S}$. The scalar correction $\mathsf d$
is included. First work with product tests. For a joint smooth compactly supported
test $h$, extend each coefficient in the original positions as in
Incidence.

Let $R$ be either primary row specified in §3 below. Its variation
$\delta_R$ is FE (16) on the original centered coordinates, including
the link coefficient, both spin charges, each left deletion, the
one-slot correction and the second derivative. Put
$U=T(\eta)^{-1}T(\eta+\zeta)$. This is a polynomial, since the
constant term of $T$ is one. The inverse concerns only the sources.
For the action meeting $L$ use the coefficient on $I$ of
$$
 \begin{aligned}
 \delta_R[T(\eta)U]-(\delta_R T(\eta))U
   &=\big((\delta_R T(\eta+\zeta))T(\eta+\zeta)^{-1}
        -(\delta_R T(\eta))T(\eta)^{-1}\big)T(\eta+\zeta).
 \end{aligned}                                                     \tag{1}
$$
All derivatives are taken before the common integral. With one marked
position the term in $U$ on this source alone is the actual singleton.
The terms involving further sources in $U$ differentiate the incident
subtractions too. On disjoint singleton factors the first derivatives
in (1) act on the marked factors alone.

For example, for the skew kernel $B=\dot D C^{-1}$ of Incidence (2),
the change of the second derivative in (1), inside the overall gauge
factor of FE (16), is exactly
$$
      B^{lm}(\partial_l T(\eta))(\partial_m U)
        +\tfrac12 B^{lm}T(\eta)\partial_l\partial_m U .            \tag{2}
$$
Here $l,m$ pair the two slots of $B$ with left exterior derivatives.
The two cross terms before contraction are
$-(\partial_m T)(\partial_l U)+(\partial_l T)(\partial_m U)$.
In the raw description use Finite (1)–(3) and Coefficients (1)–(2).
Here $\xi$ is the commuting spin profile, $f=\xi^TC$ with charge
matrix $C$, and $g_0^2=4/(\beta_N-2\kappa)$ at top inverse coupling
$\beta_N$ and collar slope $\kappa$. The shift of the gluino by
the Clifford contraction of the clover has coefficient $2/g_0$ in
$Q_\xi$. In the row with $\xi^TC$ on the left, transposition gives
$-2$ in $g_0Q_\xi$, with sign $(-1)^{j-1}$ at the $j$th odd factor.
Both transported endpoint derivatives have coefficient $g_0^2/2$,
with their odd velocity on the left. There is no slot sign after
moving it there. In the units of Breaking (2) the common factor
is $1/(h_Nt_N)$ with slot and connection weights $h_N,t_N$.
The second row in that difference already includes the overall
gauge minus of FE (16). For the primary current in §3 multiply
the transposed spin coefficient by $-Z_N$ and the endpoint
coefficient by $-Z_Nq_N$, keeping the common factor in each. Differentiate every inverse link by
$X(U_e^{-1})=-U_e^{-1}(XU_e)U_e^{-1}$ for link $U_e$ and tangent $X$.
In field
order convert the entire coefficient once. In particular (2) is
not a second independent variation to add to the raw formula.

Use a mark on the incident terms of the primary equation as well.
For a nonempty incident set $A\subseteq I$ put $\theta(A)=1$ if
$A\cap L\ne\varnothing$ and $0$ otherwise. With the sign of
Null (5), the start of the marked recursion is
$\theta(A)K^0(A)$, where $K^0$ is the actual sum in Null (20)
or Current §3. Indeed the right side of (1) selects precisely the
terms of the factored variation whose support meets $L$. The
same difference of source restrictions applies to the primary
incident terms. A term differentiated on a shared counterterm
belongs to that entire block. It is counted once when both
positions are marked.

## 2. The necessary terms from earlier collisions

Write $(K(B)^\beta)_{A\setminus B}$ for the further insertion of
Null (18)–(20), with its test and source sign. Here $\beta$ is
the relative derivative index at the positions of $B$.
All occurrences of $K$ without a mark are computed by that fixed
recursion. Keep its projection, sign, scalar, and sufficient Taylor
order $p$. For the marked start **add** on $A$
$$
 \sum_{\substack{\varnothing\ne B\subsetneq A\\
                         \mathrm{earlier\ incident\ sets}}}
 \ \sum_{\substack{|\beta|\le p\\\mathrm{relative\ derivatives}}}
   \pm(\theta(A)-\theta(B))(K(B)^\beta)_{A\setminus B}.             \tag{3}
$$
For the mark in (1), exactly the earlier sets missing $L$ and now
meeting it contribute. This operation depends only on previously
computed, strictly smaller sets. In particular no contact on $A$
is chosen by a condition on its eventual value.

To derive (3), insert Null (15) for the earlier block. Completing
its field beside the remaining labels subtracts the incidents of
FE (18a). Its equation row acts on the remaining exponent by
FE (16), with (2) for a split between its two factors. Its small
array has the subtractions of Null, Lemma 3. These three contributions
are precisely $(K(B)^\beta)_{A\setminus B}$. A mark already met at $B$
propagates through all three. If it is first met here, the new term
is missing from this propagation. In source variables, first taking
the difference on $A$ and then subtracting the propagated difference
on $B$ gives (3).

More explicitly, write $K_L$ for the result of the recursion with
(1) and (3). Induction gives the insertion identity
$$
 \begin{aligned}
 K_L(A)
 &=\theta(A)K^0(A)
   +\sum_{\substack{\varnothing\ne B\subsetneq A\\
                             \mathrm{earlier\ incident\ sets}}}
     \ \sum_{\substack{|\beta|\le p\\\mathrm{relative\ derivatives}}}
       \pm\big(\theta(A)-\theta(B)+\theta(B)\big)
                  (K(B)^\beta)_{A\setminus B}\\
 &=\theta(A)K(A).                                                 \tag{4}
 \end{aligned}
$$
For a singleton there is no sum. For the induction the term with
the last $\theta(B)$ is the reduction of $K_L(B)$ itself. Use
identical decompositions for a retained block and zero for an absent
one. All changes of cuts, single-field references and scalar
functionals are made before extracting the coefficient on $I$.
With two positions, the contact first on the unmarked one, then on
the marked one, has coefficient $1-0=1$ in (3). Omitting it does
not compute the variation of the completed product.

When the final observation $Y$ is present and is itself unmarked,
subtract from the marked expression the secondary output terms
$$
 \sum_{\substack{\varnothing\ne A\subseteq I\\
                         \mathrm{incident\ sets}}}
 \ \sum_{\substack{|\beta|\le p\\\mathrm{relative\ derivatives}}}
   \pm\theta(A)\,\mathcal I_N(R_N(A,\beta),T_N(O_{I\setminus A});Y)
                                      (h_{A,\beta}).               \tag{5}
$$
Indeed the row in (4) multiplied by a complementary product and
the observation equals the variation on that product **plus**
Incidence (1). The first is propagated in (4). The second is
(5) and belongs to the unmarked observation. Include no primary
derivative of $Y$ in (1). For the action on $Y$ itself use Incidence
(3), which includes its primary term. This separates the two
operations even on overlapping supports.

## 3. Two independent primary calculations

Use each of the following calculations **separately**, in the same
field complements.

* Use the current $J$ on the positive derivative of $f$, a test of
  the indicated chirality. Use the physical current before the
  final common factor in Line (5). The microscopic row is
  $R_N=q_N Z_N\mathcal E_2-Z_N\mathcal E_1$ of Current (1), with
  current scale $Z_N$ and relative link coefficient $q_N$. Here
  $\mathcal E_1$ is the curvature times gluino equation and
  $\mathcal E_2$ the gluino times gauge equation. Start with
  **both** incident terms of Current (5).
* Use the physical null field $U_*$ of Rank (5) at its one fixed
  interior level. Project it at finite $d,N$ as in Projection.
  Use the two coefficients $\alpha_1,\alpha_2$ of Projection (2)
  and reference spacing $a_r$. The primary is
  $a_r^4(\alpha_1(U_*)\mathcal E_1+\alpha_2(U_*)\mathcal E_2)$.
  Start with the product incidents of this projection and those
  for the difference in Projection (3). The two summations by
  parts have zero variation. Keep their rooted terms in proving
  that estimate.

For either calculation write $V$ for the corresponding null field,
$V_J$ or $U_*$. Denote by $\mathcal A_N(V;L)$ the integral of the
coefficient (1) plus its marked primary incidents and (3), each
multiplied by the **actual** complementary product and output, less
(5). Use the same fixed exterior word, positions and tests in every
term. At each sufficiently large selected $d$, on a fixed stabilized
graph and at fixed observation level $s$, it differs in total
variation by at most $C_{s,d,I}a_N^{1/20}$ on the prescribed smooth
test balls from
$$
 \begin{aligned}
 \sum_{\substack{\varnothing\ne A\subseteq I,\ A\cap L\ne\varnothing\\
                                  \mathrm{incident\ sets}}}
 \ \sum_{\substack{|\beta|\le p\\\mathrm{relative\ derivatives}}}
 \!\!\pm\Big[&
 \omega_{d,N}\big(T_N(O(c_N(A,\beta))O_{I\setminus A})
                                      (h_{A,\beta})u_Y\big)\\
 &+\omega_{d,N}\big(T_N(O_{I\setminus A})
                 (\sigma_N(A,\beta)(h_{A,\beta}))u_Y\big)\Big].
                                                                    \tag{6}
 \end{aligned}
$$
Here $a_N$ is the fine spacing, $u_Y$ is the conditional pullback
and $\omega_{d,N}$ the full normalized functional. The field and
number are the ones in Incidence (5) for that calculation. Use
$h_{A,\beta}=\partial_\xi^\beta h|_{\xi=0}$ with the relative
coordinates $\xi_i=x_i-x_0$ for $i\in A$ (distinct from the spin
profile in §1), holding the common root $x_0$ and
the other positions fixed. The signs are those of the shuffle
taking $A$ to the front in its original order, in the convention
of Null (5).

**Proof.** The dimension available at $A$ for the $\beta$ term is
$$
 u=\tfrac92+
   \sum_{\substack{i\in A\\\mathrm{incident\ fields}}}(\Delta_i-4)
     -|\beta|
$$
for fields of tops $\Delta_i$. The primary bound for the first
calculation is Current (4)–(5). The second uses Projection (2)–(3)
with the estimate for each opposite charge there. Both start the
induction on separated detectors. For each calculation and each
set $A$ alone, the ordinary completed insertion on the left of
Null (21) converges. At a detector the differentiated exterior
terms cost $C a_N^{-C'}e^{-c/a_N}$ for fixed positive separation,
also for the second calculation by the polynomial bound in
Projection §2. Lower sets in (21) have already converged.
Test the remaining expression by
$g(x_0)\xi^\beta\chi(\xi)/\beta!$ with $\chi=1$ near zero.
Subtracting the empty reading times the detector mean removes
the number. Contacts (3) or Null (17) bounds the complement
coordinate by a fixed multiple of the connected readings plus
$C(1+|c_N|)a_N^{1/20}$. Absorb its last linear term at large $N$.
Inverting the same detector matrix then gives convergence. The
empty reading gives the scalar functional. Thus the estimate does
not rely on convergence of the marked operation it is proving.

Now apply (4) at the cutoff. The block used at each step is
either absent or the **entire** block with the just established
coordinate bound. Apply Incidence (5) on this block with the
complement still present. The field and scalar contribute (6).
The further contacts propagate as in (3)–(4), and the residual
row on the output cancels (5). For the remaining array at level
$l$ Null (16) gives, with $M_{l,N}=a_l/a_N$,
$$
 C_\epsilon M_{0,l}^{u-4+\epsilon} M_{l,N}^{-1/20}.
$$
Adding fields in its block adds their $\Delta_i-4$ to $u$.
The next unsubtracted weight of that parity is at least one
higher. The same geometric sum of Output (3)–(4) used in
Incidence §2 therefore gives $C_{s,d,I}a_N^{1/20}$ in the
exterior norm. The number of retained sets is at most
$2^{|I|}-1$. The Taylor remainder of Null (19) costs $O(a_N)$
after increasing $p$ once for the finite list, detectors and
output. No estimate for the difference of two large uncompleted
subtractions has been used.

For the graph use Weak graph (1)–(2) as in Incidence §3 on the
whole conditional law. At fixed degree the added earlier terms
use the same stencils with polynomial coefficient bounds. For
each prescribed power the replacement error is bounded by that
power of $a_N$ times a constant. A joint Borel array is tested
only after this estimate. The scalar functionals have uniformly
bounded finite order on fixed supports, first in $N$ and then
for their limits in $d$, by Null (21). This proves (6), including
the extension to joint tests by the smooth Fourier expansion.
It proves convergence first at fixed period and then on the
local period tests of Incidence (6).

Write $\mathcal A(V;L)$ for (6) in these limits. In each term
replace $c_N(A,\beta)$ by $C_{A,\beta}$, the limiting field
coordinate, and $\sigma_N(A,\beta)$ by
$s_{A,\beta}\int d^4x_0$, the limiting scalar functional in
Null (5). Only $u\ge3$ for even or $u\ge7/2$ for odd fields
can contribute a field. A number requires even parity and
$u\ge0$. All tests and all marks use the same coefficients.

For a single specified position $i$ take $L=\{i\}$. For the
contact meeting **every** position of a nonempty set $B$ use
$$
 \sum_{\substack{\varnothing\ne L\subseteq B\\
                        \mathrm{marked\ subsets}}}
 (-1)^{|L|+1}\mathcal A(V;L).
                                                                    \tag{7}
$$
Indeed the coefficient at $A$ is one minus the analogous sum
over nonempty subsets of $B\setminus A$, hence $\mathbf1_{B\subseteq A}$.
For exact incidence $A=B$ subtract supersets by the alternating
subset sum. This retains the simultaneous hits without counting
them twice. In particular (7) holds on diagonals of identical
fields before identifying their sources. On separated supports
only the singleton at the chosen position survives.

## 4. Recovering the two inputs of the variation

Use exactly Calibration (1)–(2). Put
$$
 \lambda_N(U_*)=\frac{a_r^4\alpha_2(U_*)}{Z_Nq_N},\qquad
 \beta_N(U_*)=a_r^4(\alpha_1(U_*)+\alpha_2(U_*)/q_N).
$$
The first has an inner limit and outer limit zero. The second
is nonzero beyond the successive thresholds. On each mark take
the following **completed** operations in the order shown.
The middle column is the primary of (1), before the addition
of any incidents.
$$
\begin{array}{c|c|c}
 \mathrm{operation} & \mathrm{primary} & \mathrm{successive\ limit}\\ \hline
 \mathcal A_N(U_*;L)-\lambda_N(U_*)\mathcal A_N(V_J;L)
   &\beta_N(U_*)\mathcal E_1&\mathcal A(U_*;L)\\[2pt]
 \dfrac{Z_N}{\beta_N(U_*)}
   \big(\mathcal A_N(U_*;L)-\lambda_N(U_*)\mathcal A_N(V_J;L)\big)
   &Z_N\mathcal E_1&0\\[2pt]
 \dfrac{1}{q_N}\left(\mathcal A_N(V_J;L)
  +\dfrac{Z_N}{\beta_N(U_*)}
   \big(\mathcal A_N(U_*;L)-\lambda_N(U_*)\mathcal A_N(V_J;L)\big)\right)
   &Z_N\mathcal E_2&\mathcal A(V_J;L)
\end{array}                                                        \tag{8}
$$
For the first line the gauge coefficient is identically
$a_r^4\alpha_2(U_*)-\lambda_N(U_*)Z_Nq_N=0$. The other one is
$a_r^4\alpha_1(U_*)+\lambda_N(U_*)Z_N=\beta_N(U_*)$.
For the second line the variation norm at each sufficiently
large fixed period is bounded by
$C_{\epsilon,s,d,I}y^{-1/6+\epsilon}$, where
$y=x+(11/(3\pi^2))\log M_{0,N}$ and $0<\epsilon<1/6$.
This uses (6) and the bound on the **inverse** ratio.
For the third line use $q_N\to1$, hence $|q_N|^{-1}\le2$
eventually. The two input calculations in §3 have independent
normalizations. For the two measurements of Rank, the
matrix on $V_J,U_*$ in row order $B,A$ has determinant
$m_B(V_J)m_A(U_*)\ne0$. This independence is on the stated
measured tests. A nonzero response of each polynomial
contact separately is not asserted.

With the sign of Breaking (2), the variation with original
relative coefficient is the second line **minus** the third.
Its limit on the marked arguments is
$-\mathcal A(V_J;L)$. On a plateau in the positive profile
derivative convention the current gives $+\mathcal A(V_J;L)$.
For the opposite chirality repeat the reflection of Current
§1, including the phase. Apply Line (5) to the two currents and
to the corresponding operations, with the same positive
$a^{-1/2}$ fixed by the two separated scalar fluxes in Line (4).
Here $a$ is their translation coefficient, distinct from the
spacing $a_N$. The two fluxes now have translation coefficient
one. No factor is chosen on a marked test.

The zero in (8) concerns the renormalized **polynomial**
operation with the indicated incident prescription. It cannot
be applied before the incident terms, to an individual bare
slot, or to the original curvature shift without those terms.
In particular it does not set the elementary bilinear contact
of E12.1 to zero. The first line exhibits the independent
gluino direction without a vanishing multiplier. If the fixed
detector in Rank is changed, apply Rank (6) to the new choice
before the limits. Its $\mu$ is nonzero when the new test has
the stipulated second, independent response. The old and new
$\beta_N$ then have nonzero finite limiting ratio, and the
second and third limits in (8) are unchanged.

## 5. Scheme and scope

For the allowed physical change of sources $\Phi[\eta]=\eta+Y[\eta]$
and scalar $r[\eta]$ of Null (12), here $Y$ is the field change
of degree at least two. Use the conjugated identity there.
In the new variables take the difference of the factored
operations at $\eta+\zeta$ and $\eta$ as in (1). One must
differentiate the change of variables as well. In particular
terms of $\Phi[\eta+\zeta]-\Phi[\eta]$ with both sorts of
sources carry a mark. Removing them would not give (1) in
the new scheme. On coefficients this follows by expanding
every local substitution into its disjoint input sets.
The resulting block carries the union of their marks.
A term independent of the marked sources cancels in the
difference. All unions continue to satisfy (3)–(4).
The scalar is treated by the same rule, including the term
from differentiating $e^{-r}$. Thus the rule is linear in
the null identity and commutes with the linear combinations
of (8) when applied to their full source identities.

On a separated singleton plateau for the current, the
derivative of $\Phi$ at zero is the identity. Its second
derivative with one input the current on $\partial f$
has zero pairing near the active field because $f$ is
constant there. The corresponding current contact of $r$
vanishes for the same reason. Single-field numbers are
transported by the change of representatives. Equivalently
use Null (12) with its full number term and the plateau action of
Ward §1. Thus the action on
the physical class and the two-flux normalization do not
change. For a curl improvement the two commuting derivatives
of $f$ pair to zero with the antisymmetric tensor, before
any source restriction. Line fixes the remaining current
freedom with its phase convention. The argument applies
degree by degree to the changes of Products in the physical
test class.

These calculations distinguish all **polynomial** arguments
in the original completed hierarchy, including fields of
arbitrarily high fixed weight, on the output class of
Incidence. They do not mark an individual internal leg
of a shared subtraction as a new physical argument.
They do not give a separate limit for the derivative of
one of two coincident measured transport paths with the
other held fixed. A joint Borel observation in (5) has
only the joint weak derivative, including the conditional
draw law. The original pure-equation products of Calibration
and Curvature keep that law and have the two contact
prescriptions described there. The common variation does
not make either pure decomposition scheme independent.
No grade is assigned.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
