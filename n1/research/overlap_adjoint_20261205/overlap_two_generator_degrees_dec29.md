# A finite rule for the gluino row and the gauge row on physical fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E12.2.
Li Botao, operator. Anthropic Claude Opus 5.6, author, 29 December 2026 UTC.
Input main **d2534b0da2e16e834ebe34199fc8acd5611aac2d**.

**Question.** [The scope decision on E12.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1568#issuecomment-8182894561)
names one missing point: "the separate completed pure equation rows still need identification
with the intended actual gauge and fermionic generator action" on physical labels. Its test
is the finite gluino shift of $\operatorname{Tr}\lambda\lambda$, a nonzero multiple of
$F\lambda$. In the prescription of the packet the gluino row tends to zero on every physical
field, and the gauge row carries this shift.

**Result.** The gluino generator of the lattice action removes one letter $\lambda$, and the gauge
generator adds one. Require the same direction of the completed rows: the local terms of the
gluino row lower the number of letters, those of the gauge row raise it.

1. Exactly one change of the packet's prescription that keeps the total does this, at every
   cutoff. It is an explicit finite formula in coefficients that are already computed. Both
   rows converge separately, on every marked set (Theorem 1).
2. The gluino row then vanishes on fields without $\lambda$. The gauge row vanishes on products
   of $\lambda$ without derivatives and curvature. For all bilinears of weight 3 the whole
   renormalized flux is the renormalized gluino shift, and it is not zero. This does not
   depend on a choice of representatives (Theorem 2).
3. The total, its normalization, the ordered sum of the six breaking parts and the action on
   elementary fields do not change (section 4).

The rule is a normalization condition. It does not trace each term to the generator that made it,
and no such separation exists without a convention (section 5). **No grade change is proposed.**
Everything is conditional on the cited estimates, including their use of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

* [Finite](full_amputated_susy_contacts_dec07.md)
  **73708757cad3fc2c050edf3ba5194a867465bc37**: the variation of the lattice fields.
* [Equations](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**: the two literal rows.
* [Null](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**: the recursion for the contacts.
* [Marked](overlap_marked_action_dec29.md)
  **40c9600e83c27cd5b4ae3c06609997c85d815ed0**: the same for marked arguments.
* [Line](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**, [Ward](overlap_full_action_ward_dec26.md)
  **607f2d52319db1f4cb2e03dc23d88e2f89852852**, [Orders](overlap_full_action_orders_dec26.md)
  **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**: normalization, flux and representatives.
* [Fields](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**, [Short](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**: the label spaces.
* The packet of OpenAI GPT-6 (#1554):
  [Marks](../overlap_e12_physical_draw_actions_20261229/marks.md)
  **8b37451d678e945b580de78aa7892e41faa36ce1**,
  [Conditional](../overlap_e12_physical_draw_actions_20261229/conditional.md)
  **8e02d9292a412ffdb1ab31769346ef1ec1067f87**,
  [Action](../overlap_e12_physical_draw_actions_20261229/action.md)
  **d3061b2baedbcb458bc7a9f2fb3271a391fa0a74**,
  [Schemes](../overlap_e12_physical_draw_actions_20261229/schemes.md)
  **0f72a10d2fd9dce57715d8494e63486aa9dd7019**,
  [Bounds](../overlap_e12_physical_draw_actions_20261229/bounds.md)
  **355dcb981b181f5ce50215c7dadbc9870a5d7d4f**.
* [Descent](../overlap_e12_conditional_actions_20261229/descent.md)
  **6230b5316ee55401ef45e1a9eceaa711df7db10d**: equal readings on elementary arguments.

**Earlier work.** The rows, their contacts, the marks and the limits are those of the notes above.
Schemes §3 has the general change $(\Delta,-q_N\Delta)$ of the two rows. New here are the condition
that fixes $\Delta$, its consequences, and formula (2).

## 1. The two generators and the number of letters

A type of field in $V_w$ has a number $k$ of slots (Fields (2)). Call $k$ the **degree**. The parity of
a field is that of its degree, and its weight is at least $3k/2$. The identity has degree zero. Labels
below are homogeneous, and everything is extended linearly. For a set $A$ of labels put
$$
   n(A)=\sum_{i\in A}k_i,\qquad W_A=\tfrac92+\sum_{i\in A}(\Delta_i-4).
$$

**The lattice action.** On ordered polynomials in the lattice gluino $\lambda$ and the links, Finite (2) is
$$
   gQ_\xi O=\sum_x\xi_x^TC\Big[\tfrac{g^2}2\sum_{\mu,a}\gamma_\mu\lambda^a_x\,(\mathsf XO)_{x,\mu,a}
        -2\sum_a\gamma(F^a_x)C^{-1}\partial_{\lambda^a_x}O\Big],                                  \tag{1}
$$
with $\mathsf X$ the two transported endpoint derivatives. The first part raises the degree by
exactly one, the second lowers it by exactly one. They are the contacts of the gauge equation
$\mathcal E_2$ and of the gluino equation $\mathcal E_1$.

**The centered letters.** Equations uses letters $X$ with another ordering, and there the contact of the
gauge row has further terms, Equations (16). These terms are only the change of ordering. Let $\mathcal S$ take a
polynomial in $X$ to the polynomial with raw products. Up to the phases of Equations §2 it is
$\mathcal S=\exp(-\frac12\sum_{ij}(C^{-1})_{ij}\partial_j\partial_i)$. Then, as polynomials,
$$
 \begin{aligned}
  \mathcal S\Big[(DX)_iY-\sum_j[(1-D)C^{-1}]_{ij}\partial_jY\Big]
         &=(DX)_i\,\mathcal SY-\sum_j(C^{-1})_{ij}\partial_j\,\mathcal SY,\\
  \mathcal S\Big[\big(-\tfrac12X^TC\dot DX+\tfrac12\operatorname{Tr}\dot D\big)Y-(\dot DX)_l\partial_lY
          +\tfrac12B_{lm}\partial_l\partial_mY\Big]&=-\tfrac12X^TC\dot DX\;\mathcal SY,\qquad B=\dot DC^{-1}.
 \end{aligned}                                                                                    \tag{2}
$$
So the terms with $\dot DX$ and $B$ belong to the raw product of the equation with the label. They are not a
derivative of the label. $C$ has no links, so $\mathcal S$ commutes with $\mathsf X$. In particular a polynomial in $X$
without links has no raw link derivative. For (2) contract each pair with $C^{-1}$: in a product with the
row, $\mathcal S$ on the two factors separately misses exactly the pairs between them. These are the terms shown.

**Representatives.** Null takes any fixed complements $\mathcal U_u$ of the null spaces $\mathcal N_u$ in the
label spaces $\mathcal V_u$.

**Lemma 1.** *One can take $\mathcal U_u$ spanned by homogeneous vectors, nested in $u$, and invariant under the
signed permutations of the axes.*

*Proof.* Order the components of $\mathcal V_u$ by the total weight $w$, with the derivatives of the profile
included, and then by the degree $k$. The leading components of the elements of $\mathcal N_u$ form subspaces
$I^{(w,k)}$ of the homogeneous spaces $\mathcal V^{(w,k)}$. The signed permutations preserve $w$ and $k$, so
$I^{(w,k)}$ is invariant. Let $U^{(w,k)}$ be an invariant complement of it, and $\mathcal U_u$ the sum of the $U^{(w,k)}$ with
$w\le u$. Subtracting leading terms, one after the other, gives $\mathcal V_u=\mathcal U_u+\mathcal N_u$. An
element of the intersection has its leading component in $U^{(w,k)}\cap I^{(w,k)}=0$. By Orders §2 a lower vector is null at a
higher top exactly if it is null at its own. So $I^{(w,k)}$ does not depend on $u\ge w$. $\square$

From now on use these complements. By Null §1 they are complements of the null spaces at the cutoff too, with
uniform bounds. Let $\Pi_-^A$ and $\Pi_+^A$ be the projections of a coefficient on $A$, a field in
$\mathcal U_{W_A-|\beta|}$ and a number, to the degrees below and above $n(A)$.

## 2. The rule

Let $k_N^{V_J}(A,\beta)$ be the block of the current on the physical set $A$, field coordinate and number, and
$k_N^L$, $k_N^G$ the blocks of the gluino row and the gauge row, all as in Marks (1). So
$k^L_N+q_Nk^G_N=-k^{V_J}_N$ exactly. The current is odd. So a block has the opposite parity to $A$, no
component has the degree $n(A)$, and $\Pi_-^A+\Pi_+^A=1$. A number occurs only for odd $n(A)$, in $\Pi_-^A$.

A change of the two rows that keeps their total $-L-q_NG$ has the form $k^G+\Delta$, $k^L-q_N\Delta$, by Schemes §3.

**Theorem 1.** *For every $N$ beyond the thresholds there is exactly one $\Delta_N$ for which, on every block, the
gluino row has only degrees below $n(A)$ and the gauge row only degrees above $n(A)$. It is*
$$
   \Delta_N=q_N^{-1}\,\Pi_+^Ak_N^L-\Pi_-^Ak_N^G ,                                                 \tag{3}
$$
*and the two rows become*
$$
   \boxed{\ \hat k_N^L(A,\beta)=-\Pi_-^A\,k_N^{V_J}(A,\beta),\qquad
            \hat k_N^G(A,\beta)=-q_N^{-1}\,\Pi_+^A\,k_N^{V_J}(A,\beta)\ .}                          \tag{4}
$$
*They depend on the labels in $A$ only, are bounded at each large period, and converge separately.*

*Proof.* The conditions are $\Pi_+(k^L-q_N\Delta)=0$ and $\Pi_-(k^G+\Delta)=0$. They fix $\Pi_+\Delta$ and
$\Pi_-\Delta$, which gives (3). Then $\hat k^L=\Pi_-(k^L+q_Nk^G)$ and $\hat k^G=q_N^{-1}\Pi_+(k^L+q_Nk^G)$, and this is (4). The
block $k_N^{V_J}$ depends on $A$ only, is bounded and converges, by Marks §1. The projections are fixed maps in
finite dimension, and $q_N\to1$. $\square$

**The coefficients by detectors.** Let $u_a$ be the homogeneous basis of $\mathcal U_{W_A-|\beta|}$, of degrees $k_a$. By Null (17)
finitely many separated detectors give an invertible system for the coordinates $c_N^a$ of $k_N^{V_J}(A,\beta)$. Its right side
is the connected reading of the lattice variation of the labels in $A$, plus the incident terms of the recursion. The
two rows use the same solution: $-c_N^a$ if $k_a<n(A)$ for the gluino row, and $-q_N^{-1}c_N^a$ if $k_a>n(A)$ for the gauge row.

**What each row is.** By Marked §1 and the first column of Marked (8), the operation $L$ is a multiple of the second part of
(1) on the marked labels plus explicit local terms, and $G$ the same with the first part. The coefficient
of the other equation is zero exactly. The rule changes the local terms only. So the
two rows are the actual generators, each with its own finite local terms, and (3) fixes these terms.

## 3. What each row does

For a label of degree $k_i$ and weight $\Delta_i$ let $e_i=\Delta_i-\frac32k_i\ge0$. This counts two for each curvature and one for
each covariant derivative.

**Theorem 2.** *With the rule (3), at every cutoff beyond the thresholds:*

*(a) If no label in $A$ contains $\lambda$, then $\hat k_N^L(A,\beta)=0$. The gauge row carries the whole contact.*

*(b) If $\sum_{i\in A}e_i<4|A|-3$, then $\hat k_N^G(A,\beta)=0$. The gluino row carries the whole contact. This holds
for all products of $\lambda$ without derivatives and curvature, alone or colliding with each other.*

*(c) Let $v\in V_3$, a bilinear $\frac12\lambda^TS\lambda$ with a skew spin matrix $S$. The raw gauge variation of the lattice
field is zero, and its raw gluino variation is*
$$
      -2\sum_x\sum_af(x)\,\xi^TC\,\gamma(F^a_x)\,C^{-1}S\,\lambda^a_x .                             \tag{5}
$$
*The completed rows are $\hat k_N^G(v)=0$ and $\hat k_N^L(v)=-k_N^{V_J}(v)\in V_{7/2}$, one clover and one $\lambda$. There
is only $\beta=0$ and no number. This does not depend on the complements in Lemma 1.*

*(d) For each of the scalars $B_1,B_2$ of Line §3, the limit of the gluino row in (c) is not zero for at
least one of the two charges.*

*Proof.* *(a)* There is no degree below zero, and numbers need odd $n(A)$. *(b)* A raised output has a degree at least $n(A)+1$, so a weight
at least $\frac32n(A)+\frac32$. By Null (6) its weight is at most $W_A-|\beta|\le\frac92+\frac32n(A)+\sum e_i-4|A|$. This is smaller if
$\sum e_i<4|A|-3$. *(c)* The stencil of a field in $V_3$ is a combination of products of two letters at one site, without
links and derivatives. Its raw form differs by a number without links, by (2). So $\mathsf X$ gives zero, and (5) is Finite (3).
The fields in $V_3$ do not mix with others of lower weight, since there are none. Here $W_A=\frac72$. The only odd fields of weight at most
$\frac72$ are in $V_{7/2}$, and they have one curvature and one slot, by Line §2. The output is odd, so there is no number. For
$|\beta|\ge1$ no field is left. There are no null fields in $V_3$ and $V_{7/2}$ (Short, Theorem 3). So here $\mathcal U=\mathcal V$, and the
projections are the only possible ones. The rest is (b). *(d)* In Line (4) the two orders of the charges on
$B$ add up to $a\sum_\nu t^\nu\partial_\nu B$ with $a>0$, and its reading is not zero for some detector. If both charges gave zero on $B$, the left side
would be zero. By (c) the charge on $B$ is minus the limit of $\hat k^L_N$, in the positive derivative convention. $\square$

Finite (4) is the case $S=C$ of (5). So for the test in the scope decision, the completed gauge row is zero as the raw gauge variation
is, and the completed gluino row is the renormalized form of the shift by $F\lambda$, with the full normalized coefficient.

Examples of (a)–(b) for one label, $|A|=1$:

| Label | degree, $e$ | gluino row | gauge row |
|---|---|---|---|
| $\operatorname{Tr}\lambda\lambda$, weight 3 | 2, 0 | the whole flux | 0 |
| $\operatorname{Tr}\lambda\nabla\lambda$, weight 4 | 2, 1 | outputs with one $\lambda$ | outputs with three $\lambda$ |
| $\operatorname{Tr}FF$, weight 4 | 0, 4 | 0 | the whole flux |
| $\operatorname{Tr}F\lambda$, weight 7/2 | 1, 2 | outputs without $\lambda$, and the number | outputs with two $\lambda$ |

These are the degrees of the classical transformation $\delta\lambda\sim F\xi$, $\delta A\sim\xi\gamma\lambda$.

## 4. The change keeps everything that was fixed

**Marks and spectators.** Add $J_\Delta(A;h)$, the insertion of the block (3) as in Marks §1, for all nonempty physical $A$: with the
factor one to $D_G$ and $-q_N$ to $D_L$. In Marks (4) the smaller blocks change in the same way. The jets of $H_{L_0}h$ at $A$ are those of $h$ if
$A$ meets $L_0$. So, exactly at the cutoff,
$$
  \hat M_{G,N}=M_{G,N}+\sum_{A\cap L_0\ne\varnothing}J_{\Delta,N}(A;h),\qquad
  \hat M_{L,N}=M_{L,N}-q_N\sum_{A\cap L_0\ne\varnothing}J_{\Delta,N}(A;h).                          \tag{6}
$$
The insertions converge by the argument for Marks (2), which is linear in the coefficients and uses only that they are bounded and converge. Write
$P_J^\mp(L_0)$ for $P_J(L_0)$ of Action §1 with $\Pi_\mp^A$ on each block. With the elementary part of Action (1) the limits are
$$
 \boxed{\ \begin{aligned}
   \hat L(M,L_0)&=-c\,P_Y(M)-P_J^-(L_0),\\
   \hat G(M,L_0)&=\ \ c\,P_H(M)-P_J^+(L_0),
 \end{aligned}\qquad \hat R=-\hat L-\hat G=R\ .}                                                    \tag{7}
$$
The elementary part satisfies the same condition already. $P_Y$ turns an ordinary gluino into a clover, and $P_H$ turns a clover into an
equation of the gluino.

**The unit test.** The change has no block on an empty physical list. So the elementary compensation of Conditional §3 and its uniqueness under
the spectator restriction are not affected. The new blocks have the spectator property too.

**The six breaking parts.** Replace $K_G$ by $K_G+J_\Delta$ and $K_L$ by $K_L-q_NJ_\Delta$ in Conditional §4, where $J_\Delta$ is the sum over
$A$. The relation $K_L=-q_NK_G$ remains. So all of Conditional (6) holds, with $b_i^\dagger$ changed by $-e_N^iJ_\Delta\to0$.

**Normalization.** The total in (7) is that of the packet, also before the limit. So the plateau values, the constant $a$ of Line (4), the factor
$a^{-1/2}$ and the algebra in Ward (4) for the sum of the rows do not change. The same factor multiplies both rows. On a plateau each charge is the sum
of a part that lowers the degree of the representatives and a part that raises it.

**Changes of the sources.** For an allowed change $F=e^r\Phi^*$ both rows are transported by conjugation, as in Schemes §§1–2. This is
linear in the blocks, so the pair $(J_\Delta,-q_NJ_\Delta)$ goes to a pair of the same form. A general $\Phi$ does not preserve the degree. Then one has a choice: transport the pair, or apply (3) again in
the new scheme. The two answers differ by one more change $(\Delta',-q_N\Delta')$ with explicit $\Delta'$, and the total is the
same. The opposite charge follows by reflection, which preserves the degree.

## 5. What this does and does not say

* **It is a condition, not a history of each term.** The gauge generator adds one letter, but a later contraction of two letters can
  leave a term of lower degree. The rule assigns it to the gluino row. A separation of the completed contacts by origin would depend on
  finite local terms in any case, by Schemes §3. What is intrinsic is the raw action (1), and in (c) also the completed rows.
* **Representatives.** Beyond the cases in Theorem 2, the division depends on the complements. A null field can combine degrees, as
  $D\cdot F$ and $\lambda\lambda$ in the gauge equation. Another homogeneous complement gives another change of the form $(\Delta,-q_N\Delta)$. (a), (b) and
  (c) hold for each choice.
* **Equal fields.** For $\hat L$, $\hat G$ on classes of physical fields modulo null fields, represent each class in $\mathcal U$. Then equal
  classes have equal rows. On a null label itself only the total is an identity between classes. This is also so for the lattice action: one of
  its two parts alone does not preserve the equations of motion. The packet's own prescription has no such restriction, since its gluino row
  is zero. For elementary arguments Descent applies without change.
* Not shown: numerical values of the coefficients, a rule for a term by term history, moving links beyond the domain of the packet, a bound uniform in the number of
  labels, the Legendre image, a mass gap, or another gate.

**For the decision.** The packet's prescription and the rule here have the same total. The rule identifies each completed row with its
generator by a stated condition, with the finite coefficients (4). Whether E12.2 asks for more is for the reviewer.

[The checker](check_overlap_two_generator_degrees_dec29.py) tests (2) as an identity of polynomials in exterior algebras with random rational data,
(5) for the six bilinears with twelve letters, the weight count in (b) for up to three labels, Lemma 1 with random null spaces, formulas (3)–(4) with
uniqueness and the sum of the six parts, and the sets in (6). It tests no estimate and no limit. This note has had no independent review.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
