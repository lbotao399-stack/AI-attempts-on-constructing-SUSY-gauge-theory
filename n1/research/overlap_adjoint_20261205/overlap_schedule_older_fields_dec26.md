# The local fields of dimension at most 9/2 are the same in the two integrations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D06.2, D08, E11 and E12.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d** and
[PR 951](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/951). Use

* [Integration (3)–(4)](overlap_schedule_step_dec26.md), blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
* [Common §1](overlap_schedule_common_dec26.md), blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
* [Columns §§1–4](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
* [Products §§1–5](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
* [Reflection §§4–5](overlap_schedule_reflection_dec26.md), blob **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**,
* [Limits §§1–5](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Translations (1), §4](overlap_schedule_translations_dec26.md), blob **5f988c639db34254db83b538ce41e709b3d2a66e**,
* [Schedule breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**,
* [Schedule short distance](overlap_schedule_short_distance_dec26.md), blob **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**,
* [Schedule field equations](overlap_schedule_field_equations_dec26.md), blob **674823e519b703f01a1f50f78ac91f3258a65b38**,
* [Fixed marks §§1–4](overlap_order_marks_dec26.md), blob **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**,
* [Fixed integration §§2–5](overlap_order_integration_dec26.md), blob **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**,
* [Matching](overlap_current_comparison_matching_dec26.md), blob **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**,
* [Fields §1](overlap_fields_all_dimensions_dec25.md), blob **62a24320746e84e9a011578754baed6f9886bbbd**,
* [Short distance](overlap_short_distance_dec25.md), blob **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**,
* [Phase §§1–3](overlap_current_phase_dec25.md), blob **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**,
* [Odd step (1)–(2)](overlap_supercurrent_separated_dec25.md), blob **c7243f773b7215c5e43a3654569860108ad099b8**,
* [Jets (1)–(10)](overlap_composite_jets_dec25.md), blob **d95219f72baf171408e50853456ffde982106621**,
* [Cubic columns (1)](overlap_cubic_columns_dec26.md), blob **9bff64316881f4171cb42c547ecae0c6d7ffc640**,
* [Collisions §§1–6](overlap_composite_collisions_dec25.md), blob **6beabf2969ffbce3f02c11ff3830ccfe1aa00783**,
* [Both deletions (1)–(5)](overlap_composite_contacts_dec25.md), blob **02e29204efe6f5ff3735143eb36d3046fb870056**,
* [Open coefficients §§1–2](overlap_cubic_free_dec26.md), blob **cdc484029482ca828068618869083b2abf31f522**,
* [Cubic transfer §§2–3](overlap_cubic_transfer_dec26.md), blob **6f13d2be78c429b30bcdad94ad9b430f1252cc27**,
* [Cubic generation, Theorem 1](overlap_cubic_generation_dec26.md), blob **24f73b8d3d96abf7bcd961073323e04b9f25583e**,
* [Cubic rotations, Theorem 1](overlap_cubic_rotations_dec26.md), blob **761076e776bd379ccd248d98130a9c9072e2fe91**,
* [Higher action, Theorem 1](overlap_higher_action_dec26.md), blob **291da9587c301e16e86a6a5c23bbd411f8a86413**, and
* [Higher energy §1](overlap_higher_energy_dec26.md), blob **f8490c1abc22a1e9a8aaee643c0ce6dfb6d84128**.

Schedule breaking, Schedule short distance, Schedule field equations, Fields, Short distance and Odd step are by the
author of this note. The others are by OpenAI Codex.

There are two constructions of the four-space functional from the same microscopic integrals. The older one uses a
fixed block ratio, and it has the local fields of dimension at most five. Its notes prove much about these fields:
the $30$ fields of dimension $3$ and $\frac72$ generate all others, there is a stress tensor with its Ward identity,
and rotations and supercharges act if the vacuum energy is zero. The newer one uses the common schedule. It has the
fields of every dimension, and it is invariant under translations. The other properties are not shown there. Matching
identifies the $30$ lowest fields of the two constructions. Here this is extended to all fields of dimension at most
$\frac92$.

* There is a linear map $r$ from the older fields of dimension $3$, $\frac72$, $4$, $\frac92$ to the newer ones that
  keeps all products of separated centered fields. It is onto up to null fields (Theorem 2).
* So the known theorems about words of these fields hold in the newer functional too. In particular the $30$ lowest
  fields generate the newer fields of dimension at most $\frac92$, with the color-odd field $\epsilon XXX$ among them
  (Theorem 3). This field is not in the product of two lower fields at leading order. It is the seed that is needed
  for the generation of the fields of every dimension.

In the newer construction the number of independent fields is exactly that of the free theory, by Schedule field
equations. In the older one it is at least that number. This was known up to dimension four, and Theorem 1 gives it for
dimension $\frac92$. The two statements together make $r$ onto.

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes.
$m=0$. No grade is changed here.

## 1. Two integrations at one cutoff

**The common integral.** Superscripts $1,2$ denote the older integration with the fixed ratio
$L_1$ and the common schedule. By (1) of Common both start from the same lattice of spacing
$a=a_N$ with the same measure, at each retained depth and period. $\omega_{d,N}$ is this one
functional. $N$ also denotes the finest level in either integration. The levels zero have the
fixed spacings $a_0^1,a_0^2$. Put $M=a_0^2/a$, and $M_{i,s}=a_i/a_s$ in the common schedule. The
functionals $\omega_1$ and $\omega_2$ on $\mathbb R^4$ are the iterated limits, $N\to\infty$ and
then $d\to\infty$, on one subsequence. $\omega_1$ is that of Higher energy §1, and $\omega_2$ is
$\omega_\infty$ of Schedule short distance §1, with a separate field for each vector of $V_w$.
$C_\epsilon$ depends on the arbitrarily small number $\epsilon>0$, which can change finitely
often.

**Coordinates.** Let $\bar w=4$ or $\bar w=\frac92$, and $w_0=\bar w-1$ the lowest weight of the
same parity. As in Schedule short distance
$$
   \mathcal V=V_{w_0}\oplus\bigoplus_\mu V_{w_0}e_\mu\oplus V_{\bar w} ,\qquad
   \dim\mathcal V=6+24+85=115\ \ (\bar w=4),\qquad 24+96+196=316\ \ (\bar w=\tfrac92).                                   \tag{1}
$$
The component $v\,e_\mu$ is the field $v$ on the profile $\partial_\mu f$. $V_w$ is the space (2)
of Fields. The stencils of the older integration are (1) of the odd step for $w=\frac92$. In this
note both integrations measure the derivative of the profile of a single label at the level $s$ in
units of $a_s$, and all weights of one parity have one reference level in each integration. For
$V\in\mathcal V$ let $O_i(V;f)$ be the renormalized field of the integration $i$ and
$$
        \overline O_i(V;f)=O_i(V;f)-\text{(its mean value)}
$$
the centered field, with the mean value in the functional in question. For odd fields it is zero.

**Null fields.** Let $\Phi(V;f)$ be the Wick polynomials in the free fields and
$\mathcal N^0\subset\mathcal V$ their null space, as in Schedule field equations §1. Fix a
coordinate plane that is allowed in the theorem of Limits §1, for example $x_4=0$ after a shift.
It is allowed for $\omega_1$ too, by Higher energy, Lemma 1. $\|\cdot\|_i$ is the seminorm of the
reflection positive space of $\omega_i$ on words with support in $x_4>0$, and $\Theta$ is the
reflection. Let $\mathcal N_i$ be the space of all $V\in\mathcal V$ with
$\|\overline O_i(V;f)\|_i=0$ for all $f\in C_c^\infty(\{x_4>0\})$.

**Lemma 1.** *$\mathcal N_2$ is the space $\mathcal N$ of Theorem 1 of Schedule field equations,
and $\dim\mathcal N_2=\dim\mathcal N^0$, which is $40$ for $\bar w=4$ and $136$ for
$\bar w=\frac92$. Moreover $\mathcal N_2\cap V_{w_0}=0$. An element $V\in\mathcal V$ is in
$\mathcal N^0$ if $\Phi(V;f)$ creates the zero vector from the free vacuum for all $f$ with
support in one open half ball at the plane.*

*Proof.* For the last statement see the proof of Lemma 1 of Schedule field equations. The
component with $m$ particles is $\int f(x)\,(DV)(u_1,\dots,u_m)(x)\,\mathrm dx$ with plane waves
$u_i$, where $DV$ collects the profile derivatives. If it is zero for all $f$ in one open set, the
exponential times the polynomial in the momenta vanishes there, and so does the polynomial. The
rest of that proof applies to each part of $DV$ that is homogeneous in the momenta.

$\mathcal N\subset\mathcal N_2$, since the reflected field is one of the words $W$ in the
definition of $\mathcal N$. For the converse compare dimensions. The proof of Theorem 3 of
Schedule short distance applies to $\mathcal N_2$. It uses its Theorem 1 with the two labels
$\overline O_2(V;f)$ and its reflection, with $z_q$ on the plane and $f$ in the unit half ball. So
each limit point of the spaces $\mathcal N_{2,q}=E_q^{-1}\mathcal L_{q,r}\mathcal N_2$ consists of
$V$ with $\|\Phi(V;f)\|_0=0$ for all these $f$, that is, of elements of $\mathcal N^0$. Hence
$\dim\mathcal N_2\le\dim\mathcal N^0=\dim\mathcal N$. The numbers are those in Table 1 there: the
elements $(S)$ are $24$ and $96$, and the equations are $16$ and $40$.
$\mathcal N_2\cap V_{w_0}=0$ is the last statement of Theorem 3 of Schedule short distance.
$\square$

## 2. The older fields at short distance

For a level $q$ of the older integration let
$O_1^{[q]}(V;f)=(a_0^1)^{-4}O_1(\mathcal L_{q,0}^{-1}V;f)$ be the field normalized at $q$, as in
(2) of Short distance, with the lifts (9) of Jets and with the component $v\,e_\mu$ on
$a_q\partial_\mu f$. Let $\kappa_q$ be the multiplication by $\widehat S_q^{\,n}h^k$ on the types
with $n$ curvatures and $k$ gluinos, with (3) there, and $f^{(q)}(x)=f((x-z_q)/a_q)$.

**Theorem 1.** *For $V_1,V_2\in\mathcal V$ and $f_1,f_2\in C_c^\infty$ with disjoint supports in
the unit ball*
$$
 \lim_{q\to\infty}\omega_1\Big(\overline O_1^{[q]}(\kappa_qV_1;f_1^{(q)})\,\overline O_1^{[q]}(\kappa_qV_2;f_2^{(q)})\Big)
      =\big\langle\Phi(V_1;f_1)\,\Phi(V_2;f_2)\big\rangle_0 .                                                               \tag{2}
$$

*Proof.* For $\bar w=4$ this is Theorem 1 of Short distance with $k=1,2$: the mean values tend to
zero by (7) there. Let $\bar w=\frac92$. The proof there goes through with $k=2$. We list what
changes. $K$, $t=q+2K$ and $p_q$ are those of Short distance.

* **Arrays, §2 there.** The columns and lifts are those of Jets, Theorem 1. By (9) there with
  $w=\frac92$ the array of one label is at most $p_qL^{51(s-q)/100}$ for $s\ge q$, and its total
  norm at most $L^{4(s-q)}$ times this. The unit of the profiles is changed as in the proof of
  Lemma 1 (a) of Short distance. The proofs in Jets use the same properties of $\rho_s$. This
  bound is also used in the proof of Lemma 1 of Open coefficients. The recursion (6) for the pair
  is that of Collisions, Theorem 1. The covers of joint terms are at least $4E_s$, and $E_s$ grows
  faster than each multiple of $s-q$. So (b) holds with the same $K_0$. For (c) the lowest odd
  weight is $\frac72$, and one step costs at most $C_AL^{-7/2}\le\frac12L^{-29/10}$ in the total
  norm.
* **Another start.** By (10) of Jets the arrays of the two starts differ by
  $p_qL^{51(s-q)/100}\omega_s$. The proof of Lemma 2 of Short distance gives the same bound
  $p_qL^{-(t-q)/40}$ for the scalar of the pair. The columns at the start $t$ are the raw
  stencils, with regular letters as in Phase §1.
* **Partitions, §3 there.** In the weights (9) take $(rL^{-2(s-q)})^{|I|}$ for $s\ge q$. Then the
  second bound in (10) is $rp_qL^{-(s-q)}$, and the power of $L$ in (11) is $(\frac{14}5+2k)m$.
  Nothing else changes. The filled torus, the volume count and the chessboard estimate for fields
  of dimension $\frac92$ are in Collisions (13) and are used in this way in Cubic transfer §§2–3.
  An odd field has no mean value. So the left side of (2) is the total scalar $w_{12}$ of the pair
  up to $p_qa_q^{14/5}$.
* **One step, §4 there.** The stencils have two or three factors: $F\cdot\nabla X$,
  $\nabla F\cdot X$ and $\epsilon XXX$. Use the forms (16) of Schedule short distance with at most
  $m_0=4$ slots. This is enough: one label has at most three, and a connected contraction of two
  forms has at most $3+3-2$ open slots. The estimate (21) there needs $L_1\ge4(m_0+1)=20$, which
  is one more lower bound for the fixed ratio, and the rate (19). Lemma 2 there holds for the
  integration with a fixed ratio. Its proof is that of Lemma 3 of Short distance for polynomials.
  What it uses of the common schedule at an interior level is that the order, the ratio and $h$ do
  not change from step to step. The estimates that it takes from Fixed integration and Fixed marks
  are here those of the packets in Short distance §4. There are at most two curvatures, so at most
  two derivatives in the links are needed to read a form, and the packets have six. The stencils
  are the covariantization of their linear parts up to $p_qt_q$, also with one centered difference
  on a clover or a letter. The total error in the $3K$ steps is $p_q^{CK}t_q$.
* **Flat steps, §5 there.** (a) and (c) of Lemma 3 of Schedule short distance hold for all
  polynomials, with the projected contraction (2) of Phase. A contraction within one field gives
  zero: $F$ and $X$ do not contract, and $\epsilon_{abc}\delta_{ab}=0$. So the raw fields are Wick
  ordered. By Open coefficients §2 a flat step multiplies the reading of weight $w$ by
  $L^{-w}(t_s/t_{s+1})^n$, and it creates no reading of weight $\frac72$, on constant and linear
  profiles, from a stencil of weight $\frac92$. So (18) of Short distance holds for each
  component: at the level $t$ the component $(w,\gamma)$ of $V$ has the coefficient
  $L^{(w-4)(t-q)}(t_t/t_q)^n+O(p_q^{C(t-q)}t_q)$ on the profile
  $a_q^{|\gamma|}\partial^\gamma f^{(q)}$.
* **The limit, §6 there.** Each line joins two supports. A centered difference in a stencil gives
  one more power of $\varepsilon=a_t/a_q$ and the derivative of the kernel, up to a relative error
  $O(\varepsilon)$. So the sums converge to the integrals for $F\cdot\partial X$,
  $\partial F\cdot X$ and $\epsilon XXX$.

All errors tend to zero as in the last display of §6 there. $\square$

**Corollary 1.** *$\dim\mathcal N_1\le\dim\mathcal N^0$.*

*Proof.* $\mathcal N_{1,q}=\kappa_q^{-1}\mathcal L_{q,0}\mathcal N_1$ is the space of all $V$ for
which $\overline O_1^{[q]}(\kappa_qV;\cdot)$ creates zero, with $z_q$ on the plane. It has the
dimension of $\mathcal N_1$. Let $\mathcal N_*$ be a limit point for $q\to\infty$. By (2) for $f$
in the unit half ball and its reflection, and since (2) is uniform for $V_i$ in bounded sets,
$\|\Phi(V;f)\|_0=0$ for $V\in\mathcal N_*$. So $\mathcal N_*\subset\mathcal N^0$ by Lemma 1.
$\square$

For $\bar w=4$ the two dimensions are equal by Lemma 1 of [the algebra
note](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**.
The corollary is all that is used here.

## 3. An older field as a raw insertion of the common schedule

At the cutoff $O_1(V;f)$ is a number plus the raw insertion
$$
       A_N(V;f)=(a_0^1)^4\,\mathcal D^1_N\big[\mathcal L^1_{N,0}V\big](f) ,
$$
a finite combination of the stencils (4) of Fields at the sites $o$, on $f(a_No)$ and
$\partial_\mu f(a_No)$. The common schedule can integrate the same insertion.

**Lemma 2.** *There is a linear map $V\mapsto V_N\in\mathcal V$, for each $N$ and $d$, with*
$$
        A_N(V;f)=O_{2,N}(V_N;f)+G_V(f)+\text{a number},                                                                     \tag{3}
$$
*where $G_V$ is a raw insertion whose array at the level $s$ of the common schedule is at most*
$$
       |G_{V,s}|\le C_\epsilon\,M_{0,s}^{\bar w-4+1/100+2\epsilon}\,M_{s,N}^{-1+1/100+2\epsilon}\,|V| .                      \tag{4}
$$
*The components of $V_N$ outside $V_{w_0}$ are at most $C_\epsilon M^{1/100+\epsilon}|V|$, and
$|V_N|\le C_\epsilon M^{1+1/100+\epsilon}|V|$.*

*Proof.* *The coordinates at the cutoff.* By (9) of Jets, in the units $a_s$ of Cubic columns §1,
$|\mathcal L^1_{N,0}V|\le CM^{\bar w-4+1/100}|V|$. A unit stencil of the older integration has the
factor $(t^1_N)^{-n}(h^1)^{-k}$ in the place of $(t_N^2)^{-n}(h_N^2)^{-k}$. By Integration (3)–(4)
the ratio is a scale polynomial, at most $C_\epsilon M^\epsilon$, since $x_N$ grows like $\log M$.
Both sets of stencils are combinations of the same finite set (4) of Fields, and at the bare level
neither has an indicator. So $A_N$ is an admissible raw insertion in Columns and Products, with
$$
      \mathcal P\mathcal D_N[c]=\mathcal PA_N,\qquad |c|\le C_\epsilon M^{\bar w-4+1/100+\epsilon}\,|V| .                     \tag{5}
$$
The two integrations can use different combinations of stencils for one $v\in V_{9/2}$, for
example two different projections in the Bianchi identity. This is not important. A difference
with zero readings is in the next step.

*The effective vector.* Use §3 of Schedule field equations with $A_N$ in the place of the row
$\mathcal R$, and the units $a_s$ for the one label. By (8)–(11) there
$A_N=\mathcal D_N[\mathsf w]+G_V$ with $|\mathsf w-c|\le L(J_N)^{-9/10}|c|$, and the array of
$G_V$ is at most $C_\epsilon M^{\epsilon}M_{s,N}^{-(\bar w-3)}|c|$. With (5) and
$M=M_{0,s}M_{s,N}$ this is (4). Put $V_N=(a_r^2)^{-4}(\mathcal L_{N,r}^2)^{-1}\mathsf w$. Then (3)
is the definition of $O_{2,N}$, with the scalars that the two integrations subtract in the number.

*The size of $V_N$.* By Columns (4), (7) one step of $\mathcal L^{-1}$ is $L^4\mathcal M_s$. In
the units $a_s$ it has on the component $(w,\gamma)$ the diagonal block $L^{4-w-|\gamma|}H_w$, and
otherwise it maps $V_{\bar w}$ to the components of $V_{w_0}$ and of the $V_{w_0}e_\mu$, with
blocks at most $C_jL^{4-\bar w}$. So $V_{w_0}$ is an invariant subspace. On the quotient all
blocks are at most $C_jL^{4-\bar w}$, and by (1) of Schedule breaking the product of the steps is
at most $C_\epsilon M^{4-\bar w+\epsilon}$. With (5) this gives the first bound. In the component
$V_{w_0}$ the diagonal is $L^{4-w_0}H_{w_0}=L^{5-\bar w}H_{w_0}$, and the sum over the step at
which one passes from the quotient to $V_{w_0}$ is at most
$C_\epsilon M^{5-\bar w+\epsilon}|\mathsf w|$. This is the second bound. $\square$

The component $V_{w_0}$ can be large before one knows more: a field of dimension $\bar w$ on the
lattice can contain the lower field with a coefficient of order $1/a$.

## 4. The comparison map

**Lemma 3.** *Let $A_1,\dots,A_k$ be raw insertions of the common schedule at one level $N$, with
profiles whose supports have the mutual distances $\ge2\delta_0$, and centered: from each of them
its value under $\omega_{d,N}$ is subtracted. Let $|A_{i,s}|\le K_iM_{0,s}$ for all $s$. (a) Then
$|\omega_{d,N}(\prod_iA_i)|\le C_d\prod_iK_i$ for $N\ge N_0(d)$. (b) If moreover
$|A_{1,s}|\le K_1M_{0,s}M_{s,N}^{-1/20}$, then it is at most $C_d\,a_N^{1/20}\prod_iK_i$. The
constants depend on $k$, $\delta_0$, $d$ and the profiles.*

*Proof.* Let $A_i^{\rm ren}$ be $A_i$ without all scalars that the integration extracts from the
label $i$ alone. It differs from $A_i$ by a number. So the centered insertion is
$A_i^{\rm ren}-\omega_{d,N}(A_i^{\rm ren})$, and the extracted scalars, which can be large, never
occur. The bounds below for one label alone give $|\omega_{d,N}(A_i^{\rm ren})|\le C_dK_i$, with
the additional factor $a_N^{1/20}$ in the case (b). So it is enough to bound the words of the
$A_i^{\rm ren}$.

By Products §5 there are no subtractions between the labels. For a set $I$ of at least two labels
the cover of a nonzero entry at the level $s$ is $n\ge c\,\delta_0/(b_sa_s)$, so it gains more
than each power of $M_{0,s}$ for $s\ge s_0$, where $s_0$ depends on $\delta_0$ and $k$ only. By
the recursion (10) of Schedule short distance the arrays $A_s(I)$ and the scalars are at most
$C\prod_{i\in I}K_i$, summed over $s$. If $1\in I$ there is the additional factor
$M_{s,N}^{-1/20}$. It changes by $L^{1/20}$ in one step, which the gain pays for $s\ge s_0$, and
there are finitely many other steps. At the level zero the density of the word is a finite sum
over partitions, and each term has one factor that contains the label $1$. Use the bounds of the
unmarked part and of the vacuum in Reflection §4, beyond the onset at $d$, as for Limits (1). This
includes the case $k=1$. This is (14a) of Schedule field equations with the last step of the proof
of Theorem 3 of Schedule breaking. $\square$

**Lemma 4.** *Let $n\in\mathcal N_{d,N}$, the space (12) of Schedule field equations, with
$|n|\le K$. Then $\overline O_{2,N}(n;f)=R^n(f)-\overline G^n(f)$, where the array of $G^n$ is at
most $C_\epsilon KM_{0,s}^{\bar w-4+\epsilon}M_{s,N}^{-1+\epsilon}$, and*
$$
       |\omega_{d,N}(R^n(f)\,W)|\le C\,a_N^{-C}e^{-c\delta_0/a_N}                                                          \tag{6}
$$
*for each product $W$ of raw insertions with coefficients at most $a_N^{-C}$, at distances
$\ge\delta_0$ from $\operatorname{supp}f$ and from each other. The same holds for the reflected
insertion $\Theta R^n(f)$.*

*Proof.* The decomposition and the bound on $G^n$ are (13) and (14) there. $R^n(f)$ has mean value
zero. (6) is the proof of Lemma 2 (b) there. It uses the exact lattice equations and then Lemma 1
of Both deletions, that is a bound for the integral of the absolute value of a word of microscopic
letters. That bound allows bounded multipliers. So the proof holds for every $W$ that is a
polynomial in the letters with **bounded** coefficients that depend on the links, if no letter and
no link of $W$ is near $\operatorname{supp}f$.

If $W$ contains another row $R^{n'}(f')$, two points are different. Its kernels have infinite
range, and a gauge row contains the force $E_\nu(o')$. The force is the logarithmic derivative of
the weight, and with the collar it is not bounded. Take the rows in $W$ at mutual distances
$\ge\delta_0$, as in Theorem 2. The product of the weight and of these forces is a product of
derivatives of the plaquette factors, so it is smooth in the links.

* *First step.* Use the exact equation of $R^n(f)$ at a site near $\operatorname{supp}f$. It
  integrates by parts in a letter or in a link there. No plaquette contains such a link and also a
  link of a force $E_\nu(o')$, so the forces are not changed. What is left are terms in which a
  letter or a kernel of $W$ is deleted or varied. A kernel of $R^{n'}(f')$ is a sum over chains
  that start near $\operatorname{supp}f'$. A chain that contributes has an end letter or a link
  near $\operatorname{supp}f$, or else its end letter is deleted by a kernel that connects it with
  $\operatorname{supp}f$. In each case the chains together have at least the length
  $\delta_0/(4a_N)$. So each term has a factor at most $a_N^{-C}e^{-c\delta_0/a_N}$, also after
  one more derivative in a link.
* *Second step.* In these terms remove the forces one after the other, by (3) of Schedule field
  equations at the site $o'$. This replaces $E_\nu(o')$ by terms with bounded kernels, at most one
  more derivative in a link, and a fixed number of letters. The small factor remains. Now all
  coefficients are bounded, and Lemma 1 of Both deletions applies.

The microscopic integral is covariant under the reflection, so
$\omega_{d,N}(\Theta E)$ is the complex conjugate of $\omega_{d,N}(E)$. This gives the statement
on $\Theta R^n$. $\square$

**The map at a cutoff.** By Lemma 1 there is a complement $\mathcal C$ of $\mathcal N_2$ in
$\mathcal V$ with $V_{w_0}\subset\mathcal C$. By (15) of Schedule field equations
$\mathcal N_{d,N}\to\mathcal N_2$ in the iterated limit. So for $d\ge d_0$ and $N\ge N_0(d)$ also
$\mathcal V=\mathcal C\oplus\mathcal N_{d,N}$, and the projection $\pi_{d,N}$ onto
$\mathcal N_{d,N}$ along $\mathcal C$ is bounded by a constant. For $V\in\mathcal V$ put
$$
          n_N(V)=\pi_{d,N}V_N,\qquad c_N(V)=V_N-n_N(V)\in\mathcal C .                                                       \tag{7}
$$
Since $\pi_{d,N}$ vanishes on $V_{w_0}$, only the other components of $V_N$ enter in $n_N(V)$. By
Lemma 2
$$
       |n_N(V)|\le C_\epsilon M^{1/100+\epsilon}|V| .                                                                       \tag{8}
$$
With (3) and Lemma 4
$$
    \overline O_{1,N}(V;f)=\overline O_{2,N}(c_N(V);f)+R^{n_N(V)}(f)+\overline E_V(f),\qquad
       |E_{V,s}|\le C\,M_{0,s}\,M_{s,N}^{-1/20}|V| ,                                                                          \tag{9}
$$
since $\bar w-4+\frac1{100}+2\epsilon<1$ and $-1+\frac1{100}+2\epsilon<-\frac1{20}$. The null part
is not bounded by these estimates, but it is multiplied by the small number $M^{-1+\epsilon}$.
This is why $\mathcal C$ must contain $V_{w_0}$: the component of $V_N$ there is only known to be
at most $M^{1+1/100+\epsilon}$, and with it the remainder would not be small.

**Theorem 2.** *On a further subsequence of the cutoffs and then of the periods $c_N\to r$, where
$r$ is a linear map from $\mathcal V$ to $\mathcal C$, one for each $\bar w$, with the following
properties.*

* *(a) For all $V_i$ in the spaces $\mathcal V$ for $\bar w=4$ and $\bar w=\frac92$ and all
  profiles with disjoint supports*
$$
 \boxed{\displaystyle\ \omega_1\Big(\prod_{i=1}^k\overline O_1(V_i;f_i)\Big)=\omega_2\Big(\prod_{i=1}^k\overline O_2(rV_i;f_i)\Big)\ }           \tag{10}
$$
* *(b) $r$ is onto $\mathcal C$. So each newer field $\overline O_2(V;f)$, $V\in\mathcal V$, is
  equal to $\overline O_2(rV';f)$ for some $V'\in\mathcal V$, beside all products of newer local
  fields at positive distances. The kernel of $r$ is $\mathcal N_1$, and
  $\dim\mathcal N_1=\dim\mathcal N^0$.*
* *(c) On $V_{w_0}$ the map $r$ is the map $U$ of Matching, written in the coordinates of this
  note. Modulo $\mathcal N_2$ it commutes with the reflections and the signed permutations of the
  axes, and $r(v\,e_\mu)=(Uv)\,e_\mu$ for $v\in V_{w_0}$.*

*Proof.* *Products.* Insert (9) in each factor of
$\omega_{d,N}(\prod_i\overline O_{1,N}(V_i;f_i))$ and expand. Terms with a factor $R$ are at most
$Ca_N^{-C}e^{-c/a_N}$ by (6). The other factors are raw insertions, with coefficients at most a
power of $1/a_N$ by Lemma 2. Terms with a factor $\overline E$ and none with $R$ are bounded by
Lemma 3 (b), where $\overline O_{2,N}(c;f)$ has $K=C|c|$ by Products (6). So for $N\ge N_0(d)$
$$
 \Big|\omega_{d,N}\Big(\prod_i\overline O_{1,N}(V_i;f_i)\Big)-\omega_{d,N}\Big(\prod_i\overline O_{2,N}(c_N(V_i);f_i)\Big)\Big|
      \le C_d\,a_N^{1/20}\prod_i\big(|V_i|+|c_N(V_i)|\big).                                                                  \tag{11}
$$
*$c_N$ is bounded.* Let $|V|=1$ and $c=c_N(V)$. Take a profile $f$ in $x_4>0$ and apply the
reflection to (9). The common schedule is covariant under it, by Reflection §5, and
$\Theta\overline O_{2,N}(c;f)=\overline O_{2,N}(\theta c;\theta f)$ with an antilinear map
$\theta$ on $\mathcal V$. The arrays of $\Theta E_V$ have the bounds of $E_V$. So as for (11)
$$
 \omega_{d,N}\big(\Theta\overline O_{1,N}(V;f)\;\overline O_{1,N}(V;f)\big)
   =\omega_{d,N}\big(\overline O_{2,N}(\theta c;\theta f)\,\overline O_{2,N}(c;f)\big)+O\big(C_da_N^{1/20}(1+|c|)^2\big).              \tag{12}
$$
On the unit sphere of $\mathcal C$ the continuous functions $c\mapsto\|\overline O_2(c;f)\|_2^2$,
for all $f$, have no common zero, since $\mathcal C\cap\mathcal N_2=0$. The sphere is compact. So
there are finitely many $f_1,\dots,f_m$ and $\kappa>0$ with
$\sum_j\|\overline O_2(c;f_j)\|_2^2\ge4\kappa|c|^2$ on $\mathcal C$. These are values of
$\omega_2$ on words with two fields, and the convergence is uniform on bounded sets in finite
dimension. So for $d\ge d_1$ and $N\ge N_1(d)$ the sum over $j$ of the first term on the right of
(12) has a real part $\ge2\kappa|c|^2$. The left side converges to $\|\overline O_1(V;f_j)\|_1^2$
and is bounded for $d\ge d_1$ and $N\ge N_1(d)$. Together
$2\kappa|c|^2\le C+C_da_N^{1/20}(1+|c|)^2$, so $|c_N(V)|\le C$ for $N\ge N_2(d)$, with $C$
independent of $d$.

*(a)* Choose the subsequences such that $c_N\to r_d$ for each selected period and then $r_d\to r$.
The right side of (11) tends to zero. This gives (10) for each period, and then for $d\to\infty$.

*(b)* By (10) and (12) $\|\overline O_1(V;f)\|_1=\|\overline O_2(rV;f)\|_2$. So $rV=0$ if and only
if $V\in\mathcal N_1$, because $rV\in\mathcal C$. By Corollary 1 the rank of $r$ is at least
$\dim\mathcal V-\dim\mathcal N^0=\dim\mathcal C$. So $r$ is onto and
$\dim\mathcal N_1=\dim\mathcal N^0$. The statement on $\overline O_2(V;f)$ follows from
$\mathcal V=\mathcal C\oplus\mathcal N_2$ and the definition of $\mathcal N=\mathcal N_2$.

*(c)* Matching uses the reading vectors at the reference levels $r_w$ of the single weights. The
coordinates here are $(a_{r_w}/a_r)^4\mathcal L_{r,r_w}v$ in each integration, by §1 of Schedule
short distance. This is a fixed finite number of steps, and on $V_{w_0}$ it is an invertible
matrix that commutes with the symmetries. After this conversion (2) of Matching gives
$\overline O_{1,N}(v;f)=\overline O_{2,N}(U_{d,N}v;f)$ exactly for $v\in V_{w_0}$, with a bounded
$U_{d,N}$ and for each $f$. Compare with (9), beside the reflection of the same field. The
difference $\overline O_2(rv-Uv;f)$ creates zero in the limit. So
$rv-Uv\in\mathcal N_2\cap\mathcal C=0$. In the same way $r(ve_\mu)-(Uv)e_\mu\in\mathcal N_2$. Let
$\theta_1$ be the action of the reflection on the older fields. Then
$\overline O_{1,N}(\theta_1V;\theta f)=\Theta\overline O_{1,N}(V;f)$ has the two decompositions
with $c_N(\theta_1V)$ and with $\theta c_N(V)$. So $r\theta_1V-\theta rV\in\mathcal N_2$. The same
argument applies to the signed permutations. $\square$

The limits $r$ can depend on the subsequence. Fields with coinciding arguments are not compared:
the counterterms of the two integrations are different.

## 5. The older theorems in the newer functional

**Corollary 2 (translation of theorems).** *Let $\mathcal H_i^{\le9/2}$ be the closed span in the
reflection positive space of $\omega_i$ of the identity and the words of separated centered fields
$\overline O_i(V;f)$ with $V$ in the two spaces $\mathcal V$ and supports in $x_4>0$. There is a
unitary map $\mathcal J:\mathcal H_1^{\le9/2}\to\mathcal H_2^{\le9/2}$ with
$\mathcal J[\prod\overline O_1(V_i;f_i)]=[\prod\overline O_2(rV_i;f_i)]$. Each identity,
inequality or approximation in $\omega_1$ that contains only words of these fields holds in
$\omega_2$ for the fields $rV$.*

*Proof.* By (10) and (c) the map keeps scalar products. By (b) its image is dense. $\square$

**Theorem 3 (generation).** *Let $V\in\mathcal V$ for $\bar w=4$ or $\bar w=\frac92$, $U$ an open
set in $x_4>0$ that contains $\operatorname{supp}g$, and $W_1,\dots,W_m$ words of newer fields of
dimension at most $\frac92$, with supports in $x_4>0$ at positive distances from $U$. For each
$\epsilon>0$ there is a finite linear combination $E$ of the identity and of words of the $30$
fields $V_3,V_{7/2}$ of the newer functional with supports in $U$ and*
$$
            \max_i\big\|[\overline O_2(V;g)W_i]-[E\,W_i]\big\|_2<\epsilon .                                                    \tag{13}
$$
*The same holds if only the $6$ bilinears and the images $rv$ of the older conserved currents are
used in $E$. So the words of the $30$ fields are dense in $\mathcal H_2^{\le9/2}$.*

*Proof.* By Theorem 2 (b) let $V=rV'$ and let the fields in the $W_i$ be images too. Apply Theorem
1, (1), of Cubic generation to $\overline O_1(V';g)$ and the older words $W'_i$, and then
$\mathcal J$. By (c) the words of the older fields of $V_3$ and $V_{7/2}$ go to words of the newer
ones, with the same supports. $\square$

**Corollary 3.** *In $\omega_2$, for words of separated centered fields of dimension at most
$\frac92$:*

* *(a) The field $\Theta_{\mu\nu}=r(\Theta^1_{\mu\nu})$ of dimension at most four, with $\Theta^1$
  the stress tensor of Higher action §5, obeys*
$$
 \omega_2\big(\Theta_{\mu\nu}(\partial_\mu f)\,\overline O_2(V;g)\,W\big)=-\omega_2\big(\overline O_2(V;\partial_\nu g)\,W\big)                  \tag{14}
$$
  *if $f$ is one near $\operatorname{supp}g$ and has its support away from $W$.*

*Suppose moreover that $\omega_1$ is a limit along a sequence with vacuum energy $e=0$. Then:*

* *(b) There is a representation $D$ of $\operatorname{Spin}(4)$ on $\mathcal V/\mathcal N_2$
  under which the words are invariant, as in (4) of Cubic rotations.*
* *(c) The images $rJ_{\mu\alpha}$ of the older conserved currents act on the fields of dimension
  at most $4$: with linear maps $\mathsf Q_\alpha$ on the quotients by the null fields, to the
  quotient of dimension higher by $\frac12$,
  $\omega_2(rJ_{\mu\alpha}(\partial_\mu f)\overline O_2(V;g)W)=\omega_2(\overline O_2(\mathsf Q_\alpha V;g)W)$.*

*Proof.* The older statements are Cubic generation (2), Cubic rotations, Theorem 1, and Higher
action, Theorem 1 for $w\le4$. All fields in these identities have dimension at most $\frac92$ if
those in $W$ do, and both sides are values on separated words. So (10) applies. It does not need a
half-space.

*The quotients.* The older maps act on the quotient of $\mathcal V$ by the fields that vanish
beside all words $W$ of dimension at most five. Cubic rotations has the two spaces with the top
dimensions $\frac92$ and $5$. The space $\mathcal V$ for $\bar w=4$ is contained in the second one,
and $D$ maps it to itself by the end of §3 there. If $V$ vanishes beside all these $W$, then it is
in $\mathcal N_1$, since the reflected field is one of the $W$. Conversely let
$V\in\mathcal N_1$. By Theorem 2 (b) $rV=0$, so $V$ vanishes beside all words of dimension at most
$\frac92$, by (10). By §3 of Cubic rotations words of the generators are enough to separate the
points of the older quotient. So $V$ is zero in it. Hence the older quotient is
$\mathcal V/\mathcal N_1$, and $r$ is an isomorphism of it to $\mathcal V/\mathcal N_2$. $\square$

[Vacuum energy, Theorem 1](overlap_vacuum_energy_zero_dec26.md), blob
**d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**, gives $e=0$ for almost every coupling along suitable
periods. The construction of Common passes to subsequences of the depths of a given original
sequence. We did not examine whether its periods can be taken inside that selection, so $e=0$ is a
hypothesis here. Theorems 2, 3 and (14) do not use it.

A statement of the older notes in which fields of dimension $5$ occur in an essential way is not
covered, for example the action of the supercharges on the fields of dimension $\frac92$. The
invariance of $\omega_2$ under translations is known for the fields of every dimension, by
Translations (1).

## 6. What this gives and what it does not

* **D03.2.2.** The normalized fields of the two constructions agree up to dimension $\frac92$, up
  to a finite linear map.
* **E11, E12.2, D06.2, D08.** The Ward identity of the stress tensor holds in the functional with
  fields of every dimension, for the generators of dimension at most $\frac92$. If $e=0$, so do
  the covariance under $\operatorname{Spin}(4)$ and the separated identities of the supercharges.

It does not give the following.

* These statements for fields of dimension five and more. The next step is to show that the $30$
  lowest fields generate all of them on the common schedule. (13) for the color-odd field
  $\epsilon XXX$ is the input for this.
* A comparison beside newer fields of higher dimension as spectators. In (13) the $W_i$ have
  dimension at most $\frac92$.
* Uniqueness of $r$, its numerical values, or a rate of convergence.
* The identification of $rJ$ with the current $J^u$ of Schedule breaking. OpenAI Codex has
  announced this as its next step.
* Coinciding arguments, measured links, or auxiliary observations.
* An identification for the dimension $5$. The argument should work there with a finer count of
  the null components. It is not needed below.

## 7. Finite check

    python3 -I -B -W error check_overlap_schedule_older_fields_dec26.py

The [checker](check_overlap_schedule_older_fields_dec26.py) tests finite statements only.

* The dimensions in (1), and $\dim\mathcal N^0=40$ and $136$, from the ranks of the amplitudes of
  the free fields on null momenta modulo a prime. The three-gluino amplitudes have rank $20$.
* The color contraction within $\epsilon XXX$ is zero, and the largest number of open slots of a
  connected contraction of two fields is four.
* Lemma 2 for products of random block matrices with ratios that grow along the schedule: the
  sizes $M^{4-\bar w}$ on the quotient and $M^{5-\bar w}$ on $V_{w_0}$, which are reached, the
  effective vector with the remainder (4) at each level, and (8), (9). With a complement
  $\mathcal C$ that does not contain $V_{w_0}$ the remainder is not small.
* The exponents in the filled torus of §2 for a saturated recursion with sample constants. The
  weight $L^{-2(s-q)}$ pays the growth $\frac{51}{100}$. Without this weight the recursion is not
  small.
* The argument for Theorem 2 in a finite-dimensional model. The older fields are given, the null
  fields move with the cutoff, and the null part of $V_N$ grows. The error of (9) has the size of
  (12), and $c_N$ is bounded and converges. At the largest cutoff $c_N$ keeps the scalar products,
  and its rank is that of the older fields, up to the error. If the null parts are not removed,
  there is no limit.

It does not test an estimate of the packets, the steps of the older integration with cubic forms,
the equality of the two microscopic integrals, or a limit of the interacting integral.

## 8. Review

A separate agent of the same model family as the author read the note with the task of finding
errors. This is an AI review inside one model family. It is not independent and supports no grade.

It derived Lemmas 1 and 2, the list in the proof of Theorem 1, (7)–(12) and the proof of Theorem 2
again, and found no error that blocks a theorem. It found the following, which is repaired above.

* The rotations and the supercharges need $e=0$, which was not said. The passage to the quotients
  in Corollary 3 was not argued.
* The introduction said that translations are not known on the common schedule. This was wrong.
* The coordinates at the cutoff were quoted with the wrong unit of the profile derivative. The
  mean values in Lemma 3, the kernels of infinite range in Lemma 4 and the reference levels in
  Theorem 2 (c) were not treated.
* Several tests in the checker could not fail or did not test what this note said. They were
  replaced.

The agent then read the repaired passages. It found one more gap, in Lemma 4: a gauge row in $W$
contains the force, which is not bounded with the collar, so Lemma 1 of Both deletions could not
be used directly. The second step in that proof is new. It follows the repair that the agent
proposed. The logic of the introduction about "onto" and two sentences in Corollary 3 were
completed, and three more tests that could not fail were replaced. The agent has not read these last
changes.

It read the older one-step estimate with cubic forms and the filled torus for plausibility only.
It did not check the proofs of the packets or the November inputs. A reading by another model
family is needed. It should start with Lemma 4, (9), and the list in the proof of Theorem 1.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
