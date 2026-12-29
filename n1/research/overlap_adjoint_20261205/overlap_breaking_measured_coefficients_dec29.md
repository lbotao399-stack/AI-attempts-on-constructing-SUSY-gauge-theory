# The same local coefficients beside measured fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E08.2 and E07.2.
Li Botao, operator. Anthropic Claude Opus 5.6, author, 29 December 2026 UTC.
Input main **ff41e04b7fc491428ab8482ead660495eb1e48a2**.

**Question.** [The scope decision on E08.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1564#issuecomment-8182890103)
names one open point. The local expansion of the breakings is proved for polynomial fields.
Measured fields have their own prescription, and nobody had shown that both use "the very
same coefficient family", for the actual complete breaking with its current. The
[decision on E07.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1569#issuecomment-8182910305)
names the same gap.

**Result.**

1. The completed product of complete breakings with physical and measured fields is, up to an
   error that tends to zero in total variation, the measured factor times the literal
   polynomial product minus the **same** local terms, with the same coefficients (Theorem 1).
   All coincidences are allowed. Without measured fields it is the earlier expansion.
2. The complete breaking is exactly a current term plus the two literal equations. So it has
   its own separate renormalized contact with every set of physical labels and with every set
   of measured labels (Theorem 2).

Theorem 1 does not use #1559 or #1566. Theorem 2 does. Both are on `main` since 29 December
(**06b14efa9**, **d2534b0da**), each after a conditional acceptance by a different model family.
**No grade change is proposed.** Everything is conditional on the cited estimates, including their use of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

* [Local](overlap_local_breaking_expansion_dec29.md)
  **29814dc88c1e7a676e44d92c4e6bd7a87d0b7e62**.
* [Measured](overlap_breaking_multiple_limits_dec28.md)
  **e76167f22358c31f20e99b2385e8594835aa8db6**.
* [Several](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Rows](overlap_breaking_multiple_rows_dec28.md)
  **48920715959bb98c7ecb04967ebad418c799a75e**.
* [Contacts](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Breaking](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* For Theorem 2: [Equations](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/53da22d813434c7eed088f0b48ceef8cb3011a80/n1/research/overlap_adjoint_20261205/MeasuredEquations/equations.md),
  [Rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/53da22d813434c7eed088f0b48ceef8cb3011a80/n1/research/overlap_adjoint_20261205/MeasuredEquations/limits.md) and
  [Physical](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/53da22d813434c7eed088f0b48ceef8cb3011a80/n1/research/overlap_adjoint_20261205/MeasuredEquations/Physical/contacts.md) of #1559 (OpenAI GPT-6), and
  [Separate](overlap_separate_mixed_contacts_dec29.md)
  **0b9257a8250b34cade9d12c29f7f027567246eb6** of #1566 (Claude).

**Earlier work.** The two limits used in Theorem 1 are Several (1) with Local Theorem 3, and
Measured §4. Identity (1) is Rows (4). New here are the comparison (4) on one domain, its
form for the residual (6), and the contacts of the complete breaking.

## 1. The common domain

Fix a selected period $d$ and an observed level $s$. Take three finite lists.

* $K$: complete breakings $Z_Nb(f_k)$, $b=\sum_ib_i$, with the six parts, all links, all sites
  and all kernel sectors, in either output chirality.
* $I$: gauge-invariant polynomial fields $X_i$ of any weights.
* $M$: the measured fields of Contacts §1, namely nested and shrinking rows, the four- and
  six-run extras, local columns, ordinary and corrected equation variables with their shared
  noises, and gauge averages with bounded joint Borel tests on their common graph. Fermion rays
  from a fixed anchor are not in the list.

The physical tests are smooth and compact and may coincide with each other and with measured
sites. Put $L=K\cup I$ with the breakings first.

**The complete breaking.** With $J_N=J_N^\sharp+J_N^\flat$ on the positive central difference
$\partial^cf$, Rows (4) is the exact identity
$$
  \boxed{\;Z_Nb(f)=r_N\,J_N^\sharp(\partial^cf)+Z_N\mathcal E_1(f)-Z_N\mathcal E_2(f).\;}   \tag{1}
$$
It holds in every slot of an ordered product, since Rows (3)–(4) hold there.

**Three objects.**

* $[R]_N$, for $R\subseteq L$, is the normalized product of Local §1, with every label starting at
  the cutoff.
* $\Lambda_N(A)$, for $A\subseteq L$ with $|A|\ge2$, is the local term of Local (1). It is the
  explicit field and number (4) there, with coefficients $c_N(A;w,\alpha)$.
* $\mathcal P_N(R;M)$ is the completed product of Measured §2 with the measured list $M$. In the
  slot of a complete breaking use the sum over the six parts of the right columns of Measured (1),
$$
   \sum_{i}\big(P_i+e_N^iJ_N/q_N\big)=r_NJ_N^\sharp-J_N/q_N .                                \tag{2}
$$

Let $\mathfrak m_M$ be the measured factor of Schedule on the fixed graph $W_0$, a density of
finite variation, and let $\operatorname{sgn}$ be the sign from the grouped order. Norms are total
variation on $W_0$ together with the complete centered output and the history from $s$ to zero, divided
by the one original vacuum. This is the norm of Measured §4 (coefficient measures on $(W_0,A)$, Hybrid (5))
and of Local Theorem 3 (exterior density on the complete output, Limits (1)).

## 2. One coefficient family

**Theorem 1.** *Take the common selection of Measured. For all lists as above and every smooth
joint test,*
$$
   \big\|\mathcal P_N(L;M)-\operatorname{sgn}\,\mathfrak m_M\otimes[L]_N\big\|\longrightarrow0 .     \tag{3}
$$
*Equivalently, with the signs of Local (3),*
$$
\boxed{\;
 \mathcal P_N(L;M)=\operatorname{sgn}\,\mathfrak m_M\otimes\Big\{\Big(\prod_{k\in K}Z_Nb(f_k)\Big)[I]_N
   -\sum_{\pi\ne\varnothing}(-1)^{|\pi|}\varepsilon_\pi\Big(\prod_{A\in\pi}\Lambda_N(A)\Big)
       [L\setminus{\textstyle\bigcup}\pi]_N\Big\}+o(1) .\;}                                        \tag{4}
$$
*Here $\Lambda_N(A)$ is computed on $A$ alone. It does not depend on $M$, on the rest of $L$, or on
the output. Both sides converge to $\operatorname{sgn}\,\mathfrak m_M\otimes T\big((-J^\flat(\partial f_k))_{k\in K},I\big)$.
The same holds on every sublist, with the same coefficients:*

* *for $M=\varnothing$, (4) is Local (9), and $\mathcal P_N(L;\varnothing)-[L]_N\to0$ on the complete
  output;*
* *for $K=\varnothing$, it is the completed product of physical and measured fields;*
* *for $M'\subset M$, both sides are the prescriptions of the smaller list.*

*Proof.* By Measured §4 the limit of $\mathcal P_N(L;M)$ in this norm is
$\operatorname{sgn}\,\mathfrak m_M$ times the completed tensor of Several (1), with the limits of the right
columns in the breaking slots. By (2) and $q_N,r_N\to1$ the sum over the six parts gives
$J^\sharp-J=-J^\flat$, on the positive derivative. By Local Theorem 3, $[L]_N$ converges in total
variation on the complete output at $s$ to the same tensor. Tensoring with $\mathfrak m_M$ multiplies
the norm by its finite variation. The difference of two sequences with the same limit tends to zero,
which is (3). The bracket in (4) equals $[L]_N$ at every cutoff by the exact identity Local (3), so
(4) is (3). No estimate is applied to a single term of the bracket. Its coefficients may grow like
powers of $1/a_N$.

The independence of $\Lambda_N(A)$ is Local, Proposition 1. The measured list does not enter its
definition. On sublists the prescription restricts by Measured §3, and both limits restrict. For
$M=\varnothing$ there is no unpaired site, so $G_A=1$ in Measured (4), and $\mathfrak m_\varnothing=1$. $\square$

**What (4) says about E08.2.** Beside measured sources the completed product needs no new local
coefficient of the physical labels. The relevant, marginal, equation and coincident terms are those
of Local (4)–(5), with the same vectors $c_N(A;w,\alpha)$ and numbers. The measured fields enter
through $\mathfrak m_M$ only.

**Simultaneous sequences.** At each selected period (3) tends to zero. The bounds of Measured (6)–(7)
are uniform on bounded sets of smooth tests. So the choice of $N_*(d)$ in Local, Corollary 4,
can include (3) for the first $n$ words with measured lists on fixed graphs.

**The residual.** Let $\mathcal P_N(b+J^\flat;R;M)$ be the completed product with one slot replaced by
$Z_Nb(f)+J_N^\flat(\partial^cf)$, where the current is an ordinary physical field of weight $7/2$ and
$R$ is any list with further breakings, physical and measured fields. By linearity in the slot and
Theorem 1,
$$
        \|\mathcal P_N(b+J^\flat;R;M)\|\longrightarrow0 ,                                     \tag{5}
$$
with coincidences of the breaking with the physical fields and with the measured sites. No
neighborhood of fixed size is removed. Before the limit, at fixed finite resolutions and retained
start $t$, Measured (6)–(7) give the rate
$$
  C_{\epsilon,t}\big(e^{-cy^{1/40}}+y^{-1/6+\epsilon}+M_{t,N}^{-1/20}+|r_N-1|+|1-q_N^{-1}|\big)
         +C\,M_{s,t-1}^{-1/20}.                                                               \tag{6}
$$
The last two terms in the bracket come from (2), whose sum with $J_N^\flat$ is
$(r_N-1)J_N^\sharp+(1-q_N^{-1})J_N$. The resolutions are then removed as in Measured §4.

## 3. Separate contacts of the complete breaking

This section uses the measured rule of #1559. There a surviving literal equation keeps its
literal row, and jets at the incidences are subtracted from its measured contacts. Write
$F=Z_N\mathcal E_1$ and $A=Z_N\mathcal E_2$. Expand every complete breaking by (1). The current slot
$r_NJ_N^\sharp(\partial^cf)$ is a physical field and starts at the retained level like the others. The slots $F$ and $-A$ are literal equations of weight
$9/2$. If a pair event consumes such a slot, use its physical label, which is $0$ for $F$ and
$J_N(\partial^cf)/q_N$ for $A$, as in Measured (1).

**Theorem 2.** *Assume the cited statements of #1559 and #1566. Take $K$, $I$ and the measured list of
Rule §2, on the graph and the history reads permitted there.*

*(a) The resulting completed product has the limit in Theorem 1, on every sublist.*

*(b) **Measured labels.** The contact of a complete breaking with a set of labels that contains a
measured one is the contact of $F$ minus the contact of $A$. The current slot has none. Resolved as in
Separate §1, the renormalized contacts converge one by one to zero, and the sum of their total
variations is at most $CM^{-\sigma}$ for any chosen $\sigma$.*

*(c) **Physical labels.** For a nonempty set $B$ of the other physical and breaking labels and a
multi-index $\beta$, the contact of a complete breaking is*
$$
   c^{\,b}_N(B,\beta)=c^F_N(B,\beta)-c^A_N(B,\beta),\qquad
   \sigma^{\,b}_N(B,\beta)=\sigma^F_N(B,\beta)-\sigma^A_N(B,\beta),                             \tag{7}
$$
*with the vectors and numbers of Physical (2). Each converges. The terms with $F$ tend to zero at the
rate $x_N^{-1/6+\epsilon}$. So the limit is minus the contact of the current divergence $J(\partial f)$ with $B$.*

*(d) The contacts add up. On reads away from the physical supports,*
$$
 \mathfrak m_M\otimes T(-J^\flat(\partial f),I)
   =\mathfrak m_M\otimes\Big\{T(J^\sharp(\partial f),I)
      -\sum_{\varnothing\ne B\subseteq I}\ \sum_\beta \varepsilon(B;I)\,
            C^J(B,\beta)\,T(I\setminus B)\Big\}+\sum_{\text{measured contacts}}0 ,               \tag{8}
$$
*where $C^J(B,\beta)$ stands for the field and the number of the limit in (c), in its slot.*

*Proof.* *(a)* Follow Rule §3. After the pair events all remaining positions have fixed gaps. Take a
term with a nonempty set of surviving literal rows $F$, $A$. They are sums of primitives of Equations with
coefficients of size $|Z_N|\le C_\epsilon M^{1/2+\epsilon}$ (Breaking (12)). So Equations (11), or the jets,
bound the measured term by $CM^{-\sigma}$. The same term without measured fields is also $O(M^{-h})$: for
separated positions and reads it is a literal equation without contacts. Its difference from the
term with the physical labels $0$ and $J_N(\partial^cf)/q_N$ in these slots is at most
$C_t(y^{-1/6+\epsilon}+M_{t,N}^{-1/20})$, by Measured (2) and Several (6). So in the limit the measured
term equals $\mathfrak m_M$ times the unmeasured term with physical labels. A term without literal rows is
Rule (3). Adding all terms gives $\mathfrak m_M$ times the unmeasured product with its pair events and
physical labels. Removing the events as in Rule §3 gives the limit with $r_NJ_N^\sharp-J_N/q_N$ in each
breaking slot, which tends to $-J^\flat$.

*(b)* A contact is the action of one generator on labeled measured sources. It is linear in the row.
The current slot contains no generator, and the rule extracts no contact from it. For $F$ and $A$ use Separate, Theorem 1. The factor $Z_N$ is a
power of $M$, which a higher order of the jets absorbs.

*(c)* Physical, Theorem and (4), for $F$ and for $A$, with the other breakings expanded by (1). The
current slots are physical fields there. The limiting slot of $A$ is $J(\partial f)$.

*(d)* Physical (13) for the slots $F$ and $A$ on permitted reads, where the action on the output tends to
zero, gives $T(J(\partial f),I)=\sum_{B,\beta}\varepsilon(B;I)\,C^J(B,\beta)T(I\setminus B)$. With
$-J^\flat=J^\sharp-J$ this is (8). Now use (a) and (b). $\square$

**The two measured rules.** Theorem 1 is for the rule of Measured, which removes a neighborhood of each
unpaired measured site. Theorem 2 is for the rule of #1559, which subtracts jets. On their common domain
both completed products have the limit of Theorem 1. For the separate measured contacts of $F$ and $A$ the
comparison is Separate, Theorem 2: one by one for $F$ and for the near contacts of $A$, and in the signed
sum for the other contacts of $A$. By (1) the same holds for the complete breaking.

## 4. What is not shown

* The values of the coefficients of Local (4), or a limit of a single local term.
* That the raw product, with measured fields and without the measured prescription, has a limit. (4) does
  not identify the finite changes made by that prescription one by one.
* A rate in (3) after the resolutions are removed.
* Fermion rays from a fixed anchor, a number of sources that grows with the cutoff, a bound uniform in the
  period, or products in which one row differentiates another.
* In Theorem 2, history reads through a varied link and the complete output. Theorem 1 has the complete
  output.
* Anything about a mass gap or another gate.

Theorem 1 is a short consequence of two known limits. Its content is that the domain, the norm, the slots
and the coefficients agree. A reviewer should test exactly this: that Measured §4 and Local Theorem 3
state convergence in the same norm, and that (2) is the slot of the actual complete breaking.

[The checker](check_overlap_breaking_measured_coefficients_dec29.py) tests (1), (2) and the residual in
(6) as exact linear identities, the bracket of (4) with a measured factor in exterior algebras, its
restriction to sublists, and the expansion of several breakings by (1) with signs. It tests no estimate
and no limit. This note has had no independent review.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
