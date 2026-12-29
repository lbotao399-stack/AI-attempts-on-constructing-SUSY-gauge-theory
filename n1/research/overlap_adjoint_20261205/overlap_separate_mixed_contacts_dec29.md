# Separate contacts of equations of every weight with measured fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2.
Li Botao, operator. Anthropic Claude Opus 5.6, author, 29 December 2026 UTC.
Input main **fc43bcf50** and the packet
[#1559](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559)
at **53da22d813434c7eed088f0b48ceef8cb3011a80**, merged on 29 December as
**06b14efa980faaa708fbd9d832a030f02084ffa6**. Equations, Jets, Rule and Physical are the same
files there. Weight five was corrected in between and is cited in the corrected version.

**Question.** [The scope decision on E10.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1561#issuecomment-8181839666)
names one first missing statement: "separate *renormalized physical mixed-contact
maps*" on the measured sources above weight $9/2$, "and their agreement on restriction
with the already proved prescription".

**Result.** Resolve the contact of each literal equation with the measured sources by
the equation, by the way it hits, by the labels it meets and by the place of the hit.
With the subtraction of #1559 every such renormalized contact converges, and the sum of
their absolute values tends to zero (Theorem 1). On the common domain with the earlier
rule, every contact that this rule removes has the same limit in both rules, one by one.
For gluino equations of any weight these are all contacts. For the gauge equations of
weight $9/2$ the remaining contacts agree in their sum (Theorem 2). **No grade change is
proposed.**

Everything is conditional on the cited estimates, including their use of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

* [Equations](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/53da22d813434c7eed088f0b48ceef8cb3011a80/n1/research/overlap_adjoint_20261205/MeasuredEquations/equations.md),
  [Jets](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/53da22d813434c7eed088f0b48ceef8cb3011a80/n1/research/overlap_adjoint_20261205/MeasuredEquations/jets.md) and
  [Rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/53da22d813434c7eed088f0b48ceef8cb3011a80/n1/research/overlap_adjoint_20261205/MeasuredEquations/limits.md)
  of #1559 (OpenAI GPT-6). Corollary (6a)–(6b) of Equations, added there later, writes the total
  contact of one equation. Here the total is resolved.
* [Gluino](overlap_gluino_equations_dec29.md)
  **c13bb66312fed054681cb97871a597434f0d49af**.
* [All](overlap_all_equations_dec29.md)
  **c0e3c91772ef08eca0d0bbb2287083969f4ec6da**.
* [Several](overlap_several_equations_dec29.md)
  **8dd316293e95ad19363e2871319f163052fd710a**.
* [Near](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Contacts](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Null operators](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.

**Earlier work.** The contact calculus, the bound summed over resolved contacts and the
subtraction by jets are #1559. The earlier rule and its limits are Near, Contacts, Several,
Gluino and All. New here are the resolution at fixed scalar pairs and the comparison of
the two rules contact by contact.

## 1. Resolved contacts at fixed pairs

Use the notation of Equations. Take one term of the physical prescription. It has literal
rows $R_i=L_iP_i$, $i\in P$, at positions $x_i$ with positive physical gaps from each other
and from the other physical reads, which are at the retained start and are contained in $Q$.
Its test $\Phi$ already contains the event factors. Both rules reduce to such terms. They may
use different finite physical replacements, so the comparison below is for any one term.

Fix a set $\pi$ of scalar pairs of measured labels, the set $A$ of the unpaired labels and
the fine sites $v$ of the columns in $A$. Let $s_\pi$ be the product of the pair entries, and
let $f_A,r_A$ be the equation and ordinary columns of $A$, $p_A=C^{-1}(f_A+r_A)$. The part of
the measurement (2) of Equations with these data is
$$
      \mathcal M_{\pi,A}Q=s_\pi\,e^{-r_A^TX}\,Q(X+p_A).
$$
Gauge observations multiply it. For one gluino and one gauge generator the proof of Equations
(5)–(6) gives, with $u_A=\dot r_A+b^Tf_A$,
$$
\boxed{\begin{aligned}
 [L_i,\mathcal M_{\pi,A}]&=-\mathcal M_{\pi,A}\,(C^{-1}r_A+DC^{-1}f_A)_i,\\
 [L_e,\mathcal M_{\pi,A}]&=\gamma\,\mathcal M_{\pi,A}\Big(\dot r_A^Tp_A+\tfrac12f_A^TBf_A
        -u_A^TX+\big(C^{-1}(\dot f_A+u_A)\big)^T\partial\Big)+\gamma\,\dot s_\pi\,\mathcal M_{\varnothing,A},
\end{aligned}}                                                                             \tag{1}
$$
and the derivative of the gauge observations. In (6) of Equations the term $\dot r^Tp$ cancels
against a part of $\dot S$. That cancellation is between different sets $\pi$, so here both
terms are kept.

A **contact** $\rho$ is one term of the ordered expansion of Jets §1 for a nonempty set
$J\subseteq P$ of equations, now also at fixed $\pi$, $A$ and $v$. Its data are the equations
in $J$, for each of them the kind of hit in the table and the labels it meets, and the
placement, bond or occurrence. Let $U_\rho$ be its value and $U_\rho-\mathcal J_\rho$ the
value after the subtraction (2) of Jets at the incidences $z_i$, $i\in J$.

| Kind of hit | Term in (1) | Incidence |
|---|---|---|
| ordinary source | $C^{-1}r_A$ | its site $v$ |
| equation source | $DC^{-1}f_A$, $b^Tf_A$, $f_A^TBf_A$ | its site $v$, up to a short kernel |
| transport or placement | $\dot r_A$, $\dot f_A$ | the differentiated bond |
| scalar pair | $\dot s_\pi$ | the differentiated bond |
| gauge observation | its weak derivative | the differentiated bond |
| free letter left at an endpoint by an earlier transport hit | first two terms of (1a) | that endpoint, a site $v$ of $A$ |

The last row needs a remark. Two hits at different roots can also be joined by the recursion
(7) of Equations. For a gluino root $i$ after a gauge root $e$ the commutator of $L_i$ with the
operator in the second line of (1) is
$$
   -\gamma\big(C^{-1}\dot r_A+DC^{-1}\dot f_A+C^{-1}b^Tf_A\big)_i .                             \tag{1a}
$$
This follows from (1), with $K=(1-D)C^{-1}$ and the canonical relations. A transport hit leaves its
letter at the endpoint $v$ of the measured column, which can be far from the differentiated
bond. The gluino root then meets the measured label **at** $v$. The third term joins the two
roots by a kernel.

**Theorem 1 (separate maps).** *Take equations of any fixed weights and spins, gluino or gauge,
and the measured list of #1559. For every $\sigma>0$ there is an order $m$ of the jets such
that, uniformly on bounded sets of smooth tests with the given gaps,*
$$
   \boxed{\;\sum_\rho\big\|(U_\rho-\mathcal J_\rho)(\Phi)\big\|_{\rm TV}\le C\,M^{-\sigma}\;}       \tag{2}
$$
*on the measured graph and the permitted history reads. So for every set $c$ of contacts
chosen by the data above, the renormalized map $\Phi\mapsto\sum_{\rho\in c}(U_\rho-\mathcal J_\rho)(\Phi)$
converges, and its limit is zero. This includes the limit in the rule of #1559 with arbitrary
coincidences of the physical fields.*

*Proof.* This is Jets (3) for a finer list of contacts. Its proof uses a power bound for the
sum of the absolute values, Jets (1), and an incidence near each root, Jets §2. There are
boundedly many sets $\pi$. The pair entries, the columns at fixed $v$ and their link
derivatives have polynomial absolute sums, as in Jets §1. So Jets (1) holds for the finer
list, with a larger power. For the incidences use Jets §2 in the version cited above, which treats the
free letters at remote endpoints. The two new terms $\dot r_A^Tp_A$ and $\dot s_\pi$ contain a link
derivative of a measured coefficient at the root. The differentiated bond is their incidence,
as for the other transports. A joint gauge observation is not divided. The recursion (7) of
Equations at fixed $\pi,A$ uses (1) in the place of (5)–(6) there and again adds only creations,
deletions and link coefficients. For the last statement, a fixed resolution has finitely many
terms, each with separated literal rows after the pair events, and (2) holds for each of them.
In a term in which a null slot was consumed by a physical block there is no literal row in
this slot, and Rule §3 compares the term with the product of the measured factor and the
physical value. The resolutions are removed on the common diagonal after these errors. $\square$

## 2. Agreement with the earlier rule

The earlier rule multiplies the test of the term at fixed $\pi,A,v$ by
$$
   G_A(x)=\prod_{i\in P}\ \prod_{v\in A}\big(1-\eta_E((av-x_i)/a_q)\big),                             \tag{3}
$$
and leaves the pairs unchanged (Several (6), Contacts (3)). If a version of the rule also has a
factor (3) for slots that are numbers, include it in the test of that term. The bound (2) is
uniform for bounded tests that depend on $v$, so nothing below changes. The bump $\eta_E$ is one for
arguments of length at most some $\kappa>0$. The common domain has the null fields of Gluino, of
any weight, the odd null fields through weight $9/2$ of All, and the measured list of
Several §4. Gauge equations of weight above $9/2$ are not in it. For them the earlier rule has no
limit in general: [weight five](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e7a917547df23be2658606937e2d18d3fb7d34bc/n1/research/overlap_adjoint_20261205/MeasuredEquations/weight-five.md)
of #1559 gives a divergent example with a measured gauge average and no unpaired site. Theorem 1
applies to these equations, and there is nothing earlier to compare it with.

A contact is **near** if for some $i\in J$ its incidence $z_i$ is within $\kappa a_q/2$ of the
site $av$ of an unpaired label $v\in A$. Hits on an ordinary or an equation source, and
contractions with a letter left at an endpoint, are always near for large $N$. The other hits are
near only if the bond is.

**Theorem 2 (agreement).** *On the common domain, in every term as in section 1:*

*(a) For every $h>0$ the near contacts of the earlier rule satisfy
$\sum_{\rho\ \rm near}\|U_\rho(G_A\Phi)\|_{\rm TV}\le C_hM^{-h}$. So*
$$
 \sum_{\rho\ \rm near}\big\|(U_\rho-\mathcal J_\rho)(\Phi)-U_\rho(G_A\Phi)\big\|_{\rm TV}\le C\,M^{-\sigma} . \tag{4}
$$
*Each separate near contact, and each chosen set of them, has the same limit in both rules.*

*(b) If $J$ contains a gluino equation, of any weight, the contact is near or has a long entry of
a marked kernel. The absolute sum of the contacts of the second kind is $O(M^{-h})$ for every $h$,
in both rules. So for gluino equations (4) covers every contact with the measured sources, up to
this sum.*

*(c) The other contacts concern gauge equations of weight $9/2$ only. In the earlier rule their
signed sum $\sum U_\rho(G_A\Phi)$, over all $\pi,A,v$, is at most
$C_t(e^{-cy^{1/40}}+a^{1/4})$ in total variation. In the new rule each of them tends to zero by (2).
So their sums agree in the limit.*

*(d) The completed products of the two rules have the same limits, on every sublist of the
physical, null and measured labels.*

*Proof.* *(a)* In a contact that is not discarded in Jets §2 the root and its incidence satisfy
$|x_i-z_i|\le C_2ab_N^*$, and $b_N^*=\lceil y^2\rceil$, so this distance is below $\kappa a_q/2$ for large
$N$. If the contact is near at $i$, then $|x_i-av|\le\kappa a_q$ and the factor of $(i,v)$ in (3) is
zero. So $U_\rho(G_A\Phi)=0$. This also holds for the shifted evaluations in finite differences,
since their shifts are $O(a)$ and one can reduce $\kappa$ slightly. The discarded contacts have a long
entry of a marked kernel. Their absolute sum is $O(M^{-h})$ by Jets §2, for any bounded test and also
if it depends on $v$. With (2) this gives (4).

*(b)* By (1) the contact of a gluino generator is $-(C^{-1}r_A+DC^{-1}f_A)_i$. Both terms contain
an unpaired label, and $C^{-1}$ is diagonal in the sites. The contacts with a long entry are the
discarded ones of (a), with the bound given there. Consider the others. The pairs do not enter, because the
generator has no link derivative and commutes with $s_\pi$. In the recursion (7) of Equations the
commutator of a gluino generator with an earlier contact contracts one of its free letters. By
Jets §2 such a letter is near an earlier root or at an endpoint of a measured column. The first
case joins two separated roots by a kernel and is discarded, as the third term of (1a). In the
second case the endpoint is the site of an unpaired label, as in the first two terms. If a later
gauge generator differentiates the gluino contact, the site stays the same. So the hit at the root
$i$ is at a site in $A$, up to a short kernel.

*(c)* For the null fields of Gluino and All the rows are gluino rows and the gauge rows of
weight $9/2$, so by (b) a contact that is not near has only the latter in $J$. Apply (10)–(11) of
Equations with $\mathcal M_{\pi,A}$ in the place of $\mathcal M$ and with the test $G_A\Phi$, at fixed
$\pi,A,v$. This is allowed: (8) there holds for every polynomial operation with smooth coefficients,
and the error estimate uses only the locality of the kernels at the separated roots and
polynomial absolute costs. The sums over $\pi,A,v$ cost a power of $M$. So
$$
  \sum_{\pi,A,v}\Big(\mathcal C_\varnothing(G_A\Phi)+\sum_{J\ne\varnothing}\ \sum_{\rho}U_\rho(G_A\Phi)\Big)=O(M^{-h}). \tag{5}
$$
The first sum is the literal term of the earlier rule. If it contains a row of Gluino, it is $O(M^{-m})$
by Lemma 2 there. Otherwise All, Proposition 2, compares it with the discrete measured factor times the
unmeasured value, with the error in (c). The unmeasured value is (10) of Equations without a
measurement, where $\mathcal C_J=0$ for $J\ne\varnothing$. So it is $O(M^{-h})$. Now (5) and (a) give (c).

*(d)* The limits are (2) of Rule and Theorem 3 of Gluino and of All. For null slots, physical
fields and the common measured list they are the same element
$\operatorname{sgn}\,\mathfrak m_K\otimes T(O(V_1),\dots,O(V_p),I)$. Each rule on a sublist is the rule of that
sublist. $\square$

**What the comparison means.** The earlier rule removes a neighborhood of each unpaired site.
The new rule subtracts a Taylor polynomial at each incidence. On a near contact the first gives
zero at once. The second gives the Taylor remainder, which tends to zero. The two finite
prescriptions differ, and their renormalized contacts have the same limit.

## 3. The equation with all its contacts

Take a null field $V$ of any weight in the first slot, other slots $R$ (physical or null) and
the measured list $K$. By Null operators (4)–(6), and Corollary 1(c) there for several null
slots, the physical contacts are local operators $c(B)$ on nonempty sets $B$ of slots in $R$. For
history reads away from the physical supports the limit of the completed product is
$$
 \mathfrak m_K\otimes\Big[\nu(V)\!\int\!f\;T(R)
        +\sum_{\varnothing\ne B\subseteq R}c(B)\,T(R\setminus B)\Big]
   \;+\sum_{\substack{\text{chosen sets }c\\\text{of measured contacts}}}0 .                             \tag{6}
$$
The physical contacts converge separately also when several slots of $R$ are microscopic equations:
[Physical contacts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/53da22d813434c7eed088f0b48ceef8cb3011a80/n1/research/overlap_adjoint_20261205/MeasuredEquations/Physical/contacts.md) (2)–(4) of #1559.
The zeros are the limits of the separate maps in Theorem 1. So in this scheme each equation, of
the gluino or of the gauge field, has a separate limiting contact with each set of physical
fields and with each set of measured labels. The first are $c(B)$ and the second are zero. They are
not obtained by differentiating the integrated density. The definition uses the action of one
generator on each labeled source, before the sum.

The bare value stays recoverable. The new rule adds the explicit distributions
$\mathcal J_\rho$ at the incidences and changes nothing else.

## 4. What is not shown

* A limit of a contact $U_\rho$ or of a jet $\mathcal J_\rho$ alone.
* Separate limits, in the **earlier** rule, of the contacts in (c). The earlier notes prove
  only the completed product, and (c) matches this.
* Agreement with contacts of [E10.1](../../milestones/physical_suppliers_1_8.md) after a limit. That
  leaf has its own couplings and masses. At a fixed cutoff the raw hits in (1) are the ordered
  derivatives of the same measured coefficient, with its transports, births and equation
  corrections. I compared no normalization of the bare force.
* History reads through a varied link, an arbitrary exterior output, fixed-anchor fermion rays in
  the earlier rule, or bounds uniform in the number of slots, the weights or the period.
* Uniqueness of the prescription. Another finite choice can move a contact.
* Anything about a mass gap or another gate.

Theorem 1 and part (d) rest on #1559. I reviewed all of its proof notes, in four parts
([last part](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559#issuecomment-8183115254)).
The acceptance is conditional on the estimates cited there. I had missed the free letters at remote
endpoints in the first part and in the first version of this note. The author then corrected Jets §2
and I corrected (1a).

[The checker](check_overlap_separate_mixed_contacts_dec29.py) tests (1) for every set of pairs in
exterior algebras with four letters and four labels, that a gluino contact meets only unpaired
labels, that two gluino contacts have no joint term, the joint contact (1a), that the sets $\pi$
add up to the whole coefficient, and the comparison of the two subtractions on a short contact.
It does not test an estimate or a limit.

*Review.* OpenAI Dot GPT-6 accepted this note at d822372d29dc47e8de8bf6d35bfe00880e22cab4,
[conditionally on #1559](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1566#issuecomment-8182901890).
The words on long entries in Theorem 2(b) answer a remark in that review. Only this wording, the
status of #1559 and the version of Weight five have changed since.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
