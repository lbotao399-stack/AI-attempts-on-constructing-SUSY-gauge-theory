# Several calibrated equation rows in one completed product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, with E07.2 and E08.2.
Li Botao, operator. Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **e62d6a357b33d797ed6e91c0b284dbad5bb42545**.

[Calibration](overlap_completed_calibration_dec28.md) completes one
microscopic equation in each of two independent directions,
$\beta_N(U_*)\mathcal E_1$ and $R_N$, beside measured positions. It states
that it does not insert two equations at once.
[Limits](overlap_breaking_multiple_limits_dec28.md) completes any fixed
number of rows at once, but in the units of $Z_N\mathcal E_1$, where the
gluino slot tends to zero. [Single](overlap_equation_products_dec28.md) has one
calibrated row beside any physical list, on the full exterior output and with
measured fields at fixed positive widths. This note completes any fixed number of slots,
each carrying either independent direction or a breaking part, with the
nonzero limit $O(U_*;f)$ in every calibrated slot.

The setting is that of the two notes: the fitted massless SU(2) adjoint
Majorana half-overlap, periodic links, four antiperiodic spin axes, fixed
collar and orientation, zero angle, trivial imposed center, positive
exponent, all saturation strata, one original signed vacuum division, the
increasing schedule with its almost-every-coupling and zero-energy
selections, and the cutoff limit at fixed selected period before the
period limit. All hypotheses of the cited estimates are kept, including the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**. The results are
conditional on them. No estimate here is uniform in the number of slots.

* [Expansion (1)–(5)](overlap_breaking_multiple_rows_dec28.md)
  **48920715959bb98c7ecb04967ebad418c799a75e**.
* [Products (1)–(6)](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Integration §§1–2](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Contacts (1)–(4)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Limits (1)–(7)](overlap_breaking_multiple_limits_dec28.md)
  **e76167f22358c31f20e99b2385e8594835aa8db6**.
* [Calibration (1)–(11)](overlap_completed_calibration_dec28.md)
  **c6cecfe8646bb7ec0c93585b7b1e3e3b778b9154**.
* [Near (1)–(5), (8)](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Deletion (1)](overlap_retained_deletion_dec28.md)
  **7ca6b569683ff28e9a5744b371f5eec95c9c5f27**.
* [DD §§2–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Scalar (1)–(5)](overlap_equation_scalar_dec28.md)
  **79e6063d5b4a42716f1f194a244271719432d972**.
* [Single (1)–(11)](overlap_equation_products_dec28.md)
  **c4b120b2973f67b1abafc546cf7f96de0f134bde**.
* [Decay (1)](overlap_deletion_scalar_dec28.md)
  **6e605e09e924e816c5b2839b5e166a61bc95f332**.
* [Rank (3)–(7)](overlap_gluino_rank_dec27.md)
  **76b427dfbee7982027d47cee8a6b7d04c1da9512**.
* [Projection (2)–(7)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Prescription §§1–4](overlap_original_current_prescription_dec27.md)
  **ead8c229f462735691838a261f357c34e3747886**.
* [Batches §1](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Events §§1, 4](overlap_original_current_events_dec27.md)
  **066f39f36f9cdcb43d754ad9b3caa4b87225b948**.
* [Hybrid (1), §4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [PhysicalWard §§1–3](overlap_original_current_ward_dec27.md)
  **5ebe06f7204ec638758fd011d6a364b08e2ecc68**.

## 1. Rows, columns and brackets

Write $a=a_N$, $M=a_0/a$, $M_{t,N}=a_t/a_N$ and $y=x_N$. Fix the detector
of Rank once for each output chirality. Use $\beta_N(U_*),\lambda_N(U_*)$
and $R_N=q_NZ_N\mathcal E_2-Z_N\mathcal E_1$ of Calibration (1), and the
projection $V_N$ of $U_*$. Let $J_N,J_N^\sharp,J_N^\flat$ be the currents of
Expansion §2 and $P_k$ the projected current for part $k$, with its profile
difference stripped off. Let $\partial^c$ be the positive central physical
difference. The seven brackets of Expansion (1) are
$$
 B_0=a_r^4(\alpha_1\mathcal E_1+\alpha_2\mathcal E_2)-O(V_N),\qquad
 B_k=Z_N\Delta_N^k+Z_N(b_k^{(+)}-e_N^k\mathcal E_2^{(+)}),\quad 1\le k\le6 .
$$

Every row in this note is a combination, with coefficients bounded at each
large fixed period, of the eight **generators** in the first column:
$$
 \begin{array}{l|l|l}
 \text{generator on }f&\text{column}&\text{generator}-\text{column}\\ \hline
 \beta_N(U_*)\mathcal E_1&O(V_N;f)-\lambda_N(U_*)J_N(\partial^cf)
      &B_0+\lambda_N(U_*)\sum_{k=1}^6B_k\\
 R_N&J_N(\partial^cf)&-\sum_{k=1}^6B_k\\
 Z_N(b_k-e_N^k\mathcal E_2)&P_k(\partial^cf)&B_k .
 \end{array}                                                       \tag{1}
$$
The first line follows from Expansion (3) by solving its second equation
for $\beta_N(U_*)\mathcal E_1$ and inserting its first. The other two lines
are its first and last equations. The remaining rows are
$$
 \begin{aligned}
 Z_N\mathcal E_1&=\frac{Z_N}{\beta_N(U_*)}\,\beta_N(U_*)\mathcal E_1,\qquad
 Z_N\mathcal E_2=q_N^{-1}(R_N+Z_N\mathcal E_1),\\
 Z_Nb_k&=Z_N(b_k-e_N^k\mathcal E_2)+e_N^k\,Z_N\mathcal E_2 .
 \end{aligned}                                                      \tag{2}
$$
By Expansion (5), $\lambda_N(U_*)$, $Z_N/\beta_N(U_*)$, $q_N^{\pm1}$ and
$e_N^k$ are bounded. The inverse ratio obeys only
$|\beta_N(U_*)|/Z_N\le C_\epsilon M^\epsilon$, by Scalar (2). It never
multiplies an error term below, except in §3 where the error is smaller
than every power of $a$.

Extend the columns linearly by (2). They respect the summation by parts
relation: the columns of $\sum_kZ_Nb_k-Z_N(\mathcal E_1-\mathcal E_2)$ add up
to $r_NJ_N^\sharp(\partial^cf)$, which is Expansion (4). To see this use
$\sum_kP_k=(r_N-1)J_N^\sharp-J_N^\flat$ and $\sum_ke_N^k=q_N-1$. The part of
the column of $Z_N\mathcal E_1$ cancels.

In $p$ slots there are $2^p$ products of the two directions
$\beta_N(U_*)\mathcal E_1,R_N$. Their matrix in the products of
$Z_N\mathcal E_1,Z_N\mathcal E_2$ is a $p$-fold tensor power, with
determinant $(\beta_N(U_*)q_N/Z_N)^{p2^{p-1}}\ne0$ beyond the thresholds of
Scalar.

## 2. Without measured positions

Take any fixed ordered list of rows $R_1,\dots,R_p$ from (1)–(2), in either
chirality, and any physical polynomial list $I$ of Products. Coincidences are
allowed. Complete the list by Products §§2–4, applied multilinearly to the
columns and brackets of (1).

**Proposition 1.** At fixed output level $s$ and period $d$, with the whole
exterior output and history retained,
$$
 \boxed{\displaystyle
 \big\|\mathcal H_{s,N}(R_1,\dots,R_p,I)
   -\mathcal H_{s,N}(\mathrm{col}\,R_1,\dots,\mathrm{col}\,R_p,I)\big\|_\infty
        \le C_{s,d,I}\,M_{s,N}^{-1/20}.}                            \tag{3}
$$
Hence the completed coefficients converge in total variation at fixed $s,d$,
and then on the local reads in the period limit. In all slots at once the
limiting substitutions into the physical product $T$ are
$$
 \begin{array}{c|c@{\qquad}c|c}
 \beta_N(U_*)\mathcal E_1&O(U_*;f)&Z_N\mathcal E_1&0\\
 R_N&J(\partial f)&Z_N\mathcal E_2&J(\partial f)\\
 Z_Nb_k&-\ell^kJ^\flat(\partial f)&
 Z_N(\mathcal E_1-\mathcal E_2)&-J(\partial f).
 \end{array}                                                        \tag{4}
$$

*Proof.* Expand the product of the rows in columns and brackets. The term
without brackets is the product of the columns. Every other term contains a
bracket and is bounded by Products (6). That bound is proved for lists of
brackets and physical singletons and its coefficients here are bounded, so
(3) follows. No factor $\beta_N(U_*)/Z_N$ has been introduced: the row
$\beta_N(U_*)\mathcal E_1$ is expanded directly by (1). The columns are
physical fields with bounded coefficients. By Products §5 their completed
products converge. At fixed $d$ the vector $V_N$ and scalar
$\lambda_N(U_*)$ have limits $V^{(d)},\lambda^{(d)}$, and the calibrated slot
is $O(V^{(d)};f)-\lambda^{(d)}J(\partial f)$. As $d$ increases these tend to
$U_*$ and $0$ by Expansion (5). The limits in the other lines are those of
Products (1), since $Z_N/\beta_N(U_*)\to0$ by Decay (1). $\square$

For rows with disjoint supports, away from $I$, the completion is the literal
ordered product for large $N$, by the end of Products §4.

By multilinearity the completed product with $j$ slots $Z_N\mathcal E_1$ is
$(Z_N/\beta_N(U_*))^j$ times the one with $\beta_N(U_*)\mathcal E_1$ there.
Products §5 bounds it by $C_\epsilon y^{-j/6+j\epsilon}$. Proposition 1 gives
the limit of the quotient by $(Z_N/\beta_N(U_*))^j$, namely the product with
$O(U_*)$ in those $j$ slots.

## 3. Deleting one equation beside several others

The measured case needs one more estimate. At fixed links use the notation of
Near (1)–(2): $\xi,\eta,\zeta$ are the odd sources of the equations, ordinary
fields and output, $F$ the equation rows before the half-overlap $D$, $C$ the
charge matrix, $r=\sqrt a\,V^T\eta$ and $z=B_t^T\zeta$. Let $D^Tu$ be the
column of one distinguished $Z_N\mathcal E_1$, with its odd source in $u$, and
$\theta'$ the sum of the columns of all **other** physical letters. These
include the polarized letters of gauge equations and breaking parts, and
$D^Tu'$ for each further gluino equation. Physical letters are centered among
themselves and with the output. The factor in Near (2) is
$$
 E(\theta)=\exp\{\theta^TC^{-1}(F^T\xi+r)+\xi^TFC^{-1}z+r^TC^{-1}z\}\,
                 \Phi(\Psi;\theta+r+z),\qquad \theta=D^Tu+\theta' .
$$

**Lemma 2.** The part of $E(D^Tu+\theta')$ linear in $u$ is
$$
 \boxed{\displaystyle
 \big(u^TC^{-1}r+u^TDC^{-1}F^T\xi+u^T(1-D)C^{-1}(\theta'+z)\big)\,E(\theta').}
                                                                    \tag{5}
$$
The contact with another gluino equation is
$u^T(1-D)C^{-1}D^Tu'=u^TD(1-D)C^{-1}u'$, with a skew kernel. This is a
polynomial identity at every rank of $D$, including a vanishing vacuum
coefficient.

*Proof.* Deletion (1) is the case $\theta'=0$. Its proof takes the word
$\Phi(\Psi;D^Tu+w)$ for an arbitrary odd column $w$ and gives
$u^T(1-D)C^{-1}w\,\Phi(\Psi;w)$. Use $w=\theta'+r+z$. The direct exponent
gives $u^TDC^{-1}(F^T\xi+r)$, and the two terms in $r$ add up to
$u^TC^{-1}r$. There is no direct term with $\theta'$ or $z$ because these
pairs were centered. Finally $CD$ and $C$ are skew, so $D^TC=CD$ and
$C^{-1}D^T=DC^{-1}$. $\square$

In (5) the source $u$ stands to the left of $E(\theta')$. Extracting a letter
in $\theta'$ or $z$ gives the alternating sign of its position. The identity
may be repeated for further gluino equations.

**Lemma 3.** Take a term of the completion in §4 at fixed resolutions, with
fixed $t,d$. Let its microscopic positions at $N$ carry literal rows of (1)–(2)
and literal clover currents of Contacts §1, with any bounded components, of
either chirality, with or without a central difference on the test. The finer
replacements of Prescription §2 produce such currents from $I$. Suppose at least
one position is a literal $\beta_N(U_*)\mathcal E_1$. Assume positive physical gaps between these
positions, and from them to all remaining physical arguments and to every
unpaired elementary site, as enforced by (6) below. Evaluate the exterior
output on the physical list after its retained operations, keeping $W$ and the
whole history $A$. Then for every $m>0$ the measured coefficient, and also the
unmeasured one, has total variation at most $C_mM^{-m}$.

*Proof.* Distinguish one literal calibrated row and apply (5).

1. The matrix $C^{-1}$ is diagonal in the site. The factor (6) vanishes
   when an unpaired site is near the root of the row. So $u^TC^{-1}r=0$.
2. In $u^TDC^{-1}F^T\xi$ the kernel of $D$ connects the root to an unpaired
   equation site at a distance at least $\delta/a$ in lattice units.
3. In $u^T(1-D)C^{-1}\theta'$ the deleted letter belongs to another
   microscopic row or current, rooted at physical distance at least $\delta$.
   Its letters are at that root up to a fixed stencil or are joined to it by a
   chain of overlap kernels or by their link derivative. The product of the
   two kernels decays exponentially in $\delta/a$, by DD §3. This covers the
   mutual kernel $D(1-D)C^{-1}$ and the freely summed letters of the
   gauge cubic.
4. In $u^T(1-D)C^{-1}z$ the deleted letter is one surviving retained slot. At
   fixed $t$, taken late enough for the gap, all slots read by the physical
   list keep the buffers of DD §2. This is the last case of Calibration §3.

So every nonzero term carries a factor $Ce^{-c\delta/a}$. After it is
extracted, expand everything else absolutely. Further gluino rows are not expanded
by (5) again. The remaining word has one fewer
gluino equation and at most one further letter deleted. Integration §2 gives a
bound by a fixed power of $M$ for the centered rows with their forces, failed
faces and overlap chains, using one gauge weight per face. Its use after a
bounded number of deletions is the one made in Contacts §2. All site sums,
widths, scalar records, noises and output columns cost a further fixed power,
as in Calibration §3. The other calibrated literals contribute at most
$(CM^\epsilon)^{p}$ by Scalar (2). Thus the total is at most
$CM^{C}e^{-c\delta M/a_0}$. Without measured positions omit items 1 and 2.
$\square$

The restriction to a physical evaluation is needed in item 4. A free exterior
test could place a letter at the row. The detector of Rank does this, so
Lemma 3 does not contradict its nonzero reading.

## 4. With measured positions

Use the physical list $I$, measured list, graph $W$ and history $A$ of
Contacts §1 and Limits §1. In particular elementary paths are grid paths, and
fixed-anchor fermion rays are excluded. By (2) it is enough to define the
completion when each slot carries a generator, and to extend it linearly.

**The rule.** A slot carrying $R_N$ or $Z_N(b_k-e_N^k\mathcal E_2)$ is treated
exactly as in Limits (4), with right column $J_N$ or $P_k$. For a slot carrying
$\beta_N(U_*)\mathcal E_1$ take the sum of two labels.

* The **current label** is $-\lambda_N(U_*)J_N$ on the central difference
  $\partial^c$ of the input test. If it is consumed in a field or number, the
  result stays at $t$. If it survives, $-\lambda_N(U_*)J_N$ acts at $N$ on the
  resulting test.
* The **field label** is $O(V_N)$, of weight $9/2$, on the input test. If it is
  consumed, the result stays at $t$. If it survives, place at $N$ the literal
  combination $\beta_N(U_*)\mathcal E_1(\Phi)+\lambda_N(U_*)J_N(\partial^c\Phi)$
  on its **whole resulting test** $\Phi$.

The space of $V_N$ contains coordinates that act on the derivative of the
profile. For them keep the convention of Single §4. In a consumed label this
derivative acts inside the earlier family $F^-$ of Batches §1, so after the
multiplier of the later event, with weight $7/2+1$. In a surviving label it acts
on $\Phi$. This differs from the current label, whose difference is taken on the
input test, before every event.

All labels go through one common sequence of physical operations:
Prescription §2 with the initial product changes and one event for every pair
of positions, including pairs of rows. In every term multiply the resulting
test, before the last central differences, by
$$
 G_A=\prod_{i}\ \prod_{v\in A}\big(1-\eta_E((av-x_i)/a_q)\big),      \tag{6}
$$
where $i$ runs over the final microscopic positions and $v$ over the sites of
the unpaired elementary columns, as in Contacts (3). Scalar pairs of elementary
fields are unchanged. For one slot this is the rule of Calibration §4, with
pair events in place of its single batch.

**Lemma 4.** (a) If a slot meets no selected close factor, physical block,
unpaired site or conversion, the sum over its labels is its literal row, on
the restricted prescription for the rest. (b) In every slot the completions of
$\sum_kZ_Nb_k$ and $Z_N(\mathcal E_1-\mathcal E_2)$ differ exactly by the
current label $r_NJ_N^\sharp$ on $\partial^c$ of the input test.

*Proof.* (a) All other operations commute with $\partial^c$ in that slot. For a
calibrated slot with resulting test $\Phi$ the two labels give
$$
 \beta_N\mathcal E_1(\Phi)+\lambda_NJ_N(\partial^c\Phi)-\lambda_NJ_N(\partial^c\Phi)
    =\beta_N\mathcal E_1(\Phi).
$$
For the other generators this is Limits §3. The coefficients on the rest are
those of the list without the slot, by the restriction property of Batches §1
and Near (4)–(5). (b) By (2) and $\sum_ke_N^k=q_N-1$ the difference of the
two rows is $\sum_kZ_N(b_k-e_N^k\mathcal E_2)+R_N$. It contains no calibrated
generator. Its right column is $\sum_kP_k+J_N=r_NJ_N^\sharp$. By Expansion (4)
the literal difference on any resulting test $\Phi$ is
$r_NJ_N^\sharp(\partial^c\Phi)$, so its residual in Limits (4) vanishes and only
the current label is left. $\square$

By (a) every change of the original product is supported on an incidence, with
the radii and tails of Limits §3. As there, this does not give separate limits
for the removed contacts.

**Theorem 5.** Take any fixed number of slots with rows from (1)–(2), in either
chirality, any physical list $I$, and any measured list $K$ as above, with
smooth compact joint tests that may meet all diagonals. Evaluate the exterior
output on the physical list. Along the common selection of Prescription §4 the
completed coefficient converges in total variation on the fixed measured graph
$W_0$ and the history, at fixed period and then on the local period tests, to
$$
 \boxed{\displaystyle
   \operatorname{sgn}\ \mathfrak m_K\otimes
            T(\text{the entries of (4) in all slots at once},\,I).}  \tag{7}
$$
Here $\mathfrak m_K$ is the measured coefficient of Limits and sgn restores the
requested order. In particular
$$
 \begin{aligned}
 &\big(\beta_N(U_*)\mathcal E_1(f_1),\,\beta_N(U_*)\mathcal E_1(f_2),\,I\big)
   \longrightarrow \mathfrak m_K\otimes T\big(O(U_*;f_1),O(U_*;f_2),I\big),\\
 &\big(\beta_N(U_*)\mathcal E_1(f_1),\,R_N(f_2),\,I\big)
   \longrightarrow \mathfrak m_K\otimes T\big(O(U_*;f_1),J(\partial f_2),I\big).
 \end{aligned}
$$

*Proof.* Fix the event levels, the finer replacement levels, $t$ and $d$. There
are finitely many terms. By Events §4 the final positions of each term are
separated, and (6) separates the microscopic ones from every unpaired site. The
central differences preserve half of these gaps.

*Step 1: measured to unmeasured.* In a given term expand the surviving slots in
literal rows and currents at $N$. Let $\mathfrak m_N$ be the discrete measured
factor of Contacts (4). If no literal $\beta_N(U_*)\mathcal E_1$ is present, all
coefficients are bounded, and Contacts (4) compares the term with
$\mathfrak m_N$ times its unmeasured value at cost $C_te^{-cy^{1/40}}$. Terms
with an unpaired column cost $C_ta^{1/4}$. If a literal
$\beta_N(U_*)\mathcal E_1$ is present, Lemma 3 bounds the measured value and the
unmeasured value separately by $C_{m,t}M^{-m}$, and $\mathfrak m_N$ is bounded in
variation by Limits §4. So the same comparison holds. Contacts (4) alone would
not suffice here, since $M^\epsilon e^{-cy^{1/40}}$ is unbounded when $y$ is
linear in $\log M$.

*Step 2: brackets.* Resum the literals in the unmeasured value. At positive gaps
they equal their completions by Products §4. By (1) a surviving field label is
$O(V_N;\Phi)$ plus brackets, and a residual of another generator consists of
brackets. By (3) at level $t$ all brackets cost $C_tM_{t,N}^{-1/20}$. There remain
the physical singletons $O(V_N;\Phi)$ and the currents at $N$. The retained
operations and the integration down to a fixed level $s$ cost $C_t$, by
Hybrid §4.

*Step 3: one start.* The surviving slots now start at $N$ and the consumed ones
at $t$, in separated groups. Hybrid (1) replaces the retained starts by $N$ at
cost $CM_{s,t-1}^{-1/20}$, with $C$ independent of $t,N$. The result is the
operation of Prescription on the physical list with the **columns** of (1) in the
slots, times $\mathfrak m_N$. In total the error at fixed resolutions is
$$
 C_t\big(e^{-cy^{1/40}}+M_{t,N}^{-1/20}+a^{1/4}\big)+C\,M_{s,t-1}^{-1/20}. \tag{8}
$$

*Step 4: removal.* The field label has fixed weight $9/2$ and coefficients in a
fixed finite-dimensional space, so with the derivative convention of §4, Batches §1, Events §4 and
Prescription §§2–4 apply to it as to the other higher fields. This is the use
already made for one row in Single §4 and Calibration §4. Pass from $\mathfrak m_N$ to $W_0$ and from
$\partial^c$ to $\partial$ as in Limits §4. Let $N\to\infty$ with $t$ increasing
slowly, then remove the replacements and events from the inside by Prescription
(5)–(6). At fixed $d$ the calibrated slots give
$O(V^{(d)};f)-\lambda^{(d)}J(\partial f)$ and the others the entries of (4). Now
let $d$ increase on the local tests. $V^{(d)}\to U_*$, $\lambda^{(d)}\to0$ and the
products are bounded on fixed bases. This is (7) for generators. For the other
rows use (2) with $Z_N/\beta_N(U_*)\to0$, $q_N\to1$ and $e_N^k\to0$. $\square$

The rule in Limits assigns the column $0$ to $Z_N\mathcal E_1$ and $J_N/q_N$ to
$Z_N\mathcal E_2$. The rule here gives a different finite completion of these
rows. By Limits §4 and (7) the two have the same limits.

## 5. A consequence and a consistency check

**Corollary 6.** In (7), suppose the support of $f_1$ in a calibrated slot is
disjoint from those of all other slots and of $I$. Then at every large fixed
period $d$, with the other slots at the same $d$, so that another calibrated one
reads $O(V^{(d)};f)-\lambda^{(d)}J(\partial f)$ and not yet its limit in (4),
$$
 T\big(O(V^{(d)};f_1),\,\cdots\big)=\lambda^{(d)}\,T\big(J(\partial f_1),\,\cdots\big),
$$
and in the period limit $T(O(U_*;f_1),\cdots)=0$.

*Proof.* Use §4 without measured labels, at fixed $d$. For late event levels the
first slot meets no close factor or block, so by Lemma 4(a) it carries the literal
row $\beta_N(U_*)\mathcal E_1(f_1)$ in every term. The other final positions are
separated from it and from each other. Lemma 3 therefore bounds each of the
finitely many terms at fixed resolutions by $C_mM^{-m}$, and its cutoff limit is
zero. Removing the resolutions as in Step 4 gives the difference of the two sides,
which is therefore zero. Finally $\lambda^{(d)}\to0$ with bounded products.
$\square$

So on physical tests the calibrated slot acts as an equation of motion. Its
products live on incidences with other positions, in each calibrated slot
separately. It is not zero as an insertion: by Rank its reading with the
retained detector is $m_A(U_*)\ne0$.

## 6. Scope

What is new here is Lemma 2 beside other equations, Lemma 3, the rule of §4 for
several calibrated slots and the limits (4), (7) with several nonzero entries
$O(U_*)$. The analytic bounds are those of the cited notes. The following are
**not** proved.

* Theorem 5 is on physical evaluations. With measured positions **and** an
  arbitrary exterior output, one calibrated slot beside any physical list was
  already covered by Single (1)–(2), for measured fields at fixed positive
  widths. Several calibrated slots there remain open. Proposition 1 keeps the
  full output for several slots, without measured positions.
* Fixed-anchor fermion rays among the measured fields, separate limits of the
  removed contacts, and equality with other collision prescriptions.
* A lower bound or independence statement for products of several calibrated
  slots. Rank concerns one slot.
* Equations other than the spinor singlets $\mathcal E_1,\mathcal E_2$ and the six
  breaking parts, in particular open colour or higher weight.
* Uniformity in the number of slots, and any statement about the spectrum.

[The checker](check_overlap_several_equations_dec29.py) uses exact rational
arithmetic. It tests the identities (1)–(2), their column sum and the tensor
determinant. In a finite model with up to three slots it tests the rule of §4 for
calibrated and other generators, with close pairs of rows, close spectators and
the derivative convention, and Lemma 4. It tests (5) on pairs of the occupied
blocks of Words. Most of these values are zero on both sides, in particular for a
vanishing vacuum coefficient; the program counts the nonzero ones separately. No estimate or
limit is tested. No grade is assigned.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
