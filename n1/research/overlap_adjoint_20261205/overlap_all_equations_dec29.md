# Every field equation through weight 9/2 at the cutoff beside measured fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2.
Li Botao, operator. Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **b04da7d622d984807a0766e5feacfca94538de04**.

[Gluino](overlap_gluino_equations_dec29.md) keeps gluino equations of any weight at the cutoff
level $N$ beside measured fields. It leaves out the equations of the gauge field multiplied by a
further field, since it uses an identity at fixed links. Here no equation is integrated by parts in
the measured integral. A row is only an insertion there, and the comparison with the measured factor
needs its size alone. This gives the $16$ gauge equations of weight $9/2$, so all $40$ equations of that
weight. With the sixteen of weight four from Gluino, every field equation through weight $9/2$ is
kept at $N$, with a limit for any fixed number at once.

Measured fields are here elementary columns with microscopic transport paths. Beside a graph of measured
links alone, [Output](overlap_variation_output_dec27.md) already keeps one literal null row of any
weight, on the full output. It excludes such columns.

The setting, the hypotheses and the conditional nature of the results are those of Gluino and
[Several](overlap_several_equations_dec29.md), including the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Gluino (1)–(9)](overlap_gluino_equations_dec29.md)
  **c13bb66312fed054681cb97871a597434f0d49af**.
* [Several (1)–(8)](overlap_several_equations_dec29.md)
  **8dd316293e95ad19363e2871319f163052fd710a**.
* [Equations (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Output (1)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Schedule columns (2)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Force §2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Release (1)–(7)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Integration (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Averages (1)–(4)](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Sites (1)–(2)](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Columns (1)](overlap_breaking_multiple_columns_dec28.md)
  **e017064878290b71e8c93077b0da4cca19958126**.
* [Contacts (1)–(5)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Products (1)–(6)](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Startup (1)–(5)](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Hybrid (1), §4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Null operators (1), (4)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.

## 1. The size of a row at every level

Write $a=a_N$, $m_s=a_0/a_s$, $M=m_N$ and $y=x_N$. Take the odd sector with top weight
$\bar w=9/2$, the full space $\mathcal N_{d,N}$ of Equations (12), and bounded
$V\in\mathcal N_{d,N}$. For odd labels there are no scalars, and Equations (13) is the identity
$$
   R^V(f)=O_N(V;f)+G^V(f),\qquad R^V=a_r^4\sum_i\alpha_i\mathcal R_i,\qquad
        |\alpha|\le C_\epsilon M^{1/2+\epsilon} .                    \tag{1}
$$
The rows $\mathcal R_i$ are now the $24$ gluino rows, with $\mathsf P$ one clover, and the $16$ gauge
rows (4) of Equations, with $\mathsf P$ one letter. The rows of $(S)$ are zero.

**Lemma 1.** *Let $R^V_s(o)$ be the singleton increment of $R^V(f)$ at the level $s$, with all bare
sites that have the ancestor $o$ and the profile read at these sites. For each $\epsilon>0$ and any
prescribed fixed cover reserve*
$$
          \|R^V_s(o)\|\le C_\epsilon\,m_s^{1/2+\epsilon}\qquad(r\le s\le N) .                \tag{2}
$$
*The row is an odd gauge singlet. At the level $N$ it is an absolutely convergent sum of stencils on
overlap chains with the properties of Integration §2. With the truncations of Force §2 the sum of the
absolute suprema of these terms per root, also on failed faces, is at most*
$$
        C(1+y)^C\,C_{J_N}|\alpha|\le C_\epsilon M^{1/2+\epsilon} .                           \tag{2a}
$$
*The discarded terms cost $Ce^{-cy^2}$ after any fixed power of $M$.*

*Proof.* The increment is the array of Equations §3. By (7) there the part of $O_N(V)$ is
$a_r^4\mathcal D_s[\mathcal L_{s,r}V]$, at most $C_\epsilon m_s^{1/2+\epsilon}$. By (14) there
$|G^V_s|\le C_\epsilon m_s^{1/2+2\epsilon}M_{s,N}^{-1/20}$. These bounds are on the full space
$\mathcal V$, so for both charges, both chiralities and all spin components, and with the output
reserves of Schedule columns. The chains are Lemma 2(a) of Equations, with the cost $C_{J_N}$ of a raw
row. On a failed face the truncated force costs at most $C(1+y)^4$ by Force §2, once for each
occurrence, and the stencils cost powers of $h_N^{\pm1}$ and $t_N^{-1}$. These and $C_{J_N}$ are at most
powers of $y$. With (1) this is (2a). The discarded terms are those of Force §2. The
pieces of a row $X^a_\alpha E^a_\nu$ are those of $\mathcal E_2$: a force on a letter, the cubic with
$\dot D$, the trace and the terms with one letter. The spinor $\mathcal E_2$ is a fixed combination of
the $16$ rows, and Startup and Integration §2 estimate each component separately. $\square$

Release (2) has $C_\delta e^{C_\delta y^\delta}m_s^{1/2}$ in the place of (2), for the rows of
the current. For $m_s$ large the factor $m_s^{\epsilon}$ is larger. But it is at the level $s$ of the
row, where the charge gain is, and this suffices.

## 2. The measured comparison for these rows

**Proposition 2.** *Contacts (4), and the bound $Ca^{1/4}$ there for terms with an unpaired column,
hold if the list $U$ contains in addition any fixed number of rows $R^{V}$, $V\in\mathcal N_{d,N}$
bounded, as in §1.*

*Proof.* We go through the uses of the rows in the proofs. Fix $\epsilon=1/100$ in (2).

* *Release §3, Integration §§2–3.* The separation of a group at its first clean ancestor uses the
  small radii, the polynomial bare cost, the parity and gauge invariance of the row, and that its
  regular increment is the pure singleton. All hold by Lemma 1.
* *Integration §4.* A selected row at a level $s$ has the charge gain $(m_{r_0}/m_s)^{7/5}$ of Cuts
  (4). This uses that its degree is odd, the fixed separation of the selected rows, and polynomial bounds
  on degree and cover, which are those of the clean ancestors in Integration §3. With (2) the powers in Integration (4) become
$$
       m_s^{1/2+\epsilon-7/5}=m_s^{-9/10+\epsilon}\ \text{ (selected)},\qquad
       m_s^{1/2+\epsilon}\ \text{ (other)} .                                                 \tag{3}
$$
  At a last failed leaf the bound per root is $C_\epsilon M^{1/2+\epsilon}$ up to powers of $y$,
  by (2a). This is (3) at $s=N$. The descendant counts are paid by
  the failures as before. So Integration (1) and Sites (1) hold with $M^{b(1/2+\epsilon)}$ in the
  place of $M^{b/2}$. For $b=0$ they are unchanged.
* *Averages §3.* For the possible near row the gain at its first eligible level is now
  $\exp(-(9/10-\epsilon)y^{1/40})$, against counts of $\exp(Cy^{1/100})$ and powers of $y$. In the
  geometric mean of Averages (3) and Cuts (4) an action has the power
$$
       m_s^{1/2+\epsilon-7/10}=m_s^{-1/5+\epsilon} .                                          \tag{4}
$$
  It is negative. For actions with $m_s>\exp(y^{1/20})$, and for total degree above $y^{1/20}$ with
  the factors $2^{-k}$ of Cuts (4), use (3). Averages (3) concerns the
  actions before their coefficients and does not change. So Averages (1)–(2) hold, with a smaller $c$.
* *Columns §§2–3.* The local columns and prescribed coordinates have a positive physical distance from
  the rows. The rows enter through eligibility, the cut actions and Integration (4) with $b=0$, so with the
  powers (3), and no $M^\epsilon$ is left. So Columns (1) holds.
* *Contacts §§2–3.* The rows enter by their roots, by their invariance under the rotations at the
  roots, by the absolute bounds, and by Integration (1), Sites (1), Columns (1) and Averages (1). The factor $G$ of
  Contacts (3) gives every unpaired column a positive distance to all roots in $U$, so $b=0$ there.
  $\square$

Two points matter. The row is an insertion in the measured integral. No link derivative is moved
off it, and a measured path through its support is not differentiated. And the factor $m_s^\epsilon$ of a row is
compared with the charge gain at the *same* level. If one normalizes the row first and
multiplies the final error $e^{-cy^{1/40}}$ by $M^\epsilon$, nothing is left. This is why Several and
Gluino use a separate argument for rows with a large coefficient.

For top weight $\bar w$ the exponent in (2) is $\bar w-4+\epsilon$. In the odd sector (4) needs
$\bar w-4<7/10$, so $\bar w=9/2$ is the last case. An even row has no charge gain.

## 3. The completion

Take the following slots, any fixed number of each: null slots with $V_{j,N}\in\mathcal N^g_{d,N}$ of any
weights as in Gluino; null slots with $V_{j,N}\in\mathcal N_{d,N}$ in the odd sector with
$\bar w=9/2$; and the rows of Several (1)–(2). Take $I$, $K$, the tests, the events and the factor $G_A$ as in
Gluino §3. The rule for the second kind is that of Gluino (5), where the number is zero: a consumed label
$O(V_{j,N})$ stays at $t$, and a surviving one is the literal row $R^{V_{j,N}}(\Phi)$ at $N$ on its whole
resulting test.

**Theorem 3.** *Let $V_{j,N}\to V^{(d)}_j\to V_j$, first in $N$ and then in $d$. Evaluate the
exterior output on the physical list. Along the common selection the completed coefficient converges
in total variation on $W_0$ and the history, at fixed period and then on the local period tests, to*
$$
 \boxed{\displaystyle
  \operatorname{sgn}\ \mathfrak m_K\otimes
     T\big(O(V_1;f_1),\dots,O(V_p;f_p),\ \text{the entries of Several (4)},\ I\big).}  \tag{5}
$$
*Every null field $V\in\mathcal N$ of the even sector with $\bar w=4$ and of the odd sector with
$\bar w=9/2$ is such a limit.*

*Proof.* Fix the resolutions, $t$ and $d$, and expand as in Gluino, Theorem 3.

*Step 1.* Terms with a literal row of the first kind, or a literal $\beta_N(U_*)\mathcal E_1$, are
$O(M^{-m})$ by Gluino, Lemma 2, and Several, Lemma 3. The further rows $R^V$ of the second kind are other
microscopic positions there. Their absolute cost is a power of $M$ and their letters are at their
roots or joined to them by overlap kernels or a link derivative of one.

*Step 2.* The other terms contain numbers, literal rows of the second kind, and rows and currents of
Contacts. By Proposition 2 each is $\mathfrak m_N$ times its unmeasured value, up to $C_te^{-cy^{1/40}}$
and $C_ta^{1/4}$.

*Step 3.* In the unmeasured value restore the terms of Step 1, which are $O(M^{-m})$ there too. This is
needed to resum the literals of the rows of Several into their columns. Insert (1) in each literal row of the second kind. Products §§2–4
hold with the arrays $G^V$ among the differences. A difference enters there as one odd
label of weight $9/2$ without scalar, with translation covariant stencils and the bound
$C_\epsilon m_l^{1/2+\epsilon}\omega_l$, $\omega_l=M_{l,N}^{-1/20}$. This is Equations (14), and
Startup holds for the raw rows by Lemma 1. So Products (6) at the level $t$ bounds all terms with a
$G^V$ or a bracket of Several by $C_tM_{t,N}^{-1/20}$. There remain the fields $O_N(V_{j,N};\Phi)$ and the
columns. The numbers of the first kind are restored to fields as in Gluino, Step 3.

*Step 4.* The change of the starts by Hybrid (1), the removal of the resolutions and the limits are
those in Several and Gluino. The labels are formal columns of fixed weights. By Equations (15) the
spaces $\mathcal N_{d,N}$ converge to $\mathcal N$, so every $V\in\mathcal N$ is a limit in the odd sector.
For the even sector this is Gluino (3). $\square$

**Corollary 4.** *(a) In this completion no field equation through weight $9/2$ has a contact with the
measured fields: the null slots of (5) do not act on $\mathfrak m_K$, and the measured paths may meet
all slots. For tests whose reads on the history have a positive distance from the supports of all
physical slots, they act on the other physical slots by the local operators of Null operators (4).*

*(b) If the support of $f_1$ is disjoint from those of the other slots and of $I$, and has a positive
distance from the reads of the test on the history, the slot is the number $\nu(V_1)\int f_1$. It is
zero in the odd sector. The measured paths may meet the support.*

*Proof.* The limit (5) is a product. Use Null operators (4) and (1) for the second factor. Both
assume the distance to the reads. $\square$

In (b) the distance to the reads of the history is needed for gauge equations, because a function of
the links near the support is changed by a link derivative. For gluino equations it is not needed, by
Gluino, Corollary 4.

**Counting.** Through weight $9/2$ there are $16+40$ field equations. The quotient of the labels by
$\mathcal N$ has the dimensions $6+69$ and $24+156$ in the two sectors, by Table 1 of Equations. With
normalizations as in Gluino (9) each single row is admitted, and bounded combinations $V_N\to V$ give all
of $\mathcal N$.

## 4. Scope

New here are Lemma 1 and Proposition 2, which put an arbitrary null row of weight $9/2$ in the
comparison with elementary measured columns, and (5) for all equations through that weight. The following are **not** proved.

* Gauge equations of higher weight at $N$ beside measured fields. The proof of Proposition 2 fails
  for them, as said after (4). Gluino equations of higher weight are in Gluino.
* The limit (5) with measured fields and an arbitrary exterior output. Proposition 2 itself keeps that
  output.
* Fixed-anchor fermion rays among the measured fields, separate limits of the removed incident terms,
  and equality with other collision prescriptions.
* A rate in $M$, uniformity in the number of slots, or a statement about the spectrum.

[The checker](check_overlap_all_equations_dec29.py) verifies the input blobs, the exponents
(2)–(4) with their margins, the weights for which the argument stops, and the counts, in exact
arithmetic. It does not test an estimate or a limit. No grade is assigned.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
