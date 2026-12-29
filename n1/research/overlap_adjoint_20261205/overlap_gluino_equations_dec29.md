# Microscopic gluino equations of every weight beside measured fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2.
Li Botao, operator. Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **b04da7d622d984807a0766e5feacfca94538de04**.

[Equations](overlap_schedule_field_equations_dec26.md) constructs a renormalized lattice
equation for every null field and gives its contacts with local fields.
[Output](overlap_variation_output_dec27.md) keeps the literal row of one null field at the cutoff
level $N$ beside any coincident physical list, with the full exterior output, the history and a graph of
measured **links**, and [Incidence](overlap_variation_incidence_dec27.md) gives its contacts with that
output. Neither admits measured **fields**, that is elementary columns with microscopic
transport paths, as Output says at its end. Beside these, [Several](overlap_several_equations_dec29.md)
keeps rows at $N$ for the two spinor singlets of weight $9/2$. For the other equations a null field was
used there only after the cutoff limit (Equations §3) or as a label at a retained start
(Prescription (1)).

Here any fixed number of **gluino** equations of any weights, multiplied by any local
polynomial with open color, are kept at $N$ beside measured fields, with joint tests that may
meet all diagonals and the measured paths. This includes all sixteen equations of weight four
and $24$ of the $40$ of weight $9/2$. In even weight four it gives a row at $N$, with its mean value,
for *every* null field. Equations of the gauge field with an additional polynomial are not covered beside
measured fields (§5).

The setting and all hypotheses are those of Several: the fitted massless SU(2) adjoint
Majorana half-overlap, periodic links, four antiperiodic spin axes, zero angle, trivial
imposed center, all saturation strata, one original signed vacuum division, the increasing
schedule with its selections, and the cutoff limit at fixed selected period before the
period limit. The results are conditional on the cited notes and on the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**. No estimate is uniform in the number
of slots.

* [Equations (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Several (1)–(8)](overlap_several_equations_dec29.md)
  **8dd316293e95ad19363e2871319f163052fd710a**.
* [Null operators (1), (4)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Output (1), §2](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Incidence (3)–(4)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Products §§1–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Contacts (1)–(4)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Integration §2](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [DD §§2–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Batches §1](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Events §§1, 4](overlap_original_current_events_dec27.md)
  **066f39f36f9cdcb43d754ad9b3caa4b87225b948**.
* [Prescription §§1–4](overlap_original_current_prescription_dec27.md)
  **ead8c229f462735691838a261f357c34e3747886**.
* [Hybrid (1), §4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.

## 1. The rows

Write $a=a_N$, $M=a_0/a$ and $y=x_N$. Fix a parity and a top weight $\bar w\ge4$ in it, with
the space $\mathcal V$ of Equations §1. Let $\mathcal N^{0,g}\subset\mathcal N^0$ be the span of
the elements $(S)$ and $(E_1)$ of Equations (1): summation by parts and gluino equations. Take
a basis of $\mathcal N^0$ in Lemma 3 there that begins with a basis of $\mathcal N^{0,g}$. Let
$\mathcal N^g_{d,N}\subset\mathcal N_{d,N}$ be the span of the vectors
$\mathcal L_{N,r}^{-1}\mathsf w_i$ of these first rows. For $V\in\mathcal N^g_{d,N}$, Equations
(13) and (14b) give
$$
 \begin{aligned}
  O_N(V;f)&=R^V(f)+\mathsf n_N(V;f)-g^V(f),\qquad
       R^V=a_r^4\sum_i\alpha_i\mathcal R_i,\qquad |\alpha|\le C_\epsilon M^{\bar w-4+\epsilon}|V| ,\\
  \mathsf n_N(V;f)&=\omega_{d,N}(O_N(V;f)) .
 \end{aligned}                                                      \tag{1}
$$
The error $g^V$ is $G^V(f)^{\rm ren}$ up to a number of size $O(a^{1/20})$. The number
$\mathsf n_N$ is zero for odd $V$. The rows $\mathcal R_3$ of $(S)$ vanish identically. So
$R^V$ is a combination of the rows of Equations (2) only,
$$
   \mathcal R_1(o)=h^{-k}t_N^{-n}\,2\Big[(\partial^\alpha DX)^a_\beta\,\mathsf P^a
        -\sum_{j\in\mathsf P}[\partial^\alpha(1-D)C^{-1}]^a_{\beta j}\,\partial_j\mathsf P^a\Big] , \tag{2}
$$
with a stencil $\mathsf P$ of $n$ clovers and $k-1$ letters near $o$ and coefficients that are
at most a fixed power of $M$. We call $R^V(f)$ the **literal row** of $V$.

If the rows have linear relations, $\mathcal N^g_{d,N}$ can depend on the basis at a finite $N$, and
for $\bar w\ge5$ we do not show that its limit is independent of the choice. Different slots below may
use different $\bar w$ and bases. For $\bar w=4$ and $9/2$ the counts below show that there are no relations.

By compactness of the Grassmannian take one more diagonal subsequence, on which the spaces
$\mathcal N^g_{d,N}$ converge, first in $N$ and then in $d$, to a space
$\mathcal N^g\subset\mathcal N$ of the dimension of $\mathcal N^{0,g}$. The inclusion is Equations
Theorem 1.

**Weight four.** In the even sector with $\bar w=4$ a polynomial $P^a$ in (1) of Equations has
weight at least $3/2$, and the gauge equation has weight $3$. So there is no element $(E_2)$, and
$\mathcal N^{0,g}=\mathcal N^0$. The gluino equations there are the sixteen
$X^a_\alpha(\gamma_\mu\partial_\mu X^a)_\beta$, as noted at the end of Incidence. With the $24$ elements $(S)$ of the six bilinears
they are a basis: by Table 1 of Equations $\dim\mathcal N^0=5\cdot6+85-(6+69)=40$. Hence
$$
      \mathcal N^g=\mathcal N\qquad(\bar w=4,\ \text{even}).          \tag{3}
$$
In weight $9/2$ the $40$ equations are $24$ of gluino type, $F^a$ times the gluino equation, and
$16$ of gauge type, $X^a$ times the gauge equation. The dimension there is $4\cdot24+40=136$.

## 2. Deleting a row beside the measured fields

Use the notation of Several §3 at fixed links, with $D^Tu$ replaced by the column of the letter
$(\partial^\alpha DX)$ of a row (2) and its odd source $u$. Let $\theta_{\mathsf P}$ be the sum of
the sources of the letters in the stencil $\mathsf P$ of this row, and $\theta'$ the sum for all
other physical letters.

**Lemma 1.** *The part linear in $u$ of the generating factor of the row (2), with its
subtraction, is*
$$
 \boxed{\displaystyle
  \big(u^TC^{-1}r+u^TDC^{-1}F^T\xi+u^T(1-D)C^{-1}(\theta'+z)\big)\,
         E(\theta_{\mathsf P}+\theta').}                             \tag{4}
$$
*It is a polynomial identity at every rank of $D$, for any links.*

*Proof.* Several, Lemma 2, for the column $\theta_{\mathsf P}+\theta'$ gives (4) and in addition
$u^T(1-D)C^{-1}\theta_{\mathsf P}\,E(\theta_{\mathsf P}+\theta')$. The letter $u$ stands directly to
the left of $\mathsf P$. So this last term is the sum over $j\in\mathsf P$ of the kernel
$(1-D)C^{-1}$ times the left derivative $\partial_j$ of the stencil, which is the subtraction in
(2). The clovers and the differences $\partial^\alpha$ are even coefficients at fixed links.
$\square$

For several rows apply (4) to one after the other. The letters of another row's stencil and its
equation letter are in $\theta'$. So the contacts inside each row are absent and those between
two rows remain.

**No link is varied.** Unlike the gauge row (4) of Equations, (4) here is an identity at fixed
links. The tests on the measured links $W$ and on the history, the measured paths, the
collar and the conditional draws are functions of the links and draws and are not differentiated.
They may meet the support of the row. Only the odd columns of the measured fields enter.

**Lemma 2.** *Take the setting of Several, Lemma 3: a term at fixed resolutions, $t$ and $d$, with
positive physical gaps between the microscopic positions, and from them to the remaining physical
arguments and to every unpaired elementary site. The microscopic positions carry literal rows of
Several (1)–(2), literal clover currents, local fields of Products started at $N$, and literal rows
$R^{V}$, $V\in\mathcal N^g_{d,N}$ bounded, of any fixed weights. Suppose there is at least one $R^V$. Evaluate the exterior output on the
physical list, keeping $W$ and the whole history. Then for each $m>0$ the measured and the
unmeasured coefficients have total variation at most $C_mM^{-m}$.*

*Proof.* Distinguish one $R^V$ and apply (4) to each of its rows. The four terms are those in the
proof of Several, Lemma 3.

1. $C^{-1}$ is diagonal in the sites, and the letters $u$ are at a fixed stencil at the root. So
   $u^TC^{-1}r=0$ when the unpaired sites are away from the root.
2. In $u^TDC^{-1}F^T\xi$ the kernel of $D$ joins the root to an unpaired site at a distance at
   least $c/a$ in lattice units.
3. In $u^T(1-D)C^{-1}\theta'$ the deleted letter is at another microscopic root, up to a fixed
   stencil, or joined to it by overlap kernels or their link derivative. This includes the
   letters of further rows $R^{V'}$ and of local fields.
4. In $u^T(1-D)C^{-1}z$ it is a retained slot read by the physical list, with the buffers of DD §2.

So each nonzero term has a factor $Ce^{-c/a}$, by DD §3. Extract it and expand everything else
absolutely, now with the letters of $\mathsf P$ as ordinary physical letters. Further rows are not
expanded by (4) again. The cost is a fixed power of $M$, as in the proof of Several, Lemma 3, with
Integration §2 for the rows and DD §2 for local fields with their scalars. The new factors do not change this. A
stencil has a fixed number of letters and of clovers, which are bounded functions of the links,
also on failed faces, with powers of $h^{-1}$ and $t_N^{-1}$ of polynomial cost by DD §2. The
$\alpha_i$ in (1) cost a power of $M$, and so do further rows $R^{V'}$ and literal calibrated rows.
Finally $M^Ce^{-cM}\le C_mM^{-m}$. In the unmeasured coefficient items 1 and 2 are absent.
$\square$

Since (4) holds at fixed links, no distance between the root and the reads of the history is needed.

## 3. The completion

Take a fixed number of **null slots**, with bounded vectors $V_{j,N}\in\mathcal N^g_{d,N}$ of fixed
top weights $\bar w_j$ and smooth tests, further slots with the rows of Several (1)–(2), a physical
list $I$ and a measured list $K$ as in Several §4. In particular the elementary paths are grid
paths, without fixed-anchor fermion rays. The other slots follow the rule there. For a null slot
the rule is this.

* The label is the physical field $O(V_{j,N})$. Its component $v_{w,\gamma}$ is the field
  $v_{w,\gamma}$ on $\partial^\gamma$ of the test. This derivative acts **inside** the earlier
  family $F^-$ of Batches §1, so after the multipliers of the later events. The label has the weight
  $w+|\gamma|\le\bar w_j$ there. This is the convention of Several §4 for the coordinates of $V_N$.
* The label is designated: the finer replacements of Prescription §2 are not applied to it.
* If it is consumed by a field or a number, the result stays at the retained start $t$.
* If it survives, place at $N$, on its whole resulting test $\Phi$ including the factor $G_A$ of
  Several (6), where $A$ is the set of unpaired columns, the literal row and its number
$$
        \boxed{\ R^{V_{j,N}}(\Phi)+\mathsf n_N(V_{j,N};\Phi)\ } .      \tag{5}
$$

The final positions of the null slots are among those in $G_A$. There is one pair event for each
pair of positions, including pairs of null slots.

If a null slot meets no close factor, block, unpaired site or conversion, its value is exactly
(5) on its input test, times the restricted prescription for the rest. So the changes of the product
of the slots (5) are supported on incidences. For even $V$ the number is not an incident term. It
is the mean value of the renormalized field and need not be small. One can remove it: subtract, for a
null slot $j$, the number $\mathsf n_N(V_{j,N};f_j)$ times the completion without this slot. Then a slot
that meets nothing is the literal row alone, and in (6) the field $O(V_j;f_j)$ is replaced by
$O(V_j;f_j)-\nu(V_j)\int f_j$, with $\nu$ of Null operators (1).

**Theorem 3.** *Let $V_{j,N}\to V_j^{(d)}\to V_j\in\mathcal N^g$, first in $N$ and then in $d$. Take
smooth compact joint tests, which may meet all diagonals and all measured paths. Evaluate the
exterior output on the physical list. Along the common selection the completed coefficient
converges in total variation on the fixed measured graph $W_0$ and the history, at fixed period
and then on the local period tests, to*
$$
 \boxed{\displaystyle
  \operatorname{sgn}\ \mathfrak m_K\otimes
     T\big(O(V_1;f_1),\dots,O(V_p;f_p),\ \text{the entries of Several (4)},\ I\big).}  \tag{6}
$$
*Every $V\in\mathcal N^g$ is such a limit. For $\bar w=4$ this is every null field of the even sector.*

*Proof.* Fix the event levels, the finer levels, $t$ and $d$. There are finitely many terms, with
separated final positions by Events §4 and separated from the unpaired sites by $G_A$.

*Step 1: terms with a literal row.* Expand each surviving null slot into the two parts of (5). By
Lemma 2 every term with at least one $R^{V_{j,N}}$ is $O(M^{-m})$, measured or not. What remains has
the number $\mathsf n_N(V_{j,N};\Phi)$ in each surviving null slot. It is a bounded functional
of the test in this variable at fixed $d$, by the bounds of Products for one label and those of
Equations, *Scalars*, for the correction $\mathsf d_V$. The result is a smooth test of the other
positions and of the sites in $G_A$, with bounds at fixed resolutions.

*Step 2: the measured factor.* The remaining terms have no literal null row. On them Step 1 in the
proof of Several, Theorem 5, compares the measured value with the discrete factor
$\mathfrak m_N$ times the unmeasured value, at cost $C_te^{-cy^{1/40}}$, and $C_ta^{1/4}$ for terms
with an unpaired column. Contacts (4) is used only for its own rows and currents, never for a null
row. Steps 2–3 there then pass to the columns of the other slots and replace the retained starts by
$N$, at the cost of Several (8). Consumed null labels are ordinary physical labels at $t$, and
Hybrid (1) applies to them with their groups.

*Step 3: numbers back to fields.* We now have, at the start $N$, the unmeasured product of
$\prod_j\mathsf n_N(V_{j,N};\cdot)$ with separated local fields. Restore the null fields one at a
time. Let $Y$ be the product of the other fields, including null fields already restored, with a bounded
Borel test on the history. At positive gaps the incident terms in Output (1) are absent, and
$$
   \omega_{d,N}\big(O_N(V_{j,N};\Phi)\,Y\big)=\mathsf n_N(V_{j,N};\Phi)\,\omega_{d,N}(Y)
        +\omega_{d,N}\big(R^{V_{j,N}}(\Phi)\,Y\big)+O(a^{1/20}) .                                \tag{7}
$$
Output (1) needs no distance between the row and the reads of the history. The middle term
is $O(M^{-m})$ by Lemma 2, with the fields of $Y$ started at $N$, also without such a distance. At fixed
$t,d$ and resolutions (7) extends to smooth joint tests by their rapidly convergent expansions
in products. The result is the operation of Prescription on the physical list with the labels
$O(V_{j,N})$ in the null slots, times $\mathfrak m_N$. The error is that of Several (8) plus
$C_ta^{1/20}$.

*Step 4: removal.* The labels have fixed weights and coefficients in fixed finite-dimensional
spaces. They are allowed as formal columns by Batches §1, which uses Equations after (15b). So
Step 4 in the proof of Several, Theorem 5, applies: let $N\to\infty$ with $t$ increasing slowly,
remove the replacements and the events by Prescription (5)–(6), and then let $d$ increase. The
products are linear in the vectors, with bounds on fixed bases, so $V_{j,N}\to V_j$ gives (6). Any
$V\in\mathcal N^g$ is a limit because the spaces converge, and (3) gives the last statement.
$\square$

The bound (7) is used only in Step 3, after the measured factor has been separated. The product
$M^{C}e^{-cy^{1/40}}$, which need not be small, never occurs.

## 4. What the limit says

**Corollary 4.** *(a) In (6) suppose that the support of $f_1$ is disjoint from those of the other
slots and of $I$. It may meet the measured paths and the reads of the history. Then the slot is a
number:*
$$
   \mathfrak m_K\otimes T(O(V_1;f_1),\cdots)=\nu(V_1)\!\int\! f_1\;\;\mathfrak m_K\otimes T(\cdots) ,  \tag{8}
$$
*with $\nu(V_1)=0$ for odd $V_1$, and $\nu$ as in Null operators (1).*

*(b) Take tests whose reads on the history have a positive distance from the supports of all physical
slots. Then the null slots of (6) act on the other physical slots by the local operators
$\partial_X+b$ of Null operators (4), and do not act on $\mathfrak m_K$. The measured paths may meet all
slots. In this completion a gluino equation has contacts with local fields and other equations
only, none with the measured fields.*

*Proof.* (a) At fixed $d$ and late event levels the first slot meets no close factor. By (5) and
Lemma 2 each term at fixed resolutions is $\mathsf n_N(V_{1,N};f_1)$ times the term without
the slot, up to $O(M^{-m})$ and the terms with an unpaired column, which cost $C_ta^{1/4}$. Take the
limits. The number converges to $\omega_\infty(O(V_1;f_1))=\nu(V_1)\int f_1$. (b) The limit (6) is a
product. Insert Null operators (4), with its Corollary 1(c) for several null fields. The distance is a
hypothesis there. $\square$

Without the distance in (b) the second factor of (6) still has its limit. For one null slot Incidence
(3)–(4) writes it as contacts with the output. They can contain gauge rows from collisions of higher
weight, which differentiate the history.

The incident terms with measured fields, which the factor $G_A$ removes, are not shown to have
separate limits. Part (b) concerns the completed product.

**One row at a time.** Let $\mathfrak n_i$ be one of the gluino elements in the basis of §1, for
instance one of the sixteen of weight four. Put
$$
   \lambda_{i,N}=|\mathcal L_{N,r}^{-1}\mathsf w_i|\ge c_\epsilon M^{-(\bar w-4)-\epsilon},\qquad
   V_{i,N}=\lambda_{i,N}^{-1}\mathcal L_{N,r}^{-1}\mathsf w_i,\qquad
   R^{V_{i,N}}=a_r^4\,\lambda_{i,N}^{-1}\,\mathcal R_i .                                             \tag{9}
$$
The lower bound is the one for $|\alpha|$ in (1). So Theorem 3 applies to each literal equation
$\mathcal R_i$ separately, with its number in (5) or after removing it as in §3, in one normalization, and its limit is the field of a unit vector
$V_i\in\mathcal N^g$ on a subsequence. We do not claim that the separately normalized limits
$V_i$ are independent of each other or of the fields $(S)$. For all of $\mathcal N^g$ one uses
bounded combinations $V_N\to V$, with the matrix $\alpha$.

## 5. Scope

New here are the use of rows (2) of any weight at $N$ beside elementary measured columns (Lemma 2), the
rule (5), and the limit (6) for any fixed number of them. One literal null row beside a measured link
graph is in Output and Incidence. The estimates are those of the cited notes. The
following are **not** proved.

* Equations of the gauge field with a further polynomial $P^a$, beside measured fields. This
  concerns the $16$ gauge rows of weight $9/2$ and those of higher weights. Their identity contains a
  link derivative, which acts on a measured path that crosses the support. The rows of weight $9/2$ need
  another argument. The combination $\mathcal E_2$
  of weight $9/2$ is covered by Several.
* The full exterior output with measured fields. Theorem 3 is on physical evaluations.
* Rows with a free color index that is not contracted. The open color of $P^a$ is contracted with
  that of the equation.
* Fixed-anchor fermion rays among the measured fields, separate limits of the removed contacts, and
  equality with other collision prescriptions.
* A rate in $M$ for (6), uniformity in the number of slots or in the weights, nonvanishing of the
  contacts, and any statement about the spectrum.

[The checker](check_overlap_gluino_equations_dec29.py) uses exact rational arithmetic in a finite
model with up to three occupied blocks. It tests that a row (2) with its subtraction deletes only
letters outside its stencil, for stencils of one to three letters and up to five other letters, where
outside letters of every kind contribute. It compares two rows with a closed form that has only mutual
and outer contacts. It tests that separated rows vanish, so that with their numbers they leave the
product of the numbers, that the summation by parts row vanishes on the multiplied test and
not with a derivative taken before, and the counts of §1. Many of the compared values are zero on both
sides, and the program prints the numbers of nonzero ones. The rule of §3 with events and consumed
labels, the estimates and the limits are not tested. No grade is assigned.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
