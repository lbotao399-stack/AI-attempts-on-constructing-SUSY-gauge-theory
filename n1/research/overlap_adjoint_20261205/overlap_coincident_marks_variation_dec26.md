# Variation of the subtracted microscopic pair on the entire gauge history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §116.5, Proposition 118.6 and Lemma 118.7 on pp. 954–955
for the ordered insertion and its support, with the adjoint
integrations and hypotheses below. The estimates are on the
selected real fit with the same pre-ratio choices as Paired.

* [Squares (1)–(10)](overlap_coincident_marks_squares_dec26.md)
  **31f226116b807d4c9c47e16294f860d50a0b0911**.
* [Paired §§1–4](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Insertions (1)–(3)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Sites §§1 and 5](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(2)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Marks §§1–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Local §§1–2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Variation §§1–4](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Comparison (1)–(4)](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Line §§3–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Marked (1)–(7)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.

## 1. Two rows with no separation

Keep the massless adjoint Majorana overlap, periodic SU(2)
links, antiperiodic spin on all axes, trivial center background
and every original component as in Graph. Write $a=a_N$ for
the microscopic spacing, $M=M_{0,N}=a_0/a$ for the mesh
ratio and $d$ for the period. Integrate in the full history
$d\mu$ of Paired and divide by the original vacuum $\mathcal Z$.
Use the vector $T$ of Squares on the output at a fixed level $s$.
We may enlarge the list by taking all spin and color rows
at a bounded number of microscopic sites. This permits any
prescribed unscaled centered coordinates in addition to all
the slots of $B_s$. The bounds are uniform in the positions of
these sites. Weights in all estimates below include the original
field units.

We give the estimates in the source order of Squares. For an
even word or linear combination $U$ in the centered $X$ of Words,
denote its **empty-output** vacuum reading by
$$
    m(U)=\frac1{\mathcal Z}\int T_U(\varnothing)\,d\mu .
$$
Here $T_1=T$, so $m(1)=1$. In particular $m$ does not use
the complete-line reading $\xi$ of Squares. Take either of the
following inputs.

* For $U=(fX)(gX)$ take any two of the smeared clover rows of
  Paired §1 with arbitrary overlapping supports, including the
  physical singleton rows of Line. Each numerical site coefficient,
  including the coupling factor, is bounded by
  $C_\delta M^{-1/2+\delta}$ for every $\delta>0$.
* Take $U$ to be a sum of site bilinears on two spin coordinates,
  summed over the same adjoint color. The numerical weights
  at sites, independent of the integrated gauge field, are
  bounded by $C_\delta M^{-1+\delta}$ for every $\delta>0$.
  Allow a fixed linear combination of the spin choices. This
  includes the bilinear subtraction of the physical current pair.

Then for every $\epsilon>0$,
$$
 \boxed{\displaystyle
   \frac1{\mathcal Z}\int
       \|T_U-m(U)T\|\,d\mu\le C_{d,s,\epsilon}M^{1+\epsilon}.}       \tag{1}
$$
For two rows of the **same** chirality, or a bilinear made with
two slots of the same chirality, $m(U)=0$ and the power in
(1) can be replaced by $\epsilon$.

In particular, use the combined coefficient for two normalized
physical currents at the microscopic level, including the scalar
and field corrections of Graph (4). Denote its output vector
in source order by $T_{12}^{\rm ren}$. The estimate is
$$
 \boxed{\displaystyle
       \frac1{\mathcal Z}\int
               \|T_{12}^{\rm ren}\|\,d\mu
                        \le C_{d,s,\epsilon} M^{1+\epsilon}.}        \tag{2}
$$
This permits **any bounded measurable multiplier on the entire
history**, without taking a gauge marginal first. The output
incidences accounted for by the vectors are centered. Raw
elementary contacts enter separately. No nonzero lower bound
on a Pfaffian at an individual gauge field is needed.

## 2. Signed estimates before taking the squares

Introduce distinct labels for each inserted factor, with the
corresponding parity and square zero, using the ordinary
exponential with no additional starting interactions. The
following list of inputs suffices.

1. A single summed current or its partner has count $q=1$.
2. A summed local bilinear with the weight in §1 has $q=2$.
   This includes a complete spin pair with the two signs of
   Squares and a nonnegative scalar weight inside the sum.
3. A complete pair on one color line, summed over the three
   colors at a given site, with no spacing factor, is a fixed
   label. It has count zero.

Here $q$ counts current rows, with a bilinear assigned the cost
of two such rows. The labels are kept as distinguishable even
when their profiles are equal. For the signed estimates take
total $q\le4$. Use actual parities, phase factors of modulus one
and source order in forming coefficients. Single-row factors
with their odd tags are even. Initial coefficients of an
exponential on the tags are exactly the ordered products with
the indicated permutation signs.

Write $m_r=M_{0,r}$ at level $r$ as in Paired. For each
nonempty sublist use the evaluated array cost of Paired §3
and include the scalar at its step of extraction. We claim
the estimates in the following table, each times
$C_\delta M^\delta$ for every $\delta>0$:
$$
 \begin{array}{c|c|c}
 &\text{root convention}&\text{bound}\\\hline
  \text{no fixed label}&\text{supremum per root}&m_r^{-q/2}\\
  \text{a fixed label}&\text{sum over roots}&1 .
 \end{array}                                                       \tag{3}
$$
These are costs in the connected expansion, with the sublist
source monomial in the **exponent** and the original occupation
and exclusion rules. The scalar is kept in the exponent as well.

At the input use Paired §3 for current rows and fixed pairs.
For the bilinear the site cost is at most
$C_\delta M^{-1+\delta}h_N^2$ with $h_N$ the slot weight of
Step. This follows directly from the two raw letters, with
no gauge multiplier on this stencil. All first-step factors
from Marks §2 fit the allowed loss as in Paired, retaining the
simultaneous good and failed choices. The count of insertions
at a site is bounded. Summing over the colors here makes the
two-letter terms singlets.

In a linear step $r+1\to r$ with ratio $L=L_{r+1}$, the
one-occurrence estimate of Local §2 is $C_j L^{-7/2}$ at
odd parity and $C_j L^{-3}$ at even parity before summing
over children. In the first row of (3) the resulting powers
including the change of units are
$$
 \begin{array}{c|rrrr}
 q&1&2&3&4\\\hline
 4-\frac72-\frac q2\quad(q\ \text{odd})&0&&-1&\\
 4-3-\frac q2\quad(q\ \text{even})&&0&&-1 .
 \end{array}
$$
In the second row one sums the old roots only once and has
no child factor. Thus the linear products on each interval
have at most the loss proved in Paired §3, using the same
$C_j\le L^{1/j}$ at index $j=J_{r+1}$. No separation
hypothesis enters these bounds.

In a forcing with at least two parts use Products (7) and
the distinguished summation of Marks §3 at a part with a
fixed label if present. The product of the old units in
(3) is bounded by the new unit, since counts add and
$m_{r+1}\ge m_r$. The one-step factors cost only
$C_\eta M^\eta$ for every $\eta>0$ by Step (3)–(4).
As in Paired, for $k$ labels a recursion term contains at
most $k-1$ nonlinear vertices and $2k-1$ linear intervals,
with the step choices bounded by
$(1+\log M/\log 3)^{k-1}$. Allocating the losses over
these factors proves (3). This also applies to the scalar
produced at the last step of a connected coefficient.

At $s$ the remaining nonscalar and packing terms cost
$C_\delta M^\delta$ by the fixed number of roots and
the argument of Limits (1). Scalars with a fixed label
have the same bound after summing all levels in (3),
by taking a smaller loss. For a scalar on the summed
inputs alone, use $V_r=(d/a_0)^4m_r^4$ roots at level $r$.
Odd parity forbids $q=1,3$. For $q=2,4$ the sum in the
exponent therefore costs at most
$$
        C_\delta M^{4-q/2+\delta}.                                 \tag{4}
$$
If the slots have total charge two modulo four this scalar
is zero by the original charge rule of Insertions §2 and
Variation §2. The empty-output reading of a bare same-charge
pair is also exactly zero by Words (5). The statement about a
vanishing scalar is for the subset without other labels.

**Which numbers cancel.** For each singleton bilinear or
sublist of two currents subtract its own $m(U)$ of §1 in
the exponent with the same order sign as its bare product.
There is no subtraction for a sublist carrying a fixed label.
For $q=2$ without fixed labels, integrate the bare word alone
with empty output. Its one accumulated scalar from (4)
multiplies the original unmarked density. This density has
empty-output integral exactly $\mathcal Z$. All remaining
terms of that word after projecting to empty output cost
$C_\delta M^\delta$ in vacuum units by (3) at $s$ and Limits
(1), since no proper sublist has a nonzero scalar. It follows
that $m(U)$ differs from that accumulated scalar by at most
$C_\delta M^\delta$. This comparison may use the accumulated
scalar only down to the fixed level $s$. The remaining
integration is the unchanged bounded reading there.

On inserting the other labels, the scalar on this same
sublist is exactly the previous one. Indeed connected
coefficients restrict by setting the omitted tags to zero,
and deterministic scalar exponents factor through each
linear integration. Their subtraction changes no higher
connected coefficient. Hence **all** factors of count
two in the restored scalar exponential now cost at most
$C_\delta M^\delta$, with or without fixed labels. The
scalar of count four may still cost $C_\delta M^{2+\delta}$.
It occurs at most once in a coefficient of total count
at most four. Applying the same absolute sum as in Limits
(1) at $s$ to the nonscalar factors proves the following
bounds for the signed integrals of the resulting coefficients,
in vacuum units:
$$
      C_\delta M^\delta\quad(q<4),\qquad
      C_\delta M^{2+\delta}\quad(q=4).                              \tag{5}
$$
Here the exponent of $M$ includes the finite allocation
of arbitrarily small losses among parts. One may also use
(5) without the specified subtractions when all the
count-two scalars in question vanish by charge. These are
bounds **after integration**, with no arbitrary multiplier
on the gauge history in this step.

In applying (5) to $p_I$ or $P$ of Squares, use the
complete-line reading on the $B_s$ slots as a fixed
bounded test. For the additional microscopic rows, include
a full set of three colors for each spin pair and site.
In their source order the complete-line reading for this
set is insertion of the exponential of the sum of the
three signed pair operators. In fact the three even
terms commute, each with square zero. One may repeat
the same summed operator with separate labels and its
exponential divisor up to degree three, then multiply
the resulting finite polynomials for different sets.
These terms are the fixed labels of (3). Consequently
the complete-line sum uses the same signed estimates even
at sites of the original marks. There is no absolute
value taken separately on the colors of an unpaired
letter.

## 3. Inserting the signed estimates in the positive identities

Write $\mathcal I(F)=\mathcal Z^{-1}\int F\,d\mu$.
By (5) and nonnegativity we have
$\mathcal I(p)\le C_\delta M^\delta$.
For each summed chiral row $f$ we also have
$\mathcal I(P(f))\le C_\delta M^\delta$,
since it and its partner have total charge two
modulo four. The same-chirality claim in (1)
for two currents now follows from Squares (5)
and Cauchy–Schwarz.

For opposite chiralities take in Squares (6)
$$
       c=m((fX)(gX)),\qquad d'=m((fX)(g'X)),
$$
using $d'$ in the place of the second number $d$
there. Conjugation in Squares §3 commutes with
integration over the original positive gauge and
auxiliary laws. Thus the subtractions in the
four-letter expression of Squares §3 are exactly
all the vacuum readings specified before (5).
There is none on a same-chirality pair. It follows
by (5) that $\mathcal I(A)\le C_\delta M^{2+\delta}$
for the nonnegative $A$ of Squares (6). In particular,
$$
     \mathcal I(\|T_{fg}-cT\|)
       \le C \sqrt{\mathcal I(p)\,\mathcal I(A)}
       \le C'_\delta M^{1+\delta} .                                \tag{6}
$$
This establishes (1) on any two rows by expanding their
fixed number of chiral components. Merely using the
positive unshifted four-letter reading would permit
two factors of order $M^{3+\delta}$ from (4).

Now use a bilinear $B$ with one spin component in each
of the two slots, and first suppose their chiralities differ.
Order them as plus then minus, absorbing a swap sign in
the coefficient. Write it as in Squares (8), where $i$
runs over the sites and colors and $f_i,g_i$ are the
unit coordinate rows on that site and color. Their
weights $b_i$ depend only on the site. Take $c=m(B)$,
so that $m(\bar B)=\bar c$ in the partner convention
there. Apply (5) to the following expressions.

* $\mathcal I(p_{(B-c)(\bar B-\bar c)})$ is bounded in
  absolute value by $C_\delta M^{2+\delta}$.
  The two separate bilinears here are the count-two
  inputs of (3). The subtraction is made on **each**
  of them. They are even and commute.
* Each of
  $\mathcal I(\sum_{i\ {\rm sites,\ colors}}|b_i|P(f_i))$
  and the corresponding expression with $g_i$ is
  bounded by $C_\delta M^\delta$. Indeed after summing
  colors this is the same-chirality bilinear of §2
  with the absolute profile, whose singleton scalar
  is zero by charge.
* For the double sum in (8) of Squares use the last
  two same-chirality bilinears together, with weights
  $|b_i|,|b_j|$. The ordered pair of an $f_i$ with
  its partner and that of a $g_j$ with its partner
  have exactly the signs of $P(f_i,g_j)$. Thus this
  double sum in $\mathcal I$ costs at most
  $C_\delta M^{2+\delta}$ including equal sites and
  all repeated colors.

The use of absolute profiles in the latter two
statements needs only the evaluated arrays of (3).
There is no differentiation of the absolute value.
By Squares (8)–(9) and $2\sqrt{uv}\le u+v$ for
$u,v\ge0$ this proves (1) on the opposite-chirality
bilinear. For the same chirality the second bullet
and Squares (5) suffice, with only the power
$M^\delta$. The number of spin combinations is
fixed, so the estimate is uniform on the indicated
bounded lists. In (6) and the bilinear argument the
Cauchy–Schwarz measure was $d\mu/\mathcal Z$, and
neither the inverse of $p$ nor that of the empty
coefficient was integrated.

## 4. Returning to the prescribed pair

In source order the centered microscopic singleton
product is $T_{fg}$. By Graph (4) this statement
already includes the original fine clover correction
when written in terms of uncentered fields. The
nonscalar two-label term of Products is a site
bilinear by Comparison (1), with count two and
no profile derivative. It has the bound of §1
by Products (6), Marks §2 and the finite choice
of stencils. The two-slot weight $h_N\ge1$
cannot increase the unweighted cost. Include the
bounded changes of Line (6)–(7) and Comparison
§4 if using that prescription. The only other
terms at this order are deterministic numbers.

Consequently subtracting the empty-output mean
of the **entire** vector insertion amounts to
centering the two rows as in (6) and separately
centering the bilinear as just proved. All
deterministic numbers drop out of this difference.
By Graph §4 and Limits (1) the empty-output
mean of the prescribed combined coefficient is
bounded at fixed $d$, under the stated hypotheses.
This applies also to the bounded changes on the
two physical input vectors by multilinearity.
Restoring this single number times $T$ costs at
most $C_\delta M^\delta$. This proves (2).
The original two-label counterterm and scalar
at each cutoff have been left unchanged.
The temporary subtraction by the vacuum readings
has only organized the estimate.

Extracting any of the additional individual
microscopic slots of §1 is a contraction of
the coefficient vector. Duplicates can be read
in order, with zero for a repeated centered slot.
Thus (2) includes simultaneous unscaled coordinate
insertions. It includes bounded measurable tests
of the true entire history by taking their
supremum after (2). For two additional ordinary
gluino paths of site weight $a^{5/2}$ each, a
pair at bounded relative lattice distance can
still have $O(a^{-4})$ placements. The weight
left over is $O(a)$ against the loss $M^{1+\epsilon}$
in (2). Therefore this estimate by itself does
not give decay in that two-path case.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
