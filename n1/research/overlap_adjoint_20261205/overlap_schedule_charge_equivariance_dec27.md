# The readings, lifts and subtractions of the common schedule respect the charge modulo four

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E15.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 27 December 2026 UTC.
Input main **f79a29a1**. Use
[the anomaly note](overlap_schedule_axial_anomaly_dec27.md), blob **b922d0e8648e0b8bcf192ac216f6b739d976fb5d**,
[Words (1), (5)](overlap_occupied_words_dec24.md), blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
[Chain (4)](overlap_occupied_chain_dec24.md), blob **c9c0d637e7553f0a75746d932f12cff6a0d4211e**,
[Bands (3), (4)](overlap_occupied_bands_dec24.md), blob **f7332454fb005e30cec2a97a8cb97eaced2631b5**,
[Birth §1](overlap_division_birth_dec25.md), blob **170603305e81144c98941902622042c53fb9ad61**,
[Fields §1](overlap_fields_all_dimensions_dec25.md), blob **62a24320746e84e9a011578754baed6f9886bbbd**,
[Columns §§1, 3](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
[Derivatives §4](overlap_schedule_derivatives_dec26.md), blob **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**, and
[Products §§1, 2](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.

Lemma 1 of the anomaly note says that all counterterms of the completed products conserve the charge $n_+-n_-$ of the
gluino letters modulo four. Its proof says that the readings, the lifts and the conversion of Products commute with
the rotation by $\pi/2$. The review of
[PR 1000](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1000) asked for this
in detail. For a single reading it is not true: a slot is tested on the free band, and the projection to the band
mixes the chiralities at the first order in the momentum. The lemma is true. This note gives the missing proof. It
changes no statement of the anomaly note. Spin is antiperiodic on all four axes. No grade is changed here.

**Notation.** $\rho$ multiplies each letter $X_\pm$, at each level, by $\pm\mathrm i$. $\rho_V$ acts in the same way
on the spinor arguments of $V_w$, the space of the gauge-invariant local polynomials of dimension $w$. An operation is
*equivariant* if it commutes with these actions. $\Gamma$ is the chirality.

## 1. One step

**Lemma 1.** *The linear map $\mathcal T_s$ and the connected products $\mathcal N_s$ of Products §2 are equivariant.*

*Proof.* At a fixed history the centered letters of a level are linear rows in the original centered letters, by Birth
§1 and Chain (4). The rows preserve the chirality. By (5) of Words a word has a matrix element at the original links
$U$ only if $n_+-n_-=\nu(U)$. This is a statement on the occupied states, for each rank, and it does not use an
inverse of $D$. The kernel of $D$ may contain modes of both chiralities. A word with a matrix element saturates all of
them, and the index $\nu$ is the difference of the two numbers. It is a multiple of four on the trivial center
background. So the state of each level is fixed by $\rho$. To get the stronger statement for the actual marked
arrays (not merely for their evaluated matrix elements), put $R_s=\exp(\mathrm i\pi(\mathcal N_s^{\rm occ}-\operatorname{rank}P_{+,s})/2)$
on the occupied Fock space, where $\mathcal N_s^{\rm occ}$ is the particle number, not the connected product map.
Each creation has character $\mathrm i$ and each removal $-\mathrm i$, irrespective of spin component. By Words (1),
$X_+,X_-^\dagger$ are creations and $X_-,X_+^\dagger$ removals for this count. Chain (3), (4) preserves the signed
centered count. In [Rectangular determinant (6), (7)](overlap_occupied_determinant_dec24.md), blob
**99ccc444c8cc938df7160bc6f07061d8c77ef898**, open entries change the argument of a creation/removal but not its
type; pair contractions are between opposite types. The number-preserving graph rotation and canonical reduction
of [Occupied rotations §§3–4](overlap_occupied_rotation_dec24.md), blob **9b74dea22bc3b6cf0aa8807c834afbf127780494**,
likewise delete only neutral pairs. Restoring the centered word convention retains the actual centered CAR contacts,
which carry the trivial character. The unmarked occupied wedge is invariant since its excess relative to the reference
is $-\nu\in4\mathbb Z$; at singular compressions use the same homogeneous exterior coefficient, never division by
a vacuum coefficient. Thus ordered marked matching preserves the character term by term on each retained support,
not just after evaluation. Masks, gauge integration and scalar coefficient extraction are neutral. A step integrates
the marks times this state over the finer variables, at fixed coarser ones; its parts of each degree in the marks
and their connected products preserve that character.
$\square$

## 2. Readings

The reading $P_w$ of Columns §1 is (3) of Fields. For a type with $n$ curvatures of degrees $r_i$ and $k$ spinors of
degrees $l_j$ it differentiates the array $n$ times in the links, and it tests the slot $j$ with $\Pi\xi_j$. Here
$\xi_j$ is a homogeneous polynomial of degree $l_j$ with values in $\mathbb C^4$, and $\Pi$ is the projection to the
free band of the slot.

*One reading is not equivariant.* A slot of chirality $\alpha$ sees the component $(\Pi\xi)_\alpha$. By Bands (4) the
first derivative of the projection at zero momentum is a multiple of $\Gamma\gamma_\mu$, and this matrix exchanges the
chiralities. So for $\xi=x_\mu\beta$ with $\beta$ of the chirality $-\alpha$ the slot sees a constant that is not
zero. If the array has a nonzero reading on constants, then its reading on $x_\mu\beta$ has the wrong chirality.

**Lemma 2.** *(a) For each $l$ the functions $(\Pi\xi)_\alpha$, with $\xi$ of degree at most $l$, are all polynomials
of degree at most $l$ with values in the chirality $\alpha$.*

*(b) Let $\mathcal P$ be a list of readings $P_wG(\ell^{[\beta]})$ that contains with $(w,\beta)$ all $(w',\beta)$,
$w'<w$. If $\mathcal PG=0$ then $\mathcal P(\rho G)=0$. The list of all readings with $w+|\beta|\le\bar w$ in Columns
§1 is of this kind, and it remains so without $(\bar w,0)$.*

*(c) If $P_{w'}G=0$ for all $w'<w$, then $P_w(\rho G)=\rho_VP_wG$.*

*Proof.* (a) $\Pi$ acts on polynomials by its Taylor coefficients at zero momentum. The coefficient of order $j$
lowers the degree by $j$. At order zero the block of $\Pi$ on the chirality $\alpha$ of the slot is one, and the mixed
block is zero (Fields §1, after Lemma 2). So $(\Pi\xi)_\alpha=\xi_\alpha$ plus a polynomial of lower degree. This map
is onto by induction on the degree.

(b) A type with lower degrees $l_j$ and the same $n,k,r_i$ has a lower weight. So by (a) and induction on the degrees
the condition $\mathcal PG=0$ says that $G$ vanishes, for each type of the list, on the products of its curvatures and
of all chiral polynomials of its degrees. This is a condition on each part of $G$ with fixed chiralities of the slots
separately. $\rho$ multiplies these parts by numbers.

(c) Expand the tests of $P_wG$ as in (a). The terms of lower degree are combinations of readings of lower weight, by
(a) again, and vanish. So $P_wG(\xi_1,\dots)$ is the value of $G$ on the components $\xi_{j,\alpha_j}$, summed over
the chiralities $\alpha_j$ of the slots. For this value the statement is the definition of $\rho_V$. $\square$

## 3. Lifts and columns

**Lemma 3.** *The lift $v\mapsto\mathsf G_v$ of Fields, Lemma 2, in the choice of Columns §1, is equivariant.*

*Proof.* This lift keeps the number $k$ of spinors, and it commutes with the signed permutations of the axes. The
inversion $g:x\mapsto-x$ about the root is one of them. It acts on spinors by $\Gamma$ up to a sign, which occurs $k$
times on both sides. In the stencils (4) of Fields the clovers are even under $g$, and each centered difference is
odd. A polynomial or a stencil with $n$ curvatures, $k$ spinors, $d$ derivatives and $n_-$ letters of minus chirality
is therefore multiplied by $(-1)^{d+n_-}$. Its weight is $w=2n+\frac32k+d$. The lift preserves $w$ and $k$, so it
preserves the parity of $d$. Hence it preserves the parity of $n_-$. The charge is $k-2n_-$, so it is preserved modulo
four. $\square$

In general the charge modulo four is $2(d+n_-)-2w$. So for a field of given dimension it is the sign under the
inversion. This is no replacement for §§1, 2, since a counterterm can have a lower dimension than its label, with a
power of $a^{-1}$.

**Lemma 4.** *All columns $\mathcal D_s$ and all matrices $\mathcal M_s$ of Columns are equivariant, and so is the
operation $G\mapsto\mathcal D_s(\mathcal P\mathcal D_s)^{-1}\mathcal PG$ of Products (4).*

*Proof.* At the start the column is the lift, evaluated with the profile at the root. This is Lemma 3. Let the columns
at the level $s+1$ be equivariant. We go up in the weight. Let the columns at $s$ of weight less than $w$ be
equivariant, and let $S$ be their span, with all derivatives of the profiles. The left side $B$ of Columns (4) is
equivariant by Lemma 1. Let $\mathcal P_<$ be the readings with $w'+|\beta|\le w$ without $(w,0)$. By the triangular
solution in Columns §3 they determine the coefficients of an element of $S$. Let $E$ be the projection to $S$ along
the arrays with $\mathcal P_<G=0$. By the assumption and Lemma 2 (b) its range and its kernel are invariant under
$\rho$, so $E$ commutes with $\rho$. By Columns (4) and the conditions on its columns
$$
                 (1-E)B=D_s^{(w)}M_s^{(w;w,0)},\qquad M_s^{(w;w,0)}=P_w(1-E)B .
$$
The readings $\mathcal P_<$ of $(1-E)B$ are zero. So $M_s^{(w;w,0)}$ is equivariant by Lemma 2 (c). It is invertible,
so $D_s^{(w)}$ is equivariant. The other matrices $M_s^{(w;w',\gamma)}$ are the coefficients of $EB$ in the
equivariant columns, so they are equivariant. The last operation is the projection to the span of all columns along
the arrays with $\mathcal PG=0$. Both are invariant. $\square$

## 4. The products

**Theorem.** *Let the labels $O_i$ be local polynomials of the charges $q_i$ modulo four. All terms of the exponent in
Products §2, for each set $A$ of labels and at each level, have the charge $\sum_{i\in A}q_i$ modulo four. A number
that belongs to $A$ is zero unless this charge is zero. So Lemma 1 of the anomaly note holds as stated there.*

*Proof.* The conversion (1) of Products multiplies the part with $n$ curvatures and $k$ spinors by a number, so it is
equivariant. A label that is a total derivative is first moved to the profile by Derivatives §4, which does not change
the letters. A single label is lifted by the columns and transported by the matrices of Lemma 4, by (3) of Products.
For a set $A$ assume the statement for its proper subsets. In (4) and (5) of Products the terms $\mathcal T_sQ_{s+1}$
and $[\mathcal N_s(G_{s+1})]_A$ have the right charge by Lemma 1, the coefficient $z_s$ and the difference $Q_s$ by
Lemma 4, and $v_{s+1}$ and $G_s$ too. A number has no letters, so its charge is zero. The scalar steps
$\mathcal U_s,\mathcal V_s$ are the parts of the same equivariant step without letters. The scalars of Translations
are made from the expectations, which have the charge zero modulo four by (2) of the anomaly note, and from their
logarithm and a mean over translations. $\square$

## 5. Finite check

    python3 -I -B check_overlap_schedule_charge_equivariance_dec27.py

The program uses exact Gaussian rational numbers. It treats one spinor slot, tested with polynomials of degree at most
three in four dimensions. The band is (3) of Bands with the simple choice $v=p/p^2$, which has the pole of the true
one at zero momentum. It checks

* that this is a projection, that it is $P_-$ at zero momentum, and that its first derivative exchanges the
  chiralities,
* Lemma 2 (a) for the degrees up to two, (c), and as a control that the readings of the degrees one and two alone are
  not equivariant,
* that the averaged centered differences have the charge of their field, and that they contain only monomials whose
  degree has the same parity,
* that the operation of Lemma 4 for these lifts, and its coefficients, commute with $\rho$ on random arrays with
  components of degree three. A lift of mixed charge fails, as it must,
* the parity count of Lemma 3 for up to four curvatures, six spinors and eight derivatives.

It makes $1750$ checks. The links, more than one slot, the steps and the products are not tested.

## 6. Review

No other agent has read this note. The author compared Lemmas 2–4 again with the text of Fields §1, Columns §§1, 3, 4
and Products §2. The packets behind the steps are used as cited.

The integrated text of the anomaly note says that the readings and lifts use formal slot types and are equivariant.
For the readings this has to be understood in the sense of Lemma 2 (b) and (c). A review by another model family is
asked for.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.


**Independent integration clarification.** Lemma 1 includes the occupied Fock-number termwise matching argument; the individual-reading correction and Lemmas 2–4 are unchanged. The companion anomaly note is corrected to distinguish the invariant filtered reading kernel from a single projected reading. The exact author checker and statement are retained. No score change.
