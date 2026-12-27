# The global axial anomaly of the common functional, and its compatibility with supersymmetry

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E15.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 27 December 2026 UTC.
Input main **baebd801f03950c35b41b9eb430ed568d33fb575**. Use
[Words (1)–(6)](overlap_occupied_words_dec24.md), blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
[Both deletions (1)–(4)](overlap_composite_contacts_dec25.md), blob **02e29204efe6f5ff3735143eb36d3046fb870056**,
[Common, (Q)](overlap_antiperiodic_common_dec25.md), blob **7b906167516995dad0b39bbe0d74309ae5ea4eb4**,
[Center index](nonabelian_center_index.md), blob **2d17682fdcb527df320e3797973cdd1b4a13802c**,
[Transfer](overlap_antiperiodic_transfer_dec25.md), blob **1a67011c9425be742cd5cff4acbcb73e3a67962d**,
[the mixed bracket note](mixed_susy_ghost_chiral_bracket_hierarchy.md), blob **04dec21c4a673b66b2005e420b144d1c67918191**,
[the separation law](chiral_bilinear_separation_law.md), blob **8293366e08570ef85a84c8eb35f9a8f85281594c**,
[Breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**,
[Products](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
[Translations](overlap_schedule_translations_dec26.md), blob **5f988c639db34254db83b538ce41e709b3d2a66e**,
[Limits](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
[Derivatives](overlap_schedule_derivatives_dec26.md), blob **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**,
[Null operators](overlap_schedule_null_operators_dec26.md), blob **bd745e458279910f444eaa5ad59139a968b680b9**,
[Two currents](overlap_schedule_pair_contact_dec27.md), blob **4dbf7a9d6d18680eb6120b44600230a80212d871**,
[Current contacts](overlap_current_contacts_dec26.md), blob **45912f1080e1fef6680f00a638a5fa509117777d**,
[Older fields](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**,
[Ward numbers](overlap_ward_numbers_dec26.md), blob **104952de812bf6e26c15c6c6e9cc9f2222f0ff49**,
[the witness note](overlap_running_witness_dec25.md), blob **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**,
[Axial sources](onsite_axial_sources.md), blob **39d638ac8608e7137b3beb9999f097246f63d3ce**,
[the Ward review](overlap_ward_packet_cross_family_review_dec26.md), blob **1b467f437563bbdb332ab36f6da2cd79083316cb**, and
[Algebra](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**.

E15.2 asks that the supersymmetry identities hold without a remaining breaking, "while preserving physical gauge
invariance and the established global anomaly data", also in the source sectors in which the vacuum density vanishes.
§5 of the Ward review asked for one statement which data these are, with a proof for the common functional. It is
given here.

* **At each cutoff the charge is the index.** Count a letter of plus chirality as $+1$ and one of minus chirality as
  $-1$. A word of charge $q$ has an expectation only from the gauge fields of index $q$, and $q$ is a multiple of
  four. The gauge fields of nonzero index have vacuum density zero. They give exactly the expectations of the words
  with $q\ne0$. On fine lattices there are words of charge $\pm4$ with a value that is not zero. So the group of
  rotations of the gluino is broken to the group of order four (Theorem 1).
* **The topological angle is a rotation of the gluino.** With the weight $e^{\mathrm i\vartheta\nu/4}$, $\nu$ the
  index, the functional is the old one with letters rotated by $\vartheta/4$ (Theorem 1).
* **The equations hold in each index class.** The two lattice equations behind all supersymmetry identities hold for
  each index separately and for each $\vartheta$. No identity divides by the vacuum of a class $\nu\ne0$ (Theorem 2).
* **The limit.** The counterterms conserve the charge modulo four (Lemma 1). With counterterms that are rotated as
  well, the limits exist for all $\vartheta$ on the common sequence, and each functional is reflection positive. All
  identities hold for each $\vartheta$. A coefficient that changes the charge by $4j$ gets a phase. The coefficients
  in the multiplet of the current do not change the charge, and they are the same for all $\vartheta$ (Theorem 3).
* **Compatibility.** The changes of the products that remove the numbers from the identities respect the anomaly, and
  the local anomaly equations hold at coinciding points up to local contacts (Theorem 4).

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes,
the center background is trivial, $m=0$. No grade is changed here.

## 1. At the cutoff

**Notation.** $\omega_{d,N}$ is the functional of Both deletions §2. For a polynomial $E$ in the centered letters $X$
of Words (1), with coefficients that depend on the links, it is
$$
      \omega_{d,N}(E)=\frac{\int dU\,\mathsf w(U)\,\langle\Omega_+,E\,\Psi(U)\rangle}{\int dU\,\mathsf w(U)\,\langle\Omega_+,\Psi(U)\rangle} ,
$$
with the weight $\mathsf w\ge0$ of the original gauge action and collar. $\nu(U)$ is the index in Words (5). It is an
integer on a neighborhood of the closed support of $\mathsf w$, and locally constant there, since the kernel $H$ has a
gap. On the trivial center background it is a multiple of four. Center index with $b_{\mu\nu}=0$ shows this for one
antiperiodic axis, and by Transfer §3, item 5, the index is the same for our spin. A monomial with $n_\pm$ letters of
chirality $\pm$ has the *charge* $n_+-n_-$. This is an integer. The earlier notes use it modulo four. $E^{(q)}$ is the
part of $E$ of charge $q$. For real $\alpha$ let $\rho_\alpha$ be the automorphism of the polynomials with
$$
            \rho_\alpha(X_\pm)=e^{\pm\mathrm i\alpha}X_\pm,\qquad \rho_\alpha(U)=U,\qquad\text{so that}\quad \rho_\alpha(E^{(q)})=e^{\mathrm iq\alpha}E^{(q)} .               \tag{1}
$$

**Theorem 1.** *(a) For each polynomial $E$ and each integer $k$*
$$
       \boxed{\ \omega_{d,N}\big(\mathbf 1_{\{\nu=k\}}\,E\big)=\omega_{d,N}\big(E^{(k)}\big)\ } .                                                    \tag{2}
$$
*So $\omega_{d,N}(E^{(q)})=0$ for $q\notin4\mathbb Z$, and the classes $\nu=k\ne0$ have vacuum density zero.*

*(b) Let $\omega^\vartheta_{d,N}$ be the functional with $\mathsf w(U)\,e^{\mathrm i\vartheta\nu(U)/4}$ in the place
of $\mathsf w(U)$. The vacuum integral does not depend on $\vartheta$, and*
$$
       \boxed{\ \omega^\vartheta_{d,N}=\omega_{d,N}\circ\rho_{\vartheta/4}\ } .                                                                                    \tag{3}
$$
*In particular $\omega^{\vartheta+2\pi}_{d,N}=\omega^\vartheta_{d,N}$ and
$\omega_{d,N}\circ\rho_{\pi/2}=\omega_{d,N}$.*

*(c) If the class $\nu=4$ or the class $\nu=-4$ has positive measure for $\mathsf w\,dU$, then
$\omega_{d,N}\circ\rho_\alpha=\omega_{d,N}$ only for $\alpha\in\frac\pi2\mathbb Z$. This is the case on each torus if
the lattice is fine enough.*

*Proof.* By (5) of Words each nonzero matrix element of a monomial at the links $U$ has $n_+-n_-=\nu(U)$. This uses no
division, and it holds also if the vacuum element is zero. This is (a). (b) is (a), summed over $k$ with the weights
$e^{\mathrm i\vartheta k/4}$. For $E=1$ only $k=0$ contributes. The last statement is $\nu\in4\mathbb Z$.

(c) Let $m_I(U)=\langle\Omega_+,X_I\Psi(U)\rangle$ for the increasing monomials $X_I$. These are continuous near the
support of $\mathsf w$, since $\Pi$ is continuous there and $\Psi$ does not depend on the paired basis. By §1 of Words
the map from the vector to these coefficients is unitary. So $E=\sum_I\overline{m_I(U)}X_I$ has the matrix element
$\|\Psi(U)\|^2=1$. It is gauge invariant. It is not local: it depends on all links and has letters at all sites. By
(a) $\omega_{d,N}(\mathbf 1_{\{\nu=\pm4\}}E)$ is a positive number, and it is the value of a polynomial of charge
$\pm4$. $\rho_\alpha$ multiplies it by $e^{\pm4\mathrm i\alpha}$. For the last sentence take a smooth connection on
the $SU(2)$ bundle with second Chern number $\pm1$ and sample its parallel transports on a fine lattice. All
plaquettes are close to one, so the field is an interior point of the support of $\mathsf w$. By §4 of Center index
and Transfer §3, item 5, its index is that of the smooth adjoint Dirac operator, which is $\pm4$. $\nu$ is locally
constant, so a neighborhood has the same index. $\square$

(a) and (b) are not new as facts at one cutoff. Axial sources has the law as a change of variables in the Berezin
integral, and (Q) of Common has the selection modulo four. For one antiperiodic axis (1) of the separation law gives
more than (c): on fine lattices the product of two *local* bilinears of the same chirality has a strictly positive
value, which comes from the index four only. $\nu/4$ is the instanton number up to its sign convention. So a rotation
of the gluino by $\alpha$ shifts $\vartheta$ by $4\alpha$. This is the anomaly with its coefficient. The square
$\rho_\pi$ of the generator is the parity of the number of letters.

*With a center background.* If the action contains a closed center cochain with the periods $b_{\mu\nu}$, then the
charge is congruent to $2(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})$ modulo four, by the same two notes. If this is two,
then all undivided integrals of words of charge zero modulo four vanish, and $\rho_{\pi/2}$ multiplies the undivided
functional by $-1$. This is the mixed anomaly of the rotation and the center. We use it here as a statement on the
data at one cutoff only.

**Theorem 2 (the equations in each class).** *Let $\mathcal E$ be a row built from the equation of the gluino, (1) of
Both deletions, or from that of a link, (4) there, with open color or contracted as in Breaking §1. Let $\delta$ be
its explicit variation, so that $\omega_{d,N}(\mathcal E\,E)=\omega_{d,N}(\delta E)$ for the polynomials $E$ that are
differentiable in the links. Then for all $k\in4\mathbb Z$, all real $\vartheta$ and all integers $c$*
$$
   \omega_{d,N}\big(\mathbf 1_{\{\nu=k\}}\mathcal E\,E\big)=\omega_{d,N}\big(\mathbf 1_{\{\nu=k\}}\,\delta E\big),\qquad
   \omega^\vartheta_{d,N}(\mathcal E\,E)=\omega^\vartheta_{d,N}(\delta E),\qquad
   \omega_{d,N}\big(\mathcal E^{(c)}E\big)=\omega_{d,N}\big(\delta^{(c)}E\big) .                                                                             \tag{4}
$$
*Here $\mathcal E^{(c)}$ is the part of the row of charge $c$, and $\delta^{(c)}$ is the part of $\delta$ that changes
the charge by $c$.*

*Proof.* The equation of the gluino is an identity of matrix elements at fixed links, without division. So it can be
multiplied by a function of the links. The equation of a link is the invariance of the Haar measure under a left
translation, applied to the weight times a matrix element. Let $\mathcal X$ be the derivative along this translation.
$\nu$ is locally constant near the support of $\mathsf w$. So $\mathbf 1_{\{\nu=k\}}\mathsf w$ has the same smoothness
as $\mathsf w$, its derivative is $\mathbf 1_{\{\nu=k\}}\mathcal X\mathsf w$, and the proof is the same with this
weight. This is the first equation. The second one is its sum with the weights $e^{\mathrm i\vartheta k/4}$. By (3) it
says for $E$ of charge $q$
$$
     \sum_ce^{\mathrm i\vartheta(c+q)/4}\Big[\omega_{d,N}\big(\mathcal E^{(c)}E\big)-\omega_{d,N}\big(\delta^{(c)}E\big)\Big]=0
$$
for all $\vartheta$. So each bracket vanishes. $\square$

The mixed bracket note uses the same argument, a sum over the index classes with a smooth extension by zero, for the
bracket of two supersymmetry variations, in (5) there.

So a supersymmetry variation at the cutoff is a sum of parts with a definite integer charge, and each part has its own
exact identity. The breaking notes use this with the charge modulo four. For plus output spin the row of the gluino
has the charges $\pm1$. The three-letter term of the gauge row has the charges $1,-1,-3$, since
$X^TC(\mathcal X_\nu D)X$ has the charges $2,0,-2$. A word $E$ and a part of its variation with $c\ne0$ are seen by
different index classes. This is no contradiction, because the row changes the charge by the same amount.

*Gauge transformations and translations.* A gauge transformation, and a translation by $a_N$ with the signs of the
seams, preserve $\nu$ and the chirality. So their identities hold in each class too, and they commute with
$\rho_\alpha$.

## 2. Completed products

**The products.** $T_N(O_1\cdots O_m)$ is the completed product at the cutoff: the coefficient of the exponential in
Products §4 with the start $T=N$, times the coefficient of $e^D$ of Translations (5). It is a polynomial in the
letters, with coefficients that depend on the links. $\omega$ is the functional of its limits, first in $N$ and then
in the period, on the one sequence of Translations §3. It is the functional of Null operators §1.

**Lemma 1 (charge of the counterterms).** *Let each label $O_i$ be a local polynomial with letters of a charge $q_i$
modulo four. Then each term of $T_N(O_1\cdots O_m)$ has the charge $q_1+\dots+q_m$ modulo four. Each number in it that
belongs to a set $A$ of labels is zero unless $\sum_{i\in A}q_i\in4\mathbb Z$.*

*Proof.* Let $\rho=\rho_{\pi/2}$ act on the letters of each level. *One step.* At fixed links a step replaces a letter
by a linear row in the letters of the next level and contracts pairs of letters. The rows preserve the chirality, and
the contraction $D^{-1}-1$ pairs opposite chiralities. The zero modes are all saturated: it is their signed chirality difference, not their total number, that equals the
index, a multiple of four. Accidental opposite-chirality zero modes are included. The centered inverse contraction
is used only on the nonzero part; on kernel strata the coefficient of the saturated occupied exterior polynomial
in Words (5)–(6) gives the same signed selection without any inverse or division. The block spin rows and the
centered opposite-chirality contractions are equivariant modulo four; this is the termwise pair correction, scalar
subtraction and inverse matrix rule in the proof of (Q) of Common. Thus the linear map $\mathcal T_s$ and the
connected products $\mathcal N_s$ of Products §2 commute with $\rho$. *Subtractions (corrected by the subsequent proof in [Schedule charge equivariance](overlap_schedule_charge_equivariance_dec27.md)).*
A single projected reading $P_w$ need not commute with $\rho$: its higher band Taylor coefficients mix chiralities
and lower the tested spin degree. What is invariant is the kernel of a **downward-closed complete reading list**,
and the first nonvanishing top-weight reading is equivariant on that kernel. More precisely Lemma 2 of Schedule
charge equivariance proves this by descending the degree of each tested slot. Lemma 3 uses the inversion of all
four axes, the fixed weight and spinor count to establish modular charge equivariance of the lifts. Lemma 4 then
uses invariant ranges of the lower columns together with invariant kernels of the lower reading lists: their
oblique subtraction projections commute with $\rho$, and the top matrix on the residual lower-zero space is
equivariant and invertible. Thus the **subtraction operation** $\mathcal D_s(\mathcal P\mathcal D_s)^{-1}\mathcal P$
and the resulting column transport/inverse matrices are equivariant. Conversion (1) of Products is itself
scalar in each radial monomial type and preserves the modular charge. This filtered argument, not equivariance
of each individual projected reading or of $\mathcal P$ on arbitrary arrays, proves the claim. By induction on the
number of labels and on the level all terms of (3)–(5) of Products have the stated charge. *Numbers.* A number has the
charge zero. This gives the last statement for the local numbers (8) of Products, for the polynomial $Z$ of the
expectations, for $\log Z$ and its mean over translations, and so for $D$. $\square$

The products do not conserve the integer charge. A counterterm can contain a field whose charge differs by a multiple
of four. Already the renormalized bilinears of charge $2$ and $-2$ can mix, with very small coefficients (witness
note, after (14)). So an integer charge of a label is a convention.

**Grading of the labels.** We choose a basis of labels with integer charges $q_i$ such that

1. $q_i$ is correct modulo four,
2. a derivative does not change the charge, $q(\partial O)=q(O)$,
3. the charge is preserved by the proper signed permutations, and the reflection of a label has the opposite charge,
4. $\varphi$ and $\bar\varphi$, the two fields that have pure chirality at short distance, have the charges $2$ and
   $-2$.

Such a choice exists. By Derivatives §3 the space of all labels is the direct sum of the spaces $\partial^\beta U_w$,
where $U_w$ can be chosen separately for each number of letters of each chirality, invariant under the signed
permutations, and with the conjugate choices paired by the reflections. Take $n_+-n_-$ on $U_w$, and extend it by 2.
On $U_3$ replace the two charged vectors $v_\pm$ by the vectors of $\varphi,\bar\varphi$. By (15) of the witness note
the matrix that relates them is real with equal diagonal and equal off-diagonal entries. So a reflection exchanges
$\varphi$ and $\bar\varphi$, and 1 and 3 remain true. A label with $w\le4$ has at most two letters. So a neutral label
with $w\le4$ has the integer charge zero.

Let $\kappa_\vartheta$ be the linear map of the labels with $\kappa_\vartheta O_i=e^{\mathrm i\vartheta q_i/4}O_i$. It
preserves the dimension and commutes with derivatives. Lemma 1 says that
$$
         \rho_{\pi/2}\circ T_N=T_N\circ\kappa_{2\pi} .                                                                                                  \tag{5}
$$
For the multiplet of the current the charges are
$$
\begin{array}{c|cccccccc}
   \text{label}&\varphi&\bar\varphi&\Lambda&\bar\Lambda&J&\bar J&R&F,\bar F,\Theta\\ \hline
   \text{charge}&2&-2&1&-1&-1&1&0&0
\end{array}                                                                                                                                                      \tag{6}
$$
$J$ and $\bar J$ are combinations of the two lattice currents, which have one letter and the charges $\mp1$. $R$ is a
neutral bilinear. The other fields are obtained from these by the supercharges $\mathsf q,\bar{\mathsf q}$, which
change the charge by $-1$ and $+1$. (6) is a grading of the whole multiplet: all equations (13)–(18) and (33) of
Algebra are homogeneous.

**The products for the angle $\vartheta$.** Put
$$
       \boxed{\ T^\vartheta_N(O_1\cdots O_m)=\rho_{-\vartheta/4}\big(T_N(\kappa_\vartheta O_1\cdots\kappa_\vartheta O_m)\big)\ } .                                          \tag{7}
$$
Let $q=q_1+\dots+q_m$. A term of $T_N(O_1\cdots O_m)$ of charge $q+4j$ occurs in $T^\vartheta_N(O_1\cdots O_m)$ with
the factor $e^{-\mathrm i\vartheta j}$. The terms with $j=0$ are not changed. So $T_N^\vartheta$ has the same local
terms with the same bounds, and a counterterm that changes the charge by $4j$ carries the phase of $-j$ instantons. By
(5) $T^{\vartheta+2\pi}_N=T^\vartheta_N$.

**Theorem 3.** *Let $W$ be a product of local fields and of centered auxiliary observations with a charge $q_W$, away
from the support of the test function $\Phi$, formed with (7) too. For all $\vartheta$ the limits*
$$
       \omega^\vartheta\big(T^\vartheta(O_1\cdots O_m)(\Phi)\,W\big)=e^{\mathrm i\vartheta(q_1+\dots+q_m+q_W)/4}\;\omega\big(T(O_1\cdots O_m)(\Phi)\,W\big)                                     \tag{8}
$$
*exist on the sequence of $\omega$, for all local fields with coincidences. For the generating functionals of Null
operators (2) this is $Z^\vartheta[\eta;W]=Z[\kappa_\vartheta\eta;\kappa_\vartheta W]$. Moreover:*

*(a) Let $(K_\vartheta G)[\eta]=G[\kappa_\vartheta\eta]$. An operator $\mathfrak D$ annihilates $Z$ if and only if
$K_\vartheta\mathfrak DK_\vartheta^{-1}$ annihilates $Z^\vartheta$. So Theorems 1–3 of Null operators hold for each
$\vartheta$, with the null fields $\kappa_\vartheta^{-1}\mathcal N$ and the same weights. If an identity replaces the
labels $O_1,\dots,O_m$ by a field of charge $q_1+\dots+q_m+4j$, its coefficient gets the factor
$e^{-\mathrm i\vartheta j}$. This includes numbers, with the charge zero.*

*(b) There is no such factor in the equations of Algebra for the multiplet of the current, in the contacts of Theorem
2 of Two currents, that is for the products $T^*$ there, and in the terms with $a$ and the rule (2) of Theorem 1
there. The constants $a,r,\bar r$ of Algebra and the vacuum energy density are the same for all $\vartheta$.*

*(c) $\omega^\vartheta$ is reflection positive for local fields at all coordinate planes, and with auxiliary
observations at the grid planes. It has the bounds of $\omega$ and its covariance under translations and proper signed
permutations.*

*(d) $\omega^{\vartheta+2\pi}=\omega^\vartheta$, with the same products.*

*Proof.* At the cutoff (3) and (7) give
$\omega^\vartheta_{d,N}(T^\vartheta_N(\cdots)W)=\omega_{d,N}(T_N(\kappa_\vartheta\cdots)\kappa_\vartheta W)$. Centered auxiliary
slots at a fixed level rotate with their integer charge (uncentered same-chirality auxiliary contact terms are
not being assigned arbitrary-angle covariance): they are linear rows in the fine letters that preserve the
chirality, and contractions of opposite chiralities. The right side is a phase times a sequence that converges by
Translations §3. The phase depends on the labels only. This is (8).

(a) The first statement is the formula for $Z^\vartheta$. $\kappa_\vartheta$ preserves the dimension and commutes with
derivatives, so the weights do not change. The factor of a coefficient is
$e^{\mathrm i\vartheta(q_1+\dots+q_m-q')/4}$, if the field has the charge $q'$.

(b) The equations of Algebra are homogeneous by (6). The contacts in Theorem 2 of Two currents are the tensors (3),
(12), (13) and Theorem 1 (c) of Current contacts. In each of them the charge (6) of the field is the sum of the
charges of the labels. For example two $J$ and $\varphi$ give $R$. Two $J$ and $\bar\varphi$ have the charge $-4$.
Modulo four they could give $R$ too, but this contact is zero there. $\Theta$ is neutral, so its mean value is
unchanged.

(c) The reflection $\mathscr R$ of an axis is antilinear, and it exchanges the chiralities. So
$\rho_\alpha\mathscr R=\mathscr R\rho_\alpha$: both send $X_+$ to $e^{-\mathrm i\alpha}\mathscr RX_+$. By 3 also
$\kappa_\vartheta\mathscr R=\mathscr R\kappa_\vartheta$. For a combination $E$ of products in a half-space, formed
with $T^\vartheta$, let $E'$ be the combination of the $T$ products with the labels $\kappa_\vartheta O_i$. Then
$\omega^\vartheta(\mathscr R(E)E)=\omega(\mathscr R(E')E')\ge0$ by Translations (9), (10). The bounds and the
covariance follow from (8) and from 2 and 3.

(d) is (5) and $\omega_{d,N}^{\vartheta+2\pi}=\omega_{d,N}^\vartheta$. $\square$

*A coefficient with a phase.* Theorem 1 of Two currents is about all products $T'$. For two equal currents it has a
field $c_{\mu\nu}$ in $V_3$. By the charge modulo four it can contain $\bar\varphi$ and $\varphi$, and the part with
$\varphi$ gets the factor $e^{-\mathrm i\vartheta}$. By (b) there an admissible change removes $c$. In $T^*$ there is
no such term.

So $\vartheta$ is not a parameter of the massless theory. All its values give the same functional in rotated fields,
with the counterterms and with coinciding points. This would be true also if all expectations of nonzero charge were
zero in the limit. Then $\omega^\vartheta(T^\vartheta\cdots)=\omega(T\cdots)$ for all
$\vartheta$. We do not show that some expectation of charge four has a limit that is not zero.

**Theorem 4 (compatibility).** *(a) $\kappa_{2\pi}$, that is the factor $\mathrm i^{q_i}$ on each label, is a symmetry
of $\omega$ on all completed products with all coincidences. It commutes with the charges up to factors:
$\kappa_{2\pi}\mathsf q\,\kappa_{2\pi}^{-1}=-\mathrm i\,\mathsf q$ and
$\kappa_{2\pi}\bar{\mathsf q}\,\kappa_{2\pi}^{-1}=\mathrm i\,\bar{\mathsf q}$.*

*(b) Beside fields at a distance*
$$
      \partial_\mu R_\mu=\frac1{3a}\big(r\bar F-\bar rF\big)\ne0,\qquad \Theta_{\mu\mu}=-\frac1{2a}\big(\bar rF+r\bar F\big),\qquad r,\bar r\ne0 .                                             \tag{9}
$$
*So the axial current is not conserved. At coinciding points the two differences are null fields of dimension four,
and their insertion is a local operator on the sources. It satisfies all consistency conditions with the operators of
$J$, $\bar J$ and $\Theta$. (9) is the same for each $\vartheta$.*

*(c) Let $T'$ be other products as in Proposition 1 of Null operators, and let the change commute with
$\kappa_{2\pi}$, the reflections and the translations. Then the phase transport (8), Theorem 3 (a), (c), (d), and (a), (b) hold for $T'$, with (7) formed from
$T'$ and the local source identities transported by the change of products, including permitted singleton scalar shifts. The
displayed (9) is unchanged if the singleton normalization is unchanged; otherwise the transported (9) includes the
corresponding scalar offsets. The special numerical contact
tensors in Theorem 3 (b) refer to $T^*$ and are not asserted unchanged for arbitrary $T'$. Covariance under the
signed permutations holds if the change has it. The products $T^*$ of Theorems 2 and 3 of Two
currents can be chosen in this way. With them the supersymmetry identities of the currents and bilinears have no
numbers if the vacuum energy density is zero.*

*Proof.* (a) is (5) in the limit, with $\omega_{d,N}\circ\rho_{\pi/2}=\omega_{d,N}$. For the local maps on
arbitrary field labels, use the current flux construction of [Schedule symmetry, Theorem 1](overlap_schedule_symmetry_dec26.md),
blob **3d37f7dc1b91786a7556e9a66f32785911267f97**, and, on the common selected physical charge domain, the
separated core bridge in [PR 960](np-full-separated-word-charge-graph-core-audit-dec27.md), blob
**abe7e9feefd26261a93c98d07334339dac80ee24** (later research integration, actual main ae935560e372ff0e6f025f81b78b5670d226ee2a; originally PR 960 head e5047409551857f481c5ae7c39e44ee6f520f491). The flux has the same $\mathbb Z_4$ character as $J$ or $\bar J$,
respectively. Rotating the arbitrary spectator identities and using uniqueness of the corresponding local map
modulo null fields (including the scalar term where present) proves the stated conjugation law on the common
local quotient. Identification with global Hilbert-space charges keeps the selected-domain and vacuum-energy
hypotheses of those sources. (b) (18) and Theorem 3 of
Algebra, carried over by Older fields, Theorem 2 and Corollary 2. $\partial R$ is not a null field by the text after
(26) of Ward numbers. The rest is Theorems 1 and 2 with Corollary 1 of Null operators and Theorem 3 (a). (c) (5) holds
for $T'$, and the proof of Theorem 3 uses nothing else.

For $T^*$ in Two currents: Step 1 in §3 there shows that the change on sets of low fields commutes with the charge.
The rest of the change is built in Step 4 and in §4 there, for sets with $\Theta$ and for numbers. We go through these
sets in the order of the number of labels. Let the change on smaller sets commute with $\kappa_{2\pi}$. For the set
$A$ the construction solves the conditions (S1)–(S3), (9) of Current contacts and the absence of numbers. They are
affine in the change on $A$, because this change enters an identity for the labels $A$ once. The given tensors are
homogeneous for (6). So conjugation with $\kappa_{2\pi}$ maps solutions to solutions. It generates a group of order
four, and the mean over it is a solution that commutes with $\kappa_{2\pi}$. In the same way one takes the mean over
the reflections and the signed permutations. No uniqueness is used, so null fields in $V_4$ do no harm. $\square$

The part of (b) at coinciding points is also in a note by OpenAI Dot in the draft
[PR 991](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/991), which is earlier.
The rest was written independently.

## 3. What this gives for E15.2

* *Global anomaly data.* At each cutoff these are the integer charge as the index and the factor four between
  $\vartheta$ and the rotation. In the limit they are the law (8), the symmetry of order four and the local equations
  (9). They hold in the one functional, with the counterterms that make the supersymmetry identities hold.
* *Consistency of the variations.* Theorem 2 and Corollary 1 of Null operators, for the functional $Z$ of all local
  fields. By Theorem 3 for each $\vartheta$. The fields are gauge invariant, and the lattice identities behind them
  hold with open color.
* *Classes in which the vacuum density vanishes.* Theorem 1 (a) and Theorem 2, at each cutoff. These classes are kept,
  and nothing is divided by zero. A word of nonzero charge gets its expectation from them only. A completed product
  whose labels have the charge $q$ gets contributions from the classes $q+4j$ through its counterterms.

It does **not** give

* the values of $r,\bar r$, or that some expectation of charge four is not zero **in the limit**. Theorem 1 (c) is a
  statement at a fixed cutoff, about a word that is not local,
* limits of the single classes, that is of $\omega_{d,N}(\mathbf 1_{\{\nu=k\}}T_N(\cdots))$. Only the sum over $k$ is
  known to converge,
* a limit of the local density of the index, or its relation to $F-\bar F$. (9) names the operator that breaks the
  rotation and Theorem 1 the global law. The relation of the two through a local density is not proved here,
* identities for products in which a measured link, an elementary field or an open color index meets the row in the
  limit. At the cutoff (4) includes them,
* the common functional with a nontrivial center background in the limit,
* a statement on the spontaneous breaking of the group of order four, or on a mass $m>0$. For $m>0$ the rotation
  changes the mass term, and (3) does not hold.

## 4. Finite check

    python3 -I -B -W error check_overlap_schedule_axial_anomaly_dec27.py

The program uses the numbers $a+\mathrm ib$ with $a,b$ modulo the prime $2^{61}-1$. Conjugation is an automorphism of
this field, so rational identities between the states, letters and links can be tested without rounding, but not
positivity. Random projections that commute with the antiunitary of Words §1, on twelve slots, stand for the gauge
fields. They have the indices $0,\pm4$, and for the identities at fixed links also $\pm2$. No matrix element of a
projection vanishes except those that must. It checks

* that a monomial has a nonzero matrix element only if its charge is the index, for all $2^{12}$ monomials,
* the polynomial in the proof of Theorem 1 (c): it has the value one,
* the equation of the gluino, (1) of Both deletions, separately for the two charges at fixed links, for each index,
* the equation of a link before the integration, (3) of Both deletions, separately for the three charges, for each
  index. The derivative of the state is exact,
* (2), (3), (7), (8) and (5) for random sums of words whose charges differ by multiples of four. These tests only
  repeat the selection and the signs of the phases,
* that (6) makes the equations (14), (17), (18), (22) and (33) of Algebra homogeneous, and that it is the only grading
  up to a factor if $\Theta$ is neutral. Also that the contacts of $T^*$ keep this charge,
* the formula for the class modulo four, for all center periods, and (9) from (18) of Algebra.

Controls that must fail are the selection for the uncentered letters, the angle without the phases of the
counterterms, and the equation of the gluino without the matrix $D$. Fourteen changes of signs or definitions in the
program were tried, and it stopped in each case. The integration over the links, Lemma 1, the limits and the
reflection are not tested. The program makes 31506 checks and runs in three seconds.

## 5. Review

A separate agent of the same model family read an earlier version and its program. It derived (1)–(5), (7)–(9) and
Theorem 3 (c), (d) again. It found one false statement: that only numbers can get a phase in Theorem 3. It is false
for two equal currents in Theorem 1 of Two currents. It also found

* that (5) was not proved by its citation. Lemma 1 is new,
* that the conditions 2 and 3 on the grading were used but not stated,
* that properties of the cutoff were stated for the limit,
* that the proof of Theorem 4 (c) used a uniqueness that holds for low fields only,
* that Center index treats another spin character, and that the mixed bracket note and the separation law were not
  cited,
* that eight slots were too few for the program, and that the equation of a link could be tested. It tested it on
  twelve slots with rounded numbers. The present program does this exactly.

All this has been repaired. The repaired text, Lemma 1 included, has not been read again. The agent only read, and did
not derive, the analytic packets behind the limits. This is review by one AI model family. It is not a grade review.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.


**Independent integration precision note (27 December UTC).** The above changes clarify signed kernel saturation, modular covariance, the high-label current-flux conjugation, centered auxiliary scope and the transport of contacts under other product choices. The author's global law, proof strategy, original checker and stated open items are unchanged. This is not a grade update. See the separate independent integration receipt.


**Subsequent correction of the reading argument (27 December UTC).** The theorem and all formulas remain unchanged. PR 1003 gives the filtered equivariance proof. In the earlier integration precision note, the reference to modular covariance of the readings is to be understood in that filtered sense only; individual projected readings are not generally equivariant. See the exact two-slot model check and independent review attached to the research integration.
