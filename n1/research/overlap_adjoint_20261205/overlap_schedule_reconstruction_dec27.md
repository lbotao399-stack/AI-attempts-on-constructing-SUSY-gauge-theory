# The measured sources of the common hierarchy: Euclidean covariance and the reconstruction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2 and D08.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 27 December 2026 UTC.
Input main **f79a29a1**. Use
[Fixed limit](overlap_joint_schedule_limits_dec26.md), blob **61cffc261002b5877ff8a6035100c614e8fbff8b**,
[Volume](overlap_joint_schedule_volume_dec26.md), blob **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**,
[Real planes](overlap_joint_schedule_offsets_dec26.md), blob **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**,
[Halves](overlap_joint_schedule_halves_dec26.md), blob **9488b30ffc1686bfc4ad72498be5cf0289237307**,
[Table](overlap_joint_schedule_table_dec26.md), blob **e740066ac9bbe1c41b68ec70286c9397fefc5486**,
[Contacts](overlap_joint_schedule_contacts_dec26.md), blob **24bc7c181e95df09246f538a18e4f703027665f6**,
[Sewing](overlap_joint_schedule_sewing_dec26.md), blob **599d8226d8e7f5990d673531c3631825515b9c8b**,
[Moments](overlap_spectrum_moments_dec25.md), blob **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**,
[Geometry](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md), blob **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**,
[Radial limits](overlap_radial_limits_dec23.md), blob **5defbed0c3ae126a9467fe703adf6bcf79ee3d81**,
[Products](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
[Translations](overlap_schedule_translations_dec26.md), blob **5f988c639db34254db83b538ce41e709b3d2a66e**,
[Limits](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
[Selection](overlap_full_action_selection_dec26.md), blob **c47c278f5e4a4b6394f08b686e5bd419a4420732**,
[Outer](overlap_full_action_outer_dec26.md), blob **f6e016a76ac6be44a09e20404bb25294e8abe6dc**,
[Positive energy](overlap_full_action_cone_dec26.md), blob **bcb145815c642316efb7af87b585df84a3adaf51**,
[Covariance](overlap_full_action_covariance_dec26.md), blob **1557853631869268666bd7bf68d3ff42cfce6106**,
[Lorentz](overlap_full_action_lorentz_dec26.md), blob **3e5bd0792d09db3db8eb099817aa2d5e602147a3**,
[Spacetime](overlap_full_action_spacetime_dec26.md), blob **96ff6408c49d9aea6939e35f77c443f345327355**,
[Symmetry](overlap_schedule_symmetry_dec26.md), blob **3d37f7dc1b91786a7556e9a66f32785911267f97**,
[Short distance](overlap_schedule_short_distance_dec26.md), blob **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**,
[Older fields](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**,
[the witness note](overlap_running_witness_dec25.md), blob **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**,
[the anomaly note](overlap_schedule_axial_anomaly_dec27.md), blob **b922d0e8648e0b8bcf192ac216f6b739d976fb5d**,
[the Ward review](overlap_ward_packet_cross_family_review_dec26.md), blob **1b467f437563bbdb332ab36f6da2cd79083316cb**,
[the schedule review](overlap_schedule_review_claude_dec26.md), blob **3d19e0b78335123c5b99584c9952d0ee784074d5**, and
[the review of PR 987](pr987-E09-E11-F06-E10-2-frozen-independent-dec27.md), blob **dc29287d55b602c01d855fb648c46356fe6385f5**.

The common hierarchy of Volume has two kinds of sources: completed products of the local polynomial fields, and
*measured* sources, that is links, polygons, the gluino and its equation as elementary fields, and averages of the
links. The rotations and the Hilbert space are known for the first kind (Covariance, Lorentz, Spacetime). This note
adds the second kind.

* **Factorization (Theorem 1).** In four-space the hierarchy is the product of the physical functional and of the local measured-source
  coefficient functional (Haar link variables and signed, ordered fermionic contact coefficients, not an ordinary
  positive probability on arbitrary Grassmann words). No measured source mixes with a physical field. This is for the prescription of
  Fixed limit: beside a measured source the physical fields are born at a level $t(N)$ and not at the cutoff.
* **Covariance (Theorem 2).** Polygons, elementary fields with smooth profiles, rays, clover columns and local
  averages transform under $\mathrm{Spin}(4)$ and translations together with the physical fields. No counterterm and
  no direction-dependent number is needed. The sources that are tied to fixed directions or to a lattice of cells are
  named. The physical fields can be rotated alone beside them.
* **Reconstruction (Theorem 3).** The positive form of the whole hierarchy gives the Hilbert space $\mathcal H$ of the
  physical fields, with a cyclic vacuum, a unitary representation of the Poincaré group and the spectrum in the
  forward cone. Disjoint measured insertions in the sense of Theorem 3(d) act as numbers after the evaluation map; arbitrary overlapping measured-word multiplication is not a scalar operator on this quotient.
* **Interaction (Proposition 4).** The witness of the witness note holds for the common functional.

§§4, 5 read the texts of D06.2 and D08 clause by clause. All statements are conditional on the packets cited and on
their November inputs. Spin is antiperiodic on all four axes. No grade is changed here.

## 1. The hierarchy and its factorization

**The functional.** $\omega$ is the four-space functional of Volume (3), on the sequences of Selection. So the mass is
zero, the center background is trivial, the vacuum energy density is $e=0$, the limit of the cutoff is taken at each
selected period, and the period tends to infinity after that. *Physical labels* are the local gauge-invariant
polynomial fields of all dimensions. Their products are the completed products $T$ of Products with the scalars of
Translations, or the products $T^\circ=T\widehat Z$ of Covariance. $\widehat Z$ acts on the physical labels only.

**Measured sources.** These are the elementary data of Fixed limit §1. $W_0$ denotes the finite set of their link
products. There are three groups. The first one has no reference to an axis or to a lattice of cells:

* (G1) the $SU(2)$ products along finitely many polygons, with subdivisions and reversal,
* (G2) elementary rows of the gluino or of its equation with a smooth profile, unblocked or with a width that tends to
  zero with the cutoff,
* (G3) unblocked elementary gluino/equation rows with smooth profiles and the prescribed fixed-anchor ray transport,
* (G4) unblocked local gluino or equation rows contracted in color with one of the six clover columns, or with one of the six
  columns of the polar part of the clover matrix,
* (G5) averages of gauge-invariant functions of the links in a stencil whose width tends to zero, with a continuous
  profile.

The second group consists of the *frame columns*: the gluino or its equation contracted with one of the four columns
that are read from a frame of a time slice. They have smooth profiles and are defined at every site, but by three
fixed directions. The third group consists of *cell sources*: the products along a grid of fixed physical width,
elementary rows that are blocked on cells of fixed width, also square-summable lists of them, the four-run and six-run
rows, and averages at a fixed width.

**Where the physical fields are born.** In a word with a measured source the physical labels are placed at the
retained level $t(N)<N$ of Fixed limit §1, with $t(N)\to\infty$. The limit is independent of the admissible delayed diagonal choices satisfying Fixed limit §2 on the same selected data: the fixed-$t$ onsets and both errors of Sewing (2) must be paid. It is not asserted for arbitrary $t(N)<N$ tending to infinity, in particular $t(N)$ comparable to $N$.
Words of physical labels alone have the same limit as with the fields placed at the cutoff level $N$. For a field at
the level $N$ *beside* a measured row no note on main gives a comparison (end of Contacts §3). An equation row could
have a contact with such a field. So all statements below on words with both kinds of sources are for the prescription
of Fixed limit. The schedule review §3 accepts this prescription for D04.2, D07.2 and D10.2, and it asks to record the
condition.

Fixed limit and Volume have also *internal reads*: slots and links of the levels of the chosen integration, with its
random choices, on a fixed lattice. They are a tool of the proofs and no sources of the theory. We leave them out
until the remark after Theorem 3.

A *word* $P$ is a product of a measured word $M$ and of physical labels $O_1,\dots,O_m$, with a joint test function
$\Phi$. $\Phi$ depends on the positions of the labels, on those of the measured rows and on $W_0$, as in Volume (4).
All coincidences are allowed.

**Theorem 1.** *For a measured word $M$ and a test function $\Phi$ let $\mathfrak m_M\Phi$ be the following function
of the positions of the physical labels. Integrate $\Phi$ over $W_0$ with the measure $\mathfrak m_{I,\infty}$ of
Volume, with the positions of the measured rows on the contacts of this measure. This is a smooth function with
compact support, and*
$$
       \boxed{\ \omega\big(M\,T(O_1\cdots O_m)(\Phi)\big)=\omega\big(T(O_1\cdots O_m)(\mathfrak m_M\Phi)\big)\ } .                                        \tag{1}
$$
*$\mathfrak m_M=0$ if the number of elementary rows is odd. In particular
$\omega(M\,T(O_1\cdots O_m)(\Phi))=\mathfrak m(M)\,\omega(T(O_1\cdots O_m)(\Phi))$ if $\Phi$ depends on the physical
positions only. $\mathfrak m(M)=\omega(M)$. The links in $\mathfrak m$ are independent Haar variables on the distinct
intervals of the paths. The elementary rows have contractions of an equation row with a gluino row at a common point,
and of two blocked gluino rows with common noise. For cell sources these contain the link product between the corners.
The selected ratios of shrinking widths and the selected means of the stencils (G5) are the only numbers in
$\mathfrak m$ that are not explicit. $T$ can be replaced by $T^\circ$ on both sides, for lists in the space $U$ of
Covariance.*

*Proof.* This is Volume (3) for a coefficient $Y_I$ without internal reads. Then $\omega^{\rm aux}_\infty$ contains
only the physical labels, and $Y_I(W_0)$ is a number for each $W_0$. For joint tests use Volume (4) and Fubini: the
contacts are integrals over the common position. For cell sources they are finite sums, over the pairs of corners, of
integrals over the intersection of the cells. The coefficients are bounded. So $\mathfrak m_M$ maps $C^r$ functions of
compact support to such functions. The measure is in Fixed limit §3. An elementary row can also have a contact with
the fields inside a physical label at the level $t(N)$. The hierarchy has two prescriptions, with these contacts and
without them. By Contacts (2), (4) and §3 there their difference tends to zero, and (1) of Fixed limit is the limit of
both. The last statement holds since $T^\circ(v)$ is a finite sum of products $T$ on lists that are obtained from $v$
by an operation on the physical positions, which commutes with $\mathfrak m_M$. $\square$

So the *source mixing* in the normalized measure is known for this prescription. Physical labels mix with physical
labels only. Between measured sources there are the contacts of Table §1. Between the two kinds there is nothing.

## 2. Rotations and translations

$g=(u,v)$ with $u\in\mathrm{Spin}(4)$ and $v\in\mathbb R^4$ moves a word $P$ of physical labels and of sources
(G1)–(G5) as follows. All points $x$ go to $gx=R(u)x+v$, that is the polygons, rays, anchors and the positions in all
profiles. The spin index of a gluino row and of an equation row is transformed with the spin matrix $S(u)$. The six
planes of a clover or polar column are transformed as components of a two-form. The physical labels are transformed by
the action $A$ of Covariance (1), with the products $T^\circ$. These are defined for labels in the complement $U$ of
the null fields there. Other labels are first written by such labels with the operation $\widehat U$ of Covariance
(5). In a product this leaves contacts of the null fields and of the total derivatives. So it is not claimed that
$T^\circ$ with a differentiated profile is $T^\circ$ of the differentiated label. Widths, stencils and links in a
stencil are not changed. In particular (G5) covariance moves the profile and its position while retaining the
selected mean for the specified stencil type (including any orientation dependence of that type); it is not a
claim about replacing the microscopic stencil by its geometric rotation.

**Theorem 2.** *(a) For all words $P$ of physical labels, with $T^\circ$, and sources (G1)–(G5), with all
coincidences, and for all $g$*
$$
                       \boxed{\ \omega(gP)=\omega(P)\ } .                                                                                                 \tag{2}
$$
*(b) Let $D$ be a measured word without rows (G2), with sources of all three groups. Let $Q$ be a word of physical
labels, rows (G2) and averages (G5). Then $\omega(D\;gQ)=\omega(D\;Q)$ for all $g$, also if the coefficients of $Q$
depend on the links of $D$.*

*(c) A word of physical labels, sources (G1)–(G5) and frame columns is invariant under all translations. A word with
cell sources is invariant if all of it is translated by a vector of the grid of its largest cell. For the prescribed nested-tree equation and ordinary gluino rows (with the original tree/noise and spin transitions of Fixed limit §3 and Table), blocked on cells of widths $u\le v$, with fixed ratio $u/v$ and Lipschitz profiles, the
difference of their contact from the covariant value $(u/v)^4\int f^TC^{-1}f'$ tends to zero in the square mean over
the links as $v\to0$.*

*Proof.* (a) By Theorem 1 it is enough that $\mathfrak m_{gM}(g\Phi)=g(\mathfrak m_M\Phi)$ and that (2) holds for
physical words. The second statement is Covariance (1) for $u$ and Translations (1) for $v$, since $\widehat Z$
commutes with translations. For the first one we go through the data of $\mathfrak m$ in Fixed limit §3.

*Links.* We use Fixed limit §§1, 3, Sewing §3 and, for segments that are not parallel to an axis, the rounding of
Geometry §1. Divide the polygons at all endpoints that lie on the same line. Distinct nonempty intervals have
independent Haar variables, equal ones the same variable, and a reversed one its inverse. This is so for intervals
that are parallel to an axis and for all others. The offsets of one lattice spacing in Fixed limit occur only if a
polygon meets a fixed grid, and there is none here. Equal coordinates have one common rounding, and distinct ones keep
their order for a small spacing. So the law depends only on the incidence and on the order of the points on each line.
A motion $g$ preserves both. This holds for each polygon on the one sequence, without a further choice of a
subsequence.

*Rows.* The contact of an equation row $f$ with a gluino row $f'$ is $c\int f(X)^TC^{-1}f'(X)\,d^4X$. For (G2) $c$ is
the fourth power of the limit of the ratio of the smaller to the larger width, and the color matrix is one. For (G3)
$c=1$ at equal anchors and $c=0$ at different ones. For (G4) $c=G_{ij}$ with
$$
      G=\delta_{pq}\otimes\begin{pmatrix}3\kappa&\tau\\ \tau&\tfrac12\end{pmatrix},\qquad p,q\text{ planes},                                                      \tag{3}
$$
of Moments §2. $\kappa$ and $\tau$ do not depend on the plane. There are no other contacts: those of two gluino rows
have the factor $\frac12\min(u,u')$ and vanish, and the other pairs in Table §1 are zero. $R(u)$ preserves $d^4X$ and
acts on the two-forms by an orthogonal matrix, so it commutes with $G$. $\gamma_\nu^TC=-C\gamma_\nu$ gives
$(\gamma_\mu\gamma_\nu)^TC=-C\gamma_\mu\gamma_\nu$ for $\mu\ne\nu$, so $S(u)^TC\,S(u)=C$. With $C^{-1}=-C$ we get
$S(u)^TC^{-1}S(u)=C^{-1}$. So all contacts are invariant.

*Averages.* An average (G5) is the number $c$ of its stencil times $\int f$. $c$ is the limit of the mean of the
stencil in the unmarked measure. For a fixed microscopic stencil it is the value at the trivial links. So it does not
matter that $g$ does not rotate the stencil.

(b) By Table §1 and Fixed limit §3 a row (G2) has a contact only with rows (G2). In particular its contact with a row
that is blocked on cells of fixed width tends to zero in the square mean over the links. So there is no contact
between $D$ and $Q$. Averages (G5) are numbers. So at fixed $W_0$ the factor of $Q$ is that of (a), and its
coefficients are functions of $W_0$ that $g$ does not change.

(c) For the physical labels this is Translations (1). The contact of two frame columns, or of a frame column and a
source (G4), is $\int f^TC^{-1}G_{ij}f'$ with the numbers $G_{ij}$ of Moments §2, and all others are zero by Table §1.
This is invariant under translations. It has fixed directions, so a rotation changes the source. A translation by a
vector of the coarsest grid maps all grids to themselves, since they have a common origin and the ratios of the widths
are integers. So it preserves the incidence, the contacts and the means in Fixed limit §3. The last statement is the
estimate for shrinking trees in Fixed limit §3. $\square$

For the original integration with $\beta\sim\frac3{\pi^2}\log\frac1a$ a rotation law of this kind for (G1), (G3) is in
Radial limits §4. The proof here has the same steps. New are the statements for the common hierarchy, with the
completed physical products, the sources (G2), (G4), (G5), the frame columns and the cell sources.

**What depends on a direction.** For the sources of §1, in the prescription stated there, this is the list.

* *One physical field.* The finite space of the fields of one dimension bound, modulo null fields, carries the
  representation $D(u)$ of Symmetry, Theorem 2 (b). In the coordinates of the lattice polynomials $D(u)$ is a matrix
  that has to be computed. By Theorem 3 (c) there it is equivalent to the natural representation on the
  gauge-invariant polynomials modulo the free field equations. The finite change of basis is the anisotropy of the
  single fields.
* *Products of physical fields.* The original products $T$ are covariant under rotations up to the finite changes
  $\widehat Z$ and $\widehat U$, by Covariance (5). $\widehat U$ writes the labels by representatives in $U$, with the
  contacts of null fields. $\widehat Z$ is the identity on one label. On a block $A$ of labels it has local fields and
  numbers with dimension plus number of derivatives at most $4+\sum_{i\in A}(\Delta_i-4)$. These are the counterterms
  for the rotations of products. They act on coinciding points only, and $\widehat Z$ commutes with the proper signed
  permutations of the axes.
* *Sources (G1)–(G5).* No counterterm.
* *Frame columns and cell sources.* The directions of a frame, a cell, a grid and the order of the runs are not
  invariant under rotations. These sources are measuring devices with an orientation, and the cell sources also have a
  position. A rotated device is another device, and the hierarchy contains it only if its cells are cells of the
  lattice. By (b) the physical fields do not see the orientation of a device.

No parameter of the lattice action is changed for the rotations. The bare mass is zero, and there is one isotropic
coupling at each period and cutoff.

## 3. The Hilbert space

$\Theta$ is the reflection of Real planes at the plane $x_4=0$. The reflected word has the images of the actual sites,
paths, cells and profiles of the given word. Let $\mathcal H$ be the space of Positive energy: the completion of the
classes $[O]$ of completed products of physical labels with compact supports in $x_4>0$, with the form
$\omega((\Theta O)O')$. Let $\mathfrak W_+$ be the *gauge-invariant* words of physical labels and measured sources of
all three groups, with all supports, paths, cells and anchors in a compact subset of $x_4>0$. By Covariance (5) each
product $T$ is a finite sum of products $T^\circ$ with the same supports. For $P=M\,T^\circ(O_1\cdots O_m)(\Phi)$ in
$\mathfrak W_+$ put
$$
                  \mathsf EP=\big[T^\circ(O_1\cdots O_m)(\mathfrak m_M\Phi)\big]\in\mathcal H .                                                      \tag{4}
$$

**Theorem 3.** *(a) For all $P,Q\in\mathfrak W_+$*
$$
        \boxed{\ \omega\big((\Theta P)\,Q\big)=\langle\mathsf EP,\mathsf EQ\rangle\ } .                                                                  \tag{5}
$$
*So the form of the whole hierarchy is positive. Its Hilbert space is $\mathcal H$, and $\mathsf E$ is the map to the
classes. The same holds at each plane $x_\mu=\text{const}$.*

*(b) $\mathcal H$ is separable, and its even and odd parts have infinite dimension. $\Omega=[1]$ has norm one.
$\Omega$ is cyclic: the vectors $[O]$ are dense, and they are images of $\Omega$ under the closable Euclidean slab insertion operators of Positive energy §4, $[F]\mapsto[E\,T_\tau F]$, with the stated separated translated supports. There is a strongly continuous unitary representation $U$ of the universal cover
of the Poincaré group on $\mathcal H$. $\Omega$ is invariant. The joint spectrum of $H,\mathbf P$ is in the cone
$E\ge|\mathbf p|$. A full turn is $(-1)^F$.*

*(c) For words with sources (G1)–(G5) $\mathsf E$ intertwines the motions of Theorem 2 with $U$. For a translation by
$v$ with $v_4\ge0$ it is $\mathsf E(T_vP)=e^{-v_4H-\mathrm i\mathbf v\cdot\mathbf P}\,\mathsf EP$, for a rotation $u$
of space $\mathsf E(uP)=U(u)\,\mathsf EP$, and for a small rotation $R_t$ of a space direction into time
$\mathsf E(R_tP)=e^{-tK}\,\mathsf EP$ if the physical supports of $P$ are in a cone $x_4>c|\mathbf x|$, with $|t|$
bounded in terms of $c$, and all of $R_tP$ remains in $x_4>0$. With frame columns this holds for all translations with
$v_4\ge0$, and with cell sources for those of the grid.*

*(d) A gauge-invariant measured word $M$ in $x_4>0$ whose paths, cells, anchors and row supports are disjoint from
those of the measured part of $P$ acts as the number $\mathfrak m(M)$: $\mathsf E(MP)=\mathfrak m(M)\,\mathsf EP$. It
is zero if $M$ is odd.*

*Proof.* (a) By Real planes (4) the left side is $\omega\big((\Theta\mathcal M_+P)\,\mathcal M_+Q\big)$, where
$\mathcal M_+$ evaluates the measured part. By Theorem 1 $\mathcal M_+P=T^\circ(O_1\cdots O_m)(\mathfrak m_M\Phi)$.
The reasons are in Real planes §4 and Halves §3: the measured parts of the two halves use different links and have no
contact with each other, the reading of the reflected part is the conjugate one, and an odd measured part gives zero.
What remains is the form of the physical products $\mathcal M_+P$, $\mathcal M_+Q$ of Translations (10). The passage
from $T$ to $T^\circ$ is the isometry of Covariance §4. The words with $M=1$ show that the image is dense.

(b) The tests have a countable dense set, and the form is continuous in the seminorms of Volume (4), so $\mathcal H$
is separable. By Theorem 5 of Short distance the even and the odd part of $\mathcal H$ have infinite dimension. The
cyclic property is Positive energy §4. $H\ge0$ and the spatial translations are in Outer §1. The unitary
representation of $SL(2,\mathbb C)$ is Lorentz §3, and the law of the whole group is Spacetime (1), (2). The spectrum
is Positive energy (4).

(c) By Theorem 2 $\mathfrak m_{gM}(g\Phi)=g(\mathfrak m_M\Phi)$. So $\mathsf E(gP)$ is the class of the moved physical
product, with the function $g(\mathfrak m_M\Phi)$. For this class the statements are Outer §1, Lorentz (1) and Lorentz
(5).

(d) $\mathfrak m$ of a product of disjoint measured words is the product, by the independence of Haar variables on
distinct intervals and since there are no contacts between them. An odd factor has no complete pairing. $\square$

So $(\mathcal H,\Omega,U)$, the vectors $[O]$ and the measured coefficient functional $\mathfrak m$ determine the hierarchy of §1. This is a scalar evaluation of half-space words, not a representation of arbitrary overlapping measured products by multiplication on $\mathcal H$. For example the trace of one Haar polygon has zero mean and hence zero vector, but its squared modulus has mean one: an overlapping product need not vanish with the first vector. The disjoint-insertion condition in (d) is essential. The
reflected words of cell sources use trees with the upper corners of the cells as roots. These are not on the list of
Fixed limit §1. (5) is the limit of the actual pairings with these words, by Real planes.

*Internal reads.* With internal reads at a positive margin from a plane between the cells of their lattice Halves (7)
also gives a positive form. By its first line $\mathcal H$ is a subspace of the resulting space. On this larger space
we only have the translations by the lattice of the level. It contains the random choices of the integration and is
not a space of states of the theory.

**No hidden condition.** The construction does not quote a general reconstruction theorem. So there is no condition on
the growth of the correlation functions in the number of fields. The boosts come from the uniform radius in Lorentz
§2, which depends on the cone of the supports only. No finite torus has been given a Minkowski interpretation:
$\mathcal H$ is built from $\omega$ after both limits.

**The interaction.** The witness note is about the older functional, with a fixed block ratio. Let $r$ be the map of
Older fields, Theorem 2. $\mathsf M_\pm,\mathsf A_\mu$ are the six bilinears (16) of the witness note. Let
$\mathsf M'_\pm,\mathsf A'_\mu$ be the centered fields $\overline O(rv)$ of the common functional that belong to them.

**Proposition 4.** *The six fields $\mathsf M'_\pm,\mathsf A'_\mu$ are a basis of the centered gluino bilinears
without derivatives. No Gaussian field of class I or II of the witness note, and no average over one of the classes,
has composite fields (25) there with the two-point functions of these six fields in $\omega$ at separated points. The
connected four-point function of $\mathsf M'_+,\mathsf M'_-,\mathsf M'_+,\mathsf M'_-$ is not zero.*

*Proof.* The theorems of the witness note hold on every sequence on which the limits of its short-distance note exist.
Older fields uses the same short-distance note for its functional $\omega_1$, and Selection §2 refines to such a
sequence. By Older fields (10) products of the centered fields with disjoint supports have the same expectations in
the two functionals. This extends from products of profiles to joint tests by continuity. By (19) of the witness note
no combination of $\mathsf M_\pm,\mathsf A_\mu$ has vanishing two-point functions with all six. So $r$ is injective on
their span $V_3$, which has dimension six, and $rV_3=V_3$ by Older fields, Theorem 2 (c). $\mathsf M_\pm$ have mean
zero, and $\mathsf A_\mu$ are centered. So the two-point functions and the connected four-point function are those of
the witness note, and its Theorems 3 and 4 apply. $\square$

The four-point function alone is no witness of an interaction, since composites of a Gaussian field have one too. The
classes in the first statement are restricted, and other Gaussian models are not excluded (§8 of the witness note).

## 4. The text of D06.2

| Clause | Proof |
|---|---|
| "On the full Euclidean four-space hierarchy obtained in D10" | The functional of Volume (3), which is the one accepted for D10.2, with the prescription of §1 |
| "continuous translations and Spin(4) covariance with the correct gluino spinor law in the limiting source distributions" | Physical fields of all dimensions with coincidences: Covariance (1), (5), Translations (1). Sources (G1)–(G5): Theorem 2 (a). Elementary gluinos transform with $S(u)$, clovers as two-forms. Frame columns and cell sources: translations only, Theorem 2 (c) |
| "A fixed finite torus does not have full Euclidean rotation symmetry" | All statements are for the four-space limit |
| "Track any anisotropy counterterms" | The list after Theorem 2. The change of basis for one field and the coefficients of $\widehat Z$ and $\widehat U$ at coinciding physical labels |
| "and source mixing in the actual normalized measure" | Theorem 1, with the one vacuum denominator, if fields beside measured sources are born at $t(N)$. Covariance (5) gives the mixing of the physical labels, Table §1 that of the measured ones |
| "D06.2 retains the full physical covariance, native symmetry conditions, possible anisotropy counterterms and all source mixing on the same unrestricted four-space hierarchy" | The rows above. The native conditions concern the native routes. "All source mixing" is discussed below |

**What is not covered.** The review of PR 987 holds D06.2 at its present grade. It says that the products $T^\circ$
are "not covariance of arbitrary measured/raw source hierarchy". The Ward review §4 has the same condition: if
contacts with measured sources belong to the gate, then D06.2 was not complete at that time. This note adds the
measured sources (G1)–(G5) to the covariance and all measured sources to Theorem 1. The following remains.

* Physical fields at the cutoff level $N$ beside a measured row. Their contacts are not known.
* Frame columns and cell sources under rotations. They contain fixed directions. So only Theorem 2 (b), (c) can hold,
  and the covariant value of the contact in the limit of small cells.
* Internal reads. They have no covariance.

The gate speaks of "the limiting source distributions". I think that the second and the third point are not meant by
this. The first point is a real gap if the gate asks for fields at the cutoff level in all words. The decision belongs
to a reviewer of the other family.

## 5. The text of D08

The first sentence begins with "After D10–D11 establish the full Euclidean four-space hierarchy and preservation of
its defining data". Both parts of D10 are complete on main. D11 is partial, and it is claimed by another participant.
Nothing here is a claim on D11. The Ward review §5 holds D08 for this reason: D11 is a premise in its text. This note
does not remove the premise. The table lists, for the properties named in D11 and used here, what is known on main for
this one functional. The proof of Theorem 3 uses only the rows from *Regularity* on.

| Property used | Statement for $\omega$ |
|---|---|
| Normalization, one vacuum, no division in a sector | Fixed limit §4, item 1, Limits §1 |
| Defining data: $SU(2)$ links, trivial center background, mass zero, one isotropic coupling at each cutoff and period, fixed physical length | Selection §§1–2, Fixed limit §1. The later choices are the subsequences, the periods, $t(N)$ and the finite changes of the products |
| Topological angle | Zero: all index classes enter with weight one. For the other angles see Theorem 3 of the anomaly note |
| Fixed renormalization conditions | Products §1: each label has its reading at a fixed physical length, the same in all lists |
| Interaction | Proposition 4, against two classes of Gaussian fields. That the witness accepted for D05 is preserved in the volume limit, which D11 asks for, is *not* shown |
| Regularity in all positions jointly | Volume (4), Limits (11), Translations §3 |
| Graded symmetry, multilinearity, sublists | Fixed limit §4, items 1–3 |
| Adjoints | Halves (6), Real planes (4), Translations (10) |
| Contact extension that agrees with separated products | Products §4, Volume §§3–4, Theorem 1 |
| Reflection positivity in both parities | Real planes (4), Translations (9), (10), Theorem 3 (a) |
| Translations and $\mathrm{Spin}(4)$ | Theorem 2 |
| Order of the limits | Volume §3: first the cutoff at each period, then the period |

| Clause of D08 | Proof |
|---|---|
| "reconstruct from that same hierarchy a nonzero physical Hilbert space, cyclic vacuum representation" | Theorem 3 (a), (b) |
| "unitary continuous Minkowski translations/Lorentz transformations" | Theorem 3 (b), (c) |
| "and the forward-energy spectrum" | Theorem 3 (b) |
| "Verify the regularity and graded Euclidean reconstruction conditions supplied by D03, D06, D07 and D11 for this exact hierarchy" | The table above, with the open point in the row *Interaction* |
| "No finite-torus Minkowski or full Poincare reconstruction is used before the physical-volume limit" | The last remark of §3 |
| "This is the continuum reconstruction" | $\omega$ is the limit $a\to0$ at each period, then $d\to\infty$ |

**Who has read what.** Outer, Positive energy, Covariance, Lorentz, Spacetime and Selection are by OpenAI Codex. The
Ward review, by the family of the present author, accepts their proofs. Fixed limit, Volume, Halves and Real planes
are by OpenAI Codex too. The schedule review confirms them, with the condition on $t(N)$ in its §3 and the corrections
in its §5. Symmetry and Short distance are by the family of the present author and were accepted by the other one. So
were, conditionally, the witness note in
[PR 862](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/862) and Older fields
in [PR 955](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/955). The anomaly
note was reviewed in
[PR 1000](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1000). For this note I
used the statements of Fixed limit, Volume, Halves, Real planes and Table. I did not check their estimates again.

**Not given.** Physical fields at the cutoff level beside measured rows. Covariance of frame columns, cell sources and
internal reads. Other angles, other orders of the limits, a nontrivial center background, and bounds that are uniform
in the number of fields. The uniqueness of the vacuum and of the limit, a mass gap, and local fields at real times
with their commutators (D09). An identification with currents that are fitted independently.

## 6. Finite check

[The checker](check_overlap_schedule_reconstruction_dec27.py) uses the standard library and exact rational numbers.
The rotations have half angles with rational sine and cosine, and $SU(2)$ is replaced by the group of eight unit
quaternions, so that integrals over links are finite sums. It checks the following.

* $S(u)^TC^{-1}S(u)=C^{-1}$ and the vector law for six products of plane rotations. The invariance of the pairing (3)
  for rows with a two-form index and both types of columns. A reflection in place of a rotation changes the sign.
* The matrix of the clover averages on the lattice of side $4$ is a multiple of one. If $Y=TW$ is a polar
  decomposition, then $YL^T=T(WL^T)$ is one, for the orthogonal action $L$ on two-forms. That the polar part is unique
  is not tested.
* The law of the links on eight lists of polygons with common, shifted, subdivided and reversed edges, axial and not,
  for $14$ choices of the powers of the traces. It is the same after six motions. The rounding to a lattice is not
  tested. If only one of two equal polygons is moved, the mean of the product of the traces is zero.
* The reading of a reflected word with signs, for up to $4+4$ rows. The measured parts of two halves factor if the
  contacts between the halves are zero, which is put in.
* A chain with three states: the expectation of $(\Theta P)Q$, computed along the whole time axis, is the scalar
  product of two vectors. This fails if the transfer matrix is not symmetric. With Theorem 1 put in, the form with six
  measured words has the rank of the physical one. A read that is correlated with the chain makes it larger.
* The contact of two rows on nested cells in one dimension, for equal corners: it is invariant under the large grid,
  changes under half of a step, and tends to the covariant value.
* The continued rotation in Spacetime (2) for one rapidity, and the invariance of the forward cone.

It passes $1527$ checks. Not tested are Theorem 2 (b), the sources (G3) and (G5), the frame columns, unequal corners,
Proposition 4, and any limit, estimate or integral of the theory.

## 7. Review

A separate agent of the same model family read the first draft with its sources and the program. It found no
counterexample to Theorems 1–3. It found

* that the birth level $t(N)$ was not stated. Without it the sentence on the mixing of sources is not proved,
* that §§4, 5 claimed too much. The holds of the other family, item 4 of D06.2 and the angle were missing. The witness
  was cited for the common functional without a proof, and its strength was overstated,
* that the frame columns were counted as cell sources, although they are invariant under all translations,
* that $\widehat U$ and the space $U$ were missing, that the words in Theorem 3 have to be gauge invariant, and that
  Real planes gives (5) directly at $x_4=0$ and for cell sources,
* some wrong or incomplete sentences on reviews, on a power of the width and on the program. Some tests in the program
  could not fail.

All this has been repaired. Proposition 4 is new. The repaired text has not been read again. This is AI review by one
model family. A review by another family is needed before the note is used for a grade.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.


**Independent integration precision note (27 December UTC).** The delayed diagonal birth requirement, signed measured coefficient interpretation, nested-tree contact scope and disjoint Euclidean insertion qualifications are explicit. No arbitrary raw cutoff field/measurement coincidence, D11 witness preservation, or D08 premise is added. No assessment change.
