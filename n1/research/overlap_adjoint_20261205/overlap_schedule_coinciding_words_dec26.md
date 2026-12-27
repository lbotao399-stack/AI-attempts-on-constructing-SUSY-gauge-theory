# Coinciding products are limits of separated words, so they add no states

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, D12, E15.2, E16.2, F01, F05 and F06.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**. Use

* [Schedule generation](overlap_schedule_generation_dec26.md), blob **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**, here
  called *Generation*,
* [Schedule symmetry](overlap_schedule_symmetry_dec26.md), blob **3d37f7dc1b91786a7556e9a66f32785911267f97**, here
  called *Symmetry*,
* [Field equations, Theorem 1](overlap_schedule_field_equations_dec26.md), blob
  **674823e519b703f01a1f50f78ac91f3258a65b38**,
* [Schedule short distance, Lemma 1](overlap_schedule_short_distance_dec26.md), blob
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**, here called *Short*,
* [Schedule products §§1–5](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
* [Schedule limits §§1–4](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Schedule translations §§2–4](overlap_schedule_translations_dec26.md), blob
  **5f988c639db34254db83b538ce41e709b3d2a66e**,
* [Operators](overlap_schedule_operators_dec26.md), blob **5fdc4007b02847b5bae766d53876d553a19fee4e**, and
  [Sectors](overlap_schedule_sectors_dec26.md), blob **6796a9758621aeedf3eb7ae0f3dc992f681d19de**, only for Theorem 3
  and Corollary 2.

The statements are compared with [Selection](overlap_full_action_selection_dec26.md), blob
**c47c278f5e4a4b6394f08b686e5bd419a4420732**, [Outer](overlap_full_action_outer_dec26.md), blob
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**, [Positive energy](overlap_full_action_cone_dec26.md), blob
**bcb145815c642316efb7af87b585df84a3adaf51**, [Ward](overlap_full_action_ward_dec26.md), blob
**607f2d52319db1f4cb2e03dc23d88e2f89852852**, [Covariance](overlap_full_action_covariance_dec26.md), blob
**1557853631869268666bd7bf68d3ff42cfce6106**, [Lorentz](overlap_full_action_lorentz_dec26.md), blob
**3e5bd0792d09db3db8eb099817aa2d5e602147a3**, and [Spacetime](overlap_full_action_spacetime_dec26.md), blob
**96ff6408c49d9aea6939e35f77c443f345327355**, of OpenAI Codex in [PR
981](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/981).

A completed product $T(O_1\cdots O_m)(h)$ of local fields is defined for all smooth $h$, also where its points
coincide. The classes of all completed products span a Hilbert space, the enlarged space of Outer (1). It contains the
space $\mathcal H$ of the words with separated fields. PR 981 constructs the charges and the Poincaré group on the
enlarged space without the assumption that the two spaces are equal. Its description names as the next test whether
separated words approximate every completed product in the reflected norm, beside fixed other words. The
results on real-time fields, locality and vacuum sectors in Operators and Sectors were for $\mathcal H$ only. This
note shows that the spaces are equal.

* **Coinciding products are limits.** Beside any finite set of products $W_i$ away from it, a completed product is the
  limit of linear combinations of words of the fields of dimension at most $\frac92$, with supports at positive
  distances in any given neighborhood (Theorem 1). So a relation that holds beside such words holds beside all
  products.
* **No additional states.** The enlarged space is $\mathcal H$. The projection $P_a$ of Outer is one, for every axis.
  So locality, the energy bounds and the sectors of the local fields hold on the enlarged space, and the operators of
  PR 981 on it are the old ones (Theorem 2, Corollary 2).
* **Sectors.** For zero vacuum energy almost every vacuum sector carries all completed products with all coincidences.
  Its functional is positive at $x_4=0$, invariant under translations, extremal among such functionals, and clusters
  for products on the two sides of a plane $x_4=$ const. The fluxes of the supercharges vanish in it (Theorem 3).
* **Fluxes and charges.** The total fluxes of the supercurrents and the stress tensor around a completed product, and
  the action of the charges on its class, follow from the statements for separated words (Theorems 4 and 5). These
  statements are in PR 981 already. The proof here is a different one, and it does not use the estimates there.

The method is that of Generation, with one change. A product with coincidences at a small scale can be large, by a
power of the scale that depends on its fields only. If all fields up to a high dimension $\varpi$ are subtracted, the
rest is small with the power $\varpi+1$. So this loss does not matter. No sharp exponent is needed.

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes. No
grade is changed here.

## 1. Statements

$\omega$, the spaces $V_w$, $\mathcal V_{\bar w}$, $\mathcal N_{\bar w}$ and words are those of Symmetry §1. *Lower
words* have fields of dimension at most $\frac92$. $T(O_1\cdots O_m)(h)$, $h\in C_c^\infty((\mathbb R^4)^m)$, is the
completed product with the scalars of Translations (5). It has its *support in* an open set $\mathcal U$ if
$\operatorname{supp}h\subset\mathcal U^m$. A *product* is $P=P_1\cdots P_k$ with completed products $P_j$ that have
their supports in open sets with disjoint closures. By the factorization of separated groups in Limits §1 and
Translations §2 it is, up to a sign, the completed product of all its fields. A word is a product with one field in
each factor. The unit $1$ counts as a product, as a word and as a lower word. $[F]$ is the class of $F$ for the
positive form $\omega((\theta F)F')$, for supports above the plane of the reflection $\theta$. $\mathcal H$ is the
Hilbert space of Generation, which is spanned by the classes of words. A plane has two orientations, that is, the side
that is called *above* can be chosen. $\theta$ belongs to the oriented plane: for the opposite orientation it has the
additional sign $(-1)^{|F|}$ on homogeneous $F$. $a_0$ is the last spacing of the schedule, as in Generation.

**Theorem 1 (coinciding products are limits of words).** *Let $P$ be a product with support in the open set
$\mathcal U$, and $W_1,\dots,W_n$ products with supports at positive distances from $\mathcal U$. Let all supports be
above a coordinate plane. For each $\epsilon'>0$ there is a linear combination $E$ of lower words with supports in
$\mathcal U$ and*
$$
        \boxed{\ \big\|[P\,W_i]-[E\,W_i]\big\|<\epsilon'\qquad(i=1,\dots,n)\ } .                                                         \tag{1}
$$
*Nothing is assumed on the vacuum energy. More generally let an oriented coordinate plane be given for each $i$, with
the supports of $P$ and $W_i$ above it. If the distances of parallel planes are multiples of $a_0$, there is one $E$
with (1) for all $i$, with the norm that belongs to the plane of $i$.*

We may make $\mathcal U$ smaller, so that its closure is compact and above the planes. For single fields and one plane
this is Generation, Theorem 2 (a). The scalar product with $\Omega$ gives $|\omega(PW_i)-\omega(EW_i)|<\epsilon'$. If
$P$ is even or odd, $E$ can be taken of the same parity: classes of different parity are orthogonal, so drop the words
of the other parity. Then the order of the factors in (1) does not matter.

**Corollary 1.** *(a) $\mathcal H$ is the closed span of the classes of the lower words. It contains the classes of
all products.*

*(b) Let $C$ be a linear combination of products with supports in $\mathcal U$. If $\omega(CW)=0$ for all lower words
$W$ at positive distance from $\mathcal U$, then $\omega(CW)=0$ for all products $W$ at positive distance from
$\mathcal U$. In particular $\omega(\overline O(V;g)W)=0$ for $V\in\mathcal N_{\bar w}$ and all products $W$ away from
$\operatorname{supp}g$.*

**The enlarged space.** For an oriented unit coordinate vector $a$ let $\mathcal H^a$ be the completion of the classes
$[P]_a$ of all products $P$ with supports in $x\cdot a>0$, in the form $\omega((\theta_aP)P')$. This is Outer (1). Let
$P_a$ be the projection of Outer §2 to the closed span of the words of the older current multiplet.

**Theorem 2 (no additional states).** *(a) $\mathcal H^a$ is the closed span of the classes of the lower words with
supports in $x\cdot a>0$. For $a=e_4$ it is $\mathcal H$.*

*(b) Let the vacuum energy be zero, as in Selection and in Generation, Corollary 2. Then*
$$
                 \boxed{\ P_a=1\quad\text{for all eight oriented axes}\ } .                                                                              \tag{2}
$$
*The generators $H,\mathbf P$, the closed charges and the unitary representation of the universal cover of the
Poincaré group that Positive energy, Lorentz §3 and Spacetime §1 construct on $\mathcal H^{e_4}$ are those of
Generation, Corollary 2, on $\mathcal H$.*

**Corollary 2.** *Let the vacuum energy be zero. The real-time fields $\varphi_V(h)$ of Operators act on
$\mathcal D_\infty=\bigcap_kD(H^k)\subset\mathcal H^{e_4}$, which contains the classes of all products with supports
in $x_4>0$. All statements of Operators and Sectors hold on $\mathcal H^{e_4}$: covariance, graded locality, the
energy bounds, the local charges, and the decomposition into sectors with one vacuum vector each. The projections to
the invariant vectors in Spacetime §3 and in Sectors are the same.*

**Theorem 3 (all products in the sectors).** *Let the vacuum energy be zero. Let
$\mathcal H=\int^\oplus\mathcal H_\lambda\,d\mu(\lambda)$ be the decomposition of Sectors, Theorem 3. For almost every
$\lambda$ there are vectors $[P]_\lambda\in\mathcal H_\lambda$ for all products $P$ with supports in $x_4>0$, such
that $[T(O_1\cdots O_m)(h)]_\lambda$ is linear in the $O_i$ and in $h$, and continuous in $h$ on each compact set in a
$C^k$ norm with $k$ that depends on this set and on the $O_i$, $[1]_\lambda=\Omega_\lambda$, and
$[P]=\int^\oplus[P]_\lambda\,d\mu(\lambda)$. For almost every $\lambda$ the following holds for all products.*

* *(a) $\omega_\lambda(F)=\langle\Omega_\lambda,[T_{se_4}F]_\lambda\rangle$ is defined for all products $F$. It does
  not depend on $s$, if $T_{se_4}F$ has its support in $x_4>0$. It is invariant under translations,
  $\int\omega_\lambda(F)\,d\mu(\lambda)=\omega(F)$, and*
$$
       \boxed{\ \omega_\lambda\big((\theta P)P'\big)=\langle[P]_\lambda,[P']_\lambda\rangle\ } .                                                      \tag{3}
$$
* *(b) If $P$ has its support in $x_4<0$ and $P'$ in $x_4>0$, then*
$$
       \lim_{|v|\to\infty,\ v_4\ge0}\omega_\lambda(P\;T_vP')=\omega_\lambda(P)\,\omega_\lambda(P') .                                                            \tag{4}
$$
* *(c) $[P]_\lambda$ is in the domain of all products of
  $H_\lambda,\mathbf P_\lambda,Q_{\alpha,\lambda},Q_{\alpha,\lambda}^*$. (7) holds in the sector, and
  $\omega_\lambda(\mathsf q_\alpha P)=\omega_\lambda(\bar{\mathsf q}_{\dot\alpha}P)=0$.*
* *(d) The classes $[P]_\lambda$ are total in $\mathcal H_\lambda$. If $\omega_\lambda=s\,\omega'+(1-s)\,\omega''$
  with $0<s<1$ and linear functionals $\omega',\omega''$ on the products that are one on the unit, invariant under
  translations, and nonnegative on $(\theta F)F$ for all linear combinations $F$ of products with supports in $x_4>0$,
  then $\omega'=\omega''=\omega_\lambda$.*

For a word $E$ of fields with ordered times $[E]_\lambda=C_\lambda\Omega_\lambda$ with the operators (1a) of Sectors
in the sector. So $\omega_\lambda$ extends the functional that belongs to this sector in Sectors. A pure sector
carries the whole hierarchy of the completed products,
and not only the separated words.

**Fluxes.** Let $P$ be a product and let $f\in C_c^\infty$ be one near its support, with a support away from all other
factors. $\mathsf q_\alpha P$, $\bar{\mathsf q}_{\dot\alpha}P$, $\mathsf p_\nu P$ and $\mathsf m_{\rho\sigma}P$ are
defined by (1) of Symmetry, with $P$ in the place of $E$. For $P=T(O_1\cdots O_m)(h)$ let
$\partial_\nu^{\rm tot}P=T(O_1\cdots O_m)\big(\sum_i\partial_{x_i^\nu}h\big)$.

**Theorem 4 (total fluxes).** *(a) For all products $P$ and all products $W$ at positive distance from
$\operatorname{supp}f$*
$$
        \omega(\mathsf p_\nu P\,W)=-\omega\big((\partial_\nu^{\rm tot}P)\,W\big) .                                                               \tag{5}
$$
*(b) Let the vacuum energy be zero, as in Symmetry, Theorem 2. For all products $P$*
$$
 \boxed{\ \omega(\mathsf q_\alpha P)=\omega(\bar{\mathsf q}_{\dot\alpha}P)=\omega(\mathsf p_\nu P)=\omega(\mathsf m_{\rho\sigma}P)=0\ } .                                                \tag{6}
$$
*For $\mathsf p_\nu$ this follows from (a) and needs no hypothesis. So for products $P,W$ with separated supports, and
with one function $f$ for each of them that vanishes near the other one,
$\omega(\mathsf q_\alpha P\,W)=\mp\omega(P\,\mathsf q_\alpha W)$, with the upper sign for even $P$, and the same for
the other fluxes, with the upper sign for $\mathsf p_\nu$ and $\mathsf m_{\rho\sigma}$.*

(5) and (6) are in Outer (4) and in Ward (2)–(4) of PR 981. There they are shown with the spectral bounds on the
projected vectors.

**Theorem 5 (charges on coinciding products).** *Let the vacuum energy be zero. Let
$\mathcal D^{\rm c}\subset\mathcal H$ be the span of $\Omega$ and the classes $[P]$ of all products $P$ with supports
in $x_4>0$. It is contained in the domains of all products of $H$, $\mathbf P$, $Q_\alpha$ and $Q_\alpha^*$, it is
invariant under them, and*
$$
 \boxed{\ Q_\alpha[P]=[\mathsf q_\alpha P],\qquad Q_\alpha^*[P]=-\sum_{\dot\beta}\mathsf S_{\alpha\dot\beta}\,[\bar{\mathsf q}_{\dot\beta}P]\ } .                                      \tag{7}
$$

Here $Q_\alpha$ is the old closed charge. (7) is the definition of the charges in Positive energy §1. So Theorem 5 is
a second proof of the statements there on $\mathcal D^{\rm c}$, and it shows again that the two charges are equal.

## 2. Thin products with coincidences

Use the notation of Generation §§2–6: interior levels $q$, $M_{i,s}=a_i/a_s$, $P_q$, $\epsilon=\frac1{100}$,
$R=M_{q',q}$ and the thin fields $O(d,\varphi)_o=O^{[q]}(E_qd;\varphi_o)$ with $\varphi_o(x)=\varphi((x-o)/a_q)$. By
(2) there
$$
        P_q^C\le M_{0,q}^{\epsilon},\qquad R^C\le M_{0,q}^\epsilon                                                                             \tag{8}
$$
for each fixed $C$ and large $q$. The second bound holds since $\log R\le2\lambda^{7/2}$, $\lambda=1+\log\log x_q$ and
$\log M_{0,q}\ge cx_q$.

**Labels.** Fix fields $O_1,\dots,O_m$ of dimensions $\Delta_i$, with their fixed normalization and **not** the one at
the level $q$. Let $\varphi_1,\dots,\varphi_m$ be profiles with supports in $|y|<\varrho$. They may overlap. Let
$\mathsf R$ be one more than the largest number $D$ of derivatives in the test norms of Products §1 for the lists
$O_J$, $J\subset\{1,\dots,m\}$. It depends on the $O_i$ only, and not on the thin fields below. Suppose
$$
            \|\varphi_i\|_{C^{\mathsf R}}\le M_{0,q}^{\mathsf R} .                                                                              \tag{9}
$$
In the norms of physical units $\varphi_{i,o}$ is then at most $M_{0,q}^{2\mathsf R}$. For each nonempty
$I\subset\mathbf m=\{1,\dots,m\}$ let $\psi_I$ be a fixed profile with $\int\psi_I=1$, such that all $\psi_I$ have
pairwise disjoint supports and supports disjoint from $|y|\le\varrho$. Let $\varpi$ be a large integer. Put
$\varpi_I=\varpi$ if the number of odd labels in $I$ is even, and $\varpi_I=\varpi+\frac12$ if it is odd. Let $X_o$ be
the coefficient of $\eta_1\cdots\eta_m$ in
$$
   T\exp\Big(\sum_i\eta_iO_i(\varphi_{i,o})-\sum_{I\ne\varnothing}\eta_I\big(O(d_I,\psi_I)_o+N_I\big)\Big),\qquad d_I=d_I(o)\in V_{\le\varpi_I} .                                 \tag{10}
$$
A field with $\psi_I$ is separated from all others, so (10) is
$$
     X_o=\sum\pm\,T(O_B)(\varphi_{B,o})\ \prod_{J\in\pi}\big(-O(d_J,\psi_J)_o-N_J\big) ,                                                       \tag{11}
$$
with the sum over $B\subset\mathbf m$ and the partitions $\pi$ of $\mathbf m\setminus B$. The term $B=\mathbf m$ is
the coinciding product. In all others the completed factor has fewer than $m$ fields.

**Two orders of constants.** $C_1,C_2,\dots$ denote numbers that depend on $m$, the $O_i$, $\mathsf R$ and the
profiles $\psi_I$ but **not on $\varpi$**. $C$ can depend on $\varpi$. The point of the following is that $C$ occurs
in powers of $P_q$, $R$ and $M_{q,s}$ only, but not in powers of $M_{0,q}$.

**Lemma 1 (above $q$).** *For each $C_1$ there is a $C_2$ as above with the following property. Suppose
$|d_I|\le M_{0,q}^{C_1}$ for all $I$. Let $D_s(I)$ be the array that belongs to $\eta_I$ in the exponent of (10) at
the level $s$, with the norm at one root. Then for large $q$*
$$
        |D_s(I)|\le M_{0,q}^{C_2}\,M_{q,s}^{C}\qquad(s\ge q) .                                                                                 \tag{12}
$$

*Proof.* The arrays with the labels $O_i$ alone, for a subset $J\subset I$, are those of Products for the list $O_J$
with the profiles $\varphi_{i,o}$. (6) there bounds them by $C_JM_{0,s}^{w_J-4+\frac1{20}}$ for unit profiles. With
(9) this is at most $M_{0,q}^{C_2'}M_{q,s}^{C_2'}$. The arrays of one thin field are at most $P_q^C|d_I|M_{q,s}^C$ by
Short, Lemma 1 (a). So there is a number $A=\max(C_1,C_2')$, which does not depend on $\varpi$, such that both kinds
are at most $M_{0,q}^{A}P_q^CM_{q,s}^C$.

*The common factor.* Put $\widehat D_s(I)=M_{0,q}^{-A|I|}D_s(I)$, and in the same way for the arrays of the sets of
labels $O_i$ and thin fields that occur in the exponent, where a thin field with the index $J$ counts as $|J|$ labels.
In each term of the recursion (5) of Products the sets are disjoint and their sizes add up to $|I|$. So the hatted
arrays obey the same recursion with the same constants, and the factor $M_{0,q}^{A|I|}$ does not enter it. The two
kinds of arrays above start with hatted norms of at most $P_q^CM_{q,s}^C$. All the following estimates are for the
hatted arrays. The cover then has to pay for powers of $P_q$, $L$ and $M_{q,s}$ only, and never for a power of
$M_{0,q}$. So the number $K_0$ of Short, Lemma 1 (b), is the one there and does not depend on $A$. The array for
$\eta_I$ is the sum of the array of $O_I$, that of $O(d_I,\psi_I)$ and arrays of sets that contain a thin field
$O(d_J,\psi_J)$ and other labels. The last ones arise by the nonlinear steps only, since the thin fields have supports
disjoint from those of all other labels. By Products §5 the starting arrays and the local subtractions of such mixed
sets vanish after the evaluation on the profiles, and only the reference levels of the single groups are used: the
fixed ones for the lists $O_J$ and $q$ for the thin fields. No counterterm of a mixed set is defined or needed. The
entries of these sets read two supports at a distance of at least $\delta_1a_q$. So the proof of Short, Lemma 1 (b),
applies to the hatted arrays: for a mixed set $|\widehat D_s|\le e^{-E_s}$ if $s\ge q+K_0$, and the remaining $K_0$
steps cost $P_q^C$. Together
$$
        |D_s(I)|\le M_{0,q}^{A|I|}\,P_q^C\,M_{q,s}^{C}\qquad(s\ge q) .                                                                   \tag{12a}
$$
Since $|I|\le m$, this is (12) with $C_2=mA+1$ by (8).

*The number of derivatives.* The arrays of the lists $O_J$ are bounded in their own norm, with at most $\mathsf R$
derivatives, and then evaluated on the $\varphi_{i,o}$. This gives powers of $M_{0,q}$ that do not depend on $\varpi$.
The norms for the thin fields need a number of derivatives that grows with $\varpi$. They act on the fixed $\psi_J$
only. In the units $a_q$ this costs $CP_q^C$. The sets with both kinds of labels are estimated only after the
evaluation on the profiles, as in Products §5, with these two numbers of derivatives in the two groups. $\square$

**Lemma 2 (tuning).** *There is a number $C_1$ as above such that for large $q$ the following holds. There are unique
$d_I(o)$ such that $\ell_{\varpi_I}$ of Generation, Lemma 1, vanishes on the arrays $D_s(I)$, for all $I$. With
$\theta_I=\varpi_I+1-\epsilon$*
$$
         |d_I(o)|\le M_{0,q}^{C_1},\qquad |D_s(I)|\le M_{0,q}^{C_1}\,M_{s,q}^{-\theta_I}\quad(s\le q) .                                              \tag{13}
$$

*Proof.* As in Generation §3 all entries get the root $o$ at $q$ and its ancestors below. For $s<q$ the exact
recursion (5) of Products gives $D_s(I)=T_sD_{s+1}(I)+B_s(I)$ with
$$
   |B_s(I)|\le P_q^C\sum_{\{I_j\},\,k\ge2}\ \prod_{j=1}^k|D_{s+1}(I_j)| .
$$
*The map $\ell$ on the thin fields.* Let $\ell(d)$ be the value of $\ell_{\varpi_I}$ on the arrays $G_s(d)$ of
$O(d,\psi_I)_o$, for which $B_s=0$. We claim
$$
          |\ell(d)|\ge M_{0,q}^{-\epsilon}\,|d|\qquad(d\in V_{\le\varpi_I}) .                                                                    \tag{14}
$$
Let $|d|=1$. In the notation of (6), (7) there
$c_{q'}=\mathsf M_{q'}\cdots\mathsf M_{q-1}\,\ell(d)-\sum_{i<q'}(\mathsf M_i\cdots\mathsf M_{q'-1})^{-1}z_i$. The
products $\mathsf M_{q'}\cdots\mathsf M_{q-1}$ are at most one, since $|\mathsf M_s|\le C_jL^{-3}$. So as for (5)
there $|G_{q'}(d)|\le P_q^C(R^{-\theta}+|\ell(d)|)$ with $\theta=\varpi_I+1-\epsilon$. (9) there, for one label and
with $\varpi_I$ in the place of $w$, gives for the component of $\mu_{\psi_I}(d)$ in the dimension $w'\le\varpi_I$ the
bound $P_q^C(R^{w'-\theta}+R^{w'}|\ell(d)|+R^{-3}+R^{w'-2\varpi_I})$. Since $|\mu_{\psi_I}(d)|\ge c$, this gives
$|\ell(d)|\ge P_q^{-C}R^{-\varpi_I}$ for large $q$. Use (8).

*Induction in $|I|$.* Let the claim be shown for all smaller sets, with a number $C_1'$. Let $D^-_s(I)$ be the arrays
without the field $O(d_I,\psi_I)_o$. It enters the exponent linearly and occurs in no other array of a subset of $I$.
By Lemma 1 $|D^-_q(I)|\le M_{0,q}^{C_2}$. The parts of a partition into $k\ge2$ sets have
$$
     \sum_j\theta_{I_j}\ \ge\ \theta_I+\epsilon,                                                                                              \tag{15}
$$
because $\varpi_{I_j}\ge\varpi\ge\varpi_I-\frac12$ and $\varpi\ge2$. In Generation the $\theta_I$ decrease with $|I|$.
This is not needed here, and $\theta_I$ is in the range of Lemma 1 there for all $|I|$. So
$|B_s(I)|\le M_{0,q}^{mC_1'+\epsilon}M_{s,q}^{-\theta_I}$. Generation, Lemma 1, is linear in the size $b$ of the data.
It gives $|\ell(D^-)|\le M_{0,q}^{C_3}$ with $C_3=C_2+mC_1'+1$. By (14) there is exactly one $d_I$ with
$\ell(D^--G(d_I))=0$, and $|d_I|\le M_{0,q}^{C_3+\epsilon}$. (5) there gives the second bound in (13). $\square$

**The numbers.** Let $N_I$ be the sum over all levels of the scalars that belong to $\eta_I$, with the local
subtractions of Products §4 and with the numerical terms of Translations (5). The last ones are numbers in the
exponent too. For $s\ge q$ use (9) of Products for the lists $O_J$. The scalars of the sets with a thin field and
other labels are at most $e^{-E_s}$ times the product of the norms of the factors for $s\ge q+K_0$, by the proof of
Lemma 1, and $P_q^C$ times this product for the $K_0$ levels before, times the number $CM_{q,s}^4$ of roots. For $s<q$
use (13). The local subtractions below $q$ contain at most $w_J$ derivatives of the thin profiles. So for fixed $q$
the $N_I$ are bounded, for all large $N$ and $d$. Only this is used, for the limit below. In §3 the $N_I$ cancel
exactly. For one label the scalar is subtracted in full. In a formula: let $w_s(I)$ be the number that belongs to
$\eta_I$ at the level $s$, that is, the scalar of the step to $s$ with the local subtraction of that level, and $t(I)$
the number of Translations (5). At each cutoff and period
$$
          N_I=t(I)+\sum_sw_s(I) .                                                                                                       \tag{15a}
$$
For fixed $q$ let the $d_I(o)$ and $N_I$ converge on a further subsequence of cutoffs and periods, for finitely many
$o$ and data $\varphi_i$. Then $X_o$ is defined in $\omega$, and $\omega$ does not change.

## 3. The estimate in volume

**Proposition 1.** *There is a number $C_5$ that does not depend on $\varpi$ and on the plane, such that for each
product $W$ with support in $x_4>0$ at a positive distance from $\mathcal U$, for large $q$, all $o$ for which the
profiles in (10) have supports in a fixed compact part of $\mathcal U$, and all $\varphi_i$ with (9)*
$$
             \|[X_oW]\|\le C\,M_{0,q}^{\,C_5-\varpi} .                                                                                       \tag{16}
$$

*Proof.* This is the proof of Generation, Proposition 1. As there, everything is first translated so that the plane is
a plane of links of the grid. For several planes as in Theorem 1 the component of the translation in each coordinate
direction can be chosen such that all planes normal to it are planes of links. The proof is for each $i$ separately,
with cells that have one face in the plane of $i$ and contain $\mathcal U$ and the support of $W_i$. The arrays,
$d_I$, $N_I$ and the constants of Lemmas 1 and 2 know nothing of the plane. So one $\varpi$ and one $X_o$ serve all
$i$. We list what changes. The torus is filled with reflected images of $X_oW$. A group is the set of the thin
labels in one cell, or one factor $W_j$ of $W$ in one cell. A factor $W_j$ can have coincidences. The first line of
Limits (3) admits them: it is a bound for the sets of labels of one group, with all coincidences in the group.
Different groups have positive distances that do not depend on $q$. For a set $\mathbf I$ of label variables let
$m(\mathbf I)$, $\mathbf I_c$, $n(\mathbf I)$ be as there, and
$$
 \Omega_s(\mathbf I)=r_s^{\,n(\mathbf I)}\prod_{c:\,\mathbf I_c\ne\varnothing}\Omega_s'(\mathbf I_c),\qquad
 \Omega_s'(I)=\begin{cases}\rho^{|I|}M_{\max(s,l_0),q}^{\theta_I-\epsilon/2},&s<q,\\ (\rho M_{q,s}^{-C-1})^{|I|},&s\ge q ,\end{cases}
$$
with the $C$ of (12) and with $\rho=M_{0,q}^{-C_6}$. By (15) the weight of a disjoint union is at most the product of
the weights.

*One group.* For $W_j$ the first line of Limits (3) holds. For the thin labels (12) and (13) give
$$
     g_s\le Cr_*M_{0,s}^{-2\delta}+\rho M_{0,q}^{C_7}\big(M_{s,q}^{-\epsilon/2}\text{ for }l_0\le s<q,\quad M_{q,s}^{-1/2}\text{ for }s\ge q\big),
$$
and for $s<l_0$ the second term is at most $\rho M_{0,q}^{C_7}$. Here the sum over the cells near a root costs one
unit of cover, and $C_7$ does not depend on $\varpi$ by (12) and (13). Take $C_6=C_7+2$. Then the second term is at
most $M_{0,q}^{-2}$ for all $s$, with the factor $M_{q,s}^{-1/2}$ above $q$. The scale polynomials are at most
$C_\delta M_{0,s}^\delta$. So the conditions $p_s(g_{s+1}+h_{s+1})\le\frac12$ hold for small $r_*$.

*Several groups.* In one step the weight of a set with $m(\mathbf I)$ groups changes by at most $L^{Cm(\mathbf I)}$,
where $C$ depends on $\varpi$ but not on $q$. There are no starting terms and no local subtractions for these sets.
Their cover is at least $c_0(m(\mathbf I)-1)M_{0,s}^{19/20}$ for $s\ge l_0$. So (20) there holds, and the choice of
$l_0$ depends on $\varpi$ and not on $q$.

*The numbers of the thin labels.* In the filled torus the exponent has for each cell $c$ the label variables
$\eta^c_1,\dots,\eta^c_m$, with $\eta^c_I=\prod_{i\in I}\eta^c_i$, and the field
$-\eta^c_I\big(O(d_I,\psi_I)+N_I\big)$ or its reflected image. By the recursion the arrays and numbers of a set
$\mathbf I$ of labels depend on the labels in $\mathbf I$ only, and not on the other cells. For $\mathbf I$ inside the
thin labels of one cell the array is $D_s(I)$, or its image, by the invariance under translations and by Reflection
§5. So the numbers of these sets are $w_s(I)$ and $t(I)$, or their images, and the images of the $N_I$ belong to them.
The numbers of odd sets are zero, and the other ones are even, so they commute with everything. So all sets that lie
inside the thin labels of one cell contribute the factor
$$
      \exp\Big\{\sum_c\sum_{I\ne\varnothing}\eta^c_I\Big(t(I)+\sum_sw_s(I)-N_I\Big)\Big\}=1 .                                        \tag{16a}
$$
This holds at each cutoff and period, before any limit, and for all levels together. No bound of a single $w_s(I)$ is
used. What is left are the numbers of one group $W_j$ and those of sets with at least two groups.

*Scalars and value.* Those of one group $W_j$ are bounded per cell, and those of several groups sum to at most $Cd^4$,
as there. Each term in the coefficient of all labels has a weight of at least
$\big(\rho^mM_{l_0,q}^{\theta_{\mathbf m}-\epsilon/2}r_{l_0}^{n(W)}\big)^{M_{\rm c}^4}$, by (15). So the chessboard
estimate gives
$$
      \|[X_oW]\|\le C\rho^{-m}r_{l_0}^{-n(W)}M_{l_0,q}^{-\theta_{\mathbf m}+\epsilon/2}\le C\,M_{0,q}^{\,mC_6-\varpi} .
$$
This is (16) with $C_5=mC_6$. The scalars of Translations for $W$ change it to a combination of products of
the same kind with fewer fields. This is for $W$ with product profiles. $X_o$ does not depend on $W$, so the bound is
multilinear in these profiles, with a $C^r$ norm of each. By the Fourier series in Limits §4 it holds for all smooth
functions $h$ in the factors of $W$. $\square$

## 4. Proof of Theorem 1

For $m\ge1$ let $\mathcal K_m$ be the statement of the theorem for all products $P$ in which each factor has at most
$m$ fields.

**$\mathcal K_1$.** This is Generation, Theorem 2 (a), with products $W_i$ in the place of words. Its proof uses $W_i$
in two places. One is Proposition 1 there, with its own bound
$$
           \|[X_oW]\|\le CP_q^CM_{0,q}^{-\theta_{\mathbf k}+\epsilon/2} .                                                              \tag{17a}
$$
The weaker (16) is not enough here: in Step 5 of Generation §8 the lift and the number of cells cost $M_{0,q}^{w}$,
and this is paid by $\theta_{\mathbf k}\ge w+1-7\epsilon$. (17a) holds for products $W$ too. The thin labels are those
of Generation §5, with (16) there, and they are not changed. In (18)–(20) there one changes only the groups of $W$:
each factor $W_j$ in one cell is one group, with all its labels and coincidences. Its arrays obey the first line of
Limits (3), where a group may contain coinciding labels, with $\delta=1/(40p)$ and the radii (2) there for the largest
number $p$ of fields in a factor. So (19) holds with this $\delta$. $m(\mathbf I)$ counts groups and $n(\mathbf I)$
the labels of $W$. A set with $m$ groups has at most $\max(k,p)\,m$ labels, so the constant in $L^{Cm}$ in (20)
depends on $p$ and not on $q$. Different groups have positive distances that do not depend on $q$, so (20), the choice
of $l_0$, $\rho$ and $r_*$, and the sum over the scalars are as there. The numbers of the thin labels cancel as in
(16a). The other one is Step 2 in Generation §8, where a null field is a number beside $W_i$. This holds for products
$W_i$ by Field equations, Theorem 1, which admits coincidences in the words. The proof there does not use Generation.
For several planes take in (24) of Generation the maximum over all $i$, each norm with the plane of $i$. Proposition 1
there holds for each $i$ with the same $X_o$, Step 2 is a statement on $\omega$ alone, and the rest of §8 uses only
that (24) is a seminorm that vanishes on the admitted combinations.

**From $\mathcal K_{m-1}$ to $\mathcal K_m$.** It is enough to approximate one completed product
$P=T(O_1\cdots O_m)(h)$ with support in $\mathcal U$, beside given products $W_i$, by linear combinations of products
with supports in $\mathcal U$ in which each factor has at most $m-1$ fields. Then for $P=P_1\cdots P_k$ choose
neighborhoods with disjoint closures of the supports of the factors. Replace the factors with $m$ fields one after the
other, each time beside the others and the $W_i$. After $k$ steps use $\mathcal K_{m-1}$.

*Near the diagonal.* Let $\chi\in C_c^\infty(|y|<\varrho_0)$ with $\sum_{o\in\Lambda_q}\chi((x-o)/a_q)=1$, and let
$\tilde\chi\in C_c^\infty$ be one for $|y|\le\varrho_0+1$. Put
$$
     \Theta_q(x_1,\dots,x_m)=\sum_{o\in\Lambda_q}\chi\Big(\frac{x_1-o}{a_q}\Big)\prod_{i=2}^m\tilde\chi\Big(\frac{x_i-o}{a_q}\Big) .
$$
If $|x_i-x_1|\le a_q$ for all $i$, then $\Theta_q=1$. $h\Theta_q$ is a sum over at most $CM_{0,q}^4$ centers $o$ of
functions $h^{(o)}(y_1,\dots,y_m)$ of $y_i=(x_i-o)/a_q$, with bounds on all derivatives that do not depend on $o$ and
$q$. Expand each of them in a Fourier series on a box and multiply by a fixed cutoff. So
$$
     h^{(o)}(y)=\sum_{\mathbf n}c^{(o)}_{\mathbf n}\prod_{i=1}^m\varphi_{i,\mathbf n}(y_i),\qquad |c^{(o)}_{\mathbf n}|\le C_K(1+|\mathbf n|)^{-K}\ \text{ for each }K ,
$$
where the $\varphi_{i,\mathbf n}$ are exponentials times the cutoff. For $|\mathbf n|\le cM_{0,q}$ they obey (9). By
Limits §4 the norm $\|[T(O_1\cdots O_m)(h')W_i]\|$ is at most a constant times a fixed $C^r$ norm of $h'$ in physical
units, for $h'$ with support in a compact part of $\mathcal U^m$. So the terms with $|\mathbf n|>cM_{0,q}$ contribute
$O(M_{0,q}^{-1})$ if $K$ is large. The other ones are at most $M_{0,q}^{C_8}$ terms, including the centers, with $C_8$
independent of $\varpi$. To each of them apply §§2 and 3. By (11) $T(O_1\cdots O_m)(\prod\varphi_{i,\mathbf n,o})$ is
$X_o$ minus products in which each factor has at most $m-1$ fields. Their supports are in $\mathcal U$ for large $q$.
So by (16)
$$
        [T(O_1\cdots O_m)(h\Theta_q)W_i]=[E^{(1)}_qW_i]+O\big(M_{0,q}^{\,C_8+C_5-\varpi}\big)+O(M_{0,q}^{-1})
$$
with a combination $E_q^{(1)}$ of the admitted kind. Fix $\varpi\ge C_8+C_5+1$. This is possible since $C_5$ and $C_8$
do not depend on $\varpi$.

*Away from the diagonal.* Fix $q$. On the support of $h(1-\Theta_q)$ some $|x_i-x_1|$ is at least $a_q$. Then there
is a set $B$ with $\varnothing\ne B\ne\mathbf m$ such that all $|x_i-x_j|$, $i\in B$, $j\notin B$, are at least
$a_q/m$: join two points if their distance is less than $a_q/m$, and let $B$ be a connected component. If there were
one component only, $|x_i-x_1|$ would be less than $a_q$. So a smooth partition of unity gives
$h(1-\Theta_q)=\sum_Bh_B$, with $x_B$ and $x_{B^c}$ at distances of at least $a_q/2m$ on $\operatorname{supp}h_B$.
$h_B$ is a limit in $C^r$ of finite sums of functions $\prod_i\varphi_i(x_i)$ with small supports for which the unions
of the supports for $i\in B$ and for $i\notin B$ have a positive distance. For such functions
$$
      T(O_1\cdots O_m)\big(\textstyle\prod\varphi_i\big)=\pm T(O_B)(\varphi_B)\,T(O_{B^c})(\varphi_{B^c})
$$
by the factorization of separated groups in Limits §1 and Translations §2. Both factors have at most $m-1$ fields.

So $[PW_i]$ is approximated for all $i$ up to $O(M_{0,q}^{-1})$ by combinations of the admitted kind. Let
$q\to\infty$. $\square$

**Corollary 1.** (a) Take $W=1$. (b) Let $W$ be a product and $\mathcal U'$ a neighborhood of its support with a
positive distance from $\mathcal U$. By the theorem there are combinations $E_k$ of lower words in $\mathcal U'$ with
$\omega(CE_k)\to\omega(CW)$. The left sides are zero. The last statement is this for $C=\overline O(V;g)$, by the
definition of $\mathcal N_{\bar w}$, since $\omega(C)=0$. It is also in Field equations, Theorem 1. $\square$

## 5. Proofs of Theorems 2–5

**Theorem 2.** (a) The proof of Theorem 1 holds for each oriented coordinate plane. With $W=1$ it gives the first
statement. For $a=e_4$ use Corollary 1 (a). (b) $P_{e_4}\mathcal H^{e_4}$ is the closed span of the words of the
images of the older current multiplet. This is $\mathcal H$ by Generation, Theorem 2 (b) and Corollary 2. So
$P_{e_4}=1$ by (a). The other axes follow with the proper signed permutations, which map products to products and
words to words, preserve $\omega$ and the dimension of the fields, and with which $P_a$ is defined in Outer. The
functional of Selection is one of those of Generation: Selection §2 includes the requirements of Generation at each
order of the schedule. Theorem 1 holds for each of them.

$H$ and $\mathbf P$ are the generators of the translations of the products on both sides, and $e^{-tH}$ and
$e^{-\mathrm i\mathbf y\cdot\mathbf P}$ agree on words. For the charges Positive energy §3 shows that the closed rows
on $\mathcal H^{e_4}$ are reduced by $P_{e_4}$, with the old charges on its range. Now $P_{e_4}=1$. Theorem 5 shows
this again. For the group let $K$ and $K'$ be the generators of the boosts in one direction in Generation, Corollary
2, and in Lorentz. For a word $F$ of images of fields of the older current multiplet with supports in a cone
$x_4>c|\mathbf x|$ and small $|t|$ both $e^{-tK}[F]$ and $e^{-tK'}[F]$ are the class of the rotated word: Lorentz uses
the products of Covariance, which are the same for single fields and factor on separated groups, so nothing is changed
for separated words. This agreement is also stated at the end of Lorentz §4. The functions
$t\mapsto e^{-tK}[F]$ and $t\mapsto e^{-tK'}[F]$ have continuations to a strip around the imaginary axis. So
$e^{\mathrm isK}[F]=e^{\mathrm isK'}[F]$ for all real $s$. These $[F]$ are total: if $\psi$ is orthogonal to them,
then $\langle\psi,e^{-tH}[F]\rangle=0$ for each such word $F$ in $x_4>0$ and all large $t$, so for all $t\ge0$, and
these words are total by Generation. So $K=K'$. The same holds for the rotations of space, without a continuation.
$\square$

**Corollary 2.** $\mathcal D_\infty$ is defined by $H$. It contains the classes of all products by Theorem 5. The rest
is (2). $\square$

**Theorem 3.** *The vectors.* Fix a basis of each $V_w$, a list $O_1,\dots,O_m$ of basis fields, a compact box
$B_0\subset(\{x_4>0\})^m$, and $\chi\in C_c^\infty((\{x_4>0\})^m)$ with $\chi=1$ near $B_0$ and support in the interior
of a larger box $B$. Let $e_{\mathbf n}$, $\mathbf n\in\mathbb Z^{4m}$, be the exponentials on $B$, and
$u_{\mathbf n}=[T(O_1\cdots O_m)(\chi e_{\mathbf n})]\in\mathcal H$. By Limits §4 and Translations §3 there are $C,r$
with $\|[T(O_1\cdots O_m)(h)]\|\le C|h|_{C^r}$ for all $h$ with support in $\operatorname{supp}\chi$. So
$\|u_{\mathbf n}\|\le C(1+|\mathbf n|)^r$, and
$$
     \int\sum_{\mathbf n}(1+|\mathbf n|)^{-2r-4m-1}\,\|u_{\mathbf n,\lambda}\|^2\,d\mu(\lambda)<\infty
$$
for the parts $u_{\mathbf n,\lambda}$ of $u_{\mathbf n}$. So
$\|u_{\mathbf n,\lambda}\|\le C_\lambda(1+|\mathbf n|)^{r+2m+1}$ for almost every $\lambda$. For $h\in C_c^\infty$
with support in $B_0$ one has $h=\sum_{\mathbf n}\hat h_{\mathbf n}\,\chi e_{\mathbf n}$ with
$|\hat h_{\mathbf n}|\le C_k(1+|\mathbf n|)^{-k}|h|_{C^k}$ for each $k$. Put
$[T(O_1\cdots O_m)(h)]_\lambda=\sum_{\mathbf n}\hat h_{\mathbf n}u_{\mathbf n,\lambda}$. The series converges for
almost every $\lambda$ for all $h$ at once, and it is linear and continuous in $h$. Its integral is
$[T(O_1\cdots O_m)(h)]$, since the series for this vector converges too. Take the union of the exceptional sets for
the countably many lists and for a sequence of boxes that exhausts the half space. Two boxes give the same vectors:
for $h$ in a countable set that is dense in all $C^k$ norms both are parts of one vector, and then use the
continuity. By the factorization in §1 this defines $[P]_\lambda$ for all products. For a countable dense set of $h$
identities between vectors of $\mathcal H$ hold for the parts for almost every $\lambda$, and they extend to all $h$
if both sides are continuous. We use this several times. For example
$e^{-tH_\lambda-\mathrm i\mathbf y\cdot\mathbf P_\lambda}[P]_\lambda=[T_{(t,\mathbf y)}P]_\lambda$ for $t\ge0$, first
for rational $t,\mathbf y$.

*(a)* The invariance under $s$ and under translations holds because $\Omega_\lambda$ is invariant.
$\int\omega_\lambda\,d\mu=\omega$ is clear. For (3) let $P,P'$ have their supports in $0<x_4<\sigma$ with
$\sigma\in a_0\mathbb N$. We show for all $\widehat z\in\mathcal Z$
$$
           \langle[P],\widehat z\,[P']\rangle=\big\langle\widehat z^{\,*}\Omega,\,[T_{\sigma e_4}((\theta P)P')]\big\rangle .                                    \tag{17}
$$
*Words with ordered times.* Let $P=E$ and $P'=E'$ be words of lower fields in which the supports of the factors are in
disjoint slabs $s_j<x_4<s_j'$. Then $[E]=C\Omega$ and $[E']=C'\Omega$, where $C$ and $C'$ are compositions of the
bounded operators (1a) of Sectors and of operators $e^{-tH}$, with the total length $\sigma$. By the adjoint given
there $[T_{\sigma e_4}((\theta E)E')]=C^*C'\Omega$. $C$ and $C'$ commute with $\widehat z$. So both sides of (17) are
$\langle\Omega,\widehat z\,C^*C'\Omega\rangle$.

*Words.* For general words $E,E'$ of lower fields $(\theta E)E'$ is a word too. By Operators, Lemma 2 (c), all these
classes are integrals of the profiles against vectors that depend on the points, and that are bounded on the supports,
since the points have positive distances. So the points with $|x_i^4-x_j^4|<\delta$ for a pair $i\ne j$ in $E$ or in
$E'$ contribute $O(\delta)$ to the classes on both sides. The remaining profiles are limits, in the $L^1$ norm, of
sums of profiles of words with ordered times. So (17) holds.

*Products.* Let $E$ be a word and $P'$ a product. By Theorem 1 with the planes $x_4=0$ and $x_4=-\sigma$ there are
combinations $E_k'$ of lower words with $[E'_k]\to[P']$ and
$[T_{\sigma e_4}((\theta E)E_k')]\to[T_{\sigma e_4}((\theta E)P')]$. So (17) holds for $E$ and $P'$. Now let $P$ be a
product too. By Theorem 1 for the product $\theta P$, with the plane $x_4=0$, above which is $x_4<0$ here, and the
plane $x_4=-\sigma$ with $P'$ as the other factor, there are $E_k$ with $[\theta E_k]\to[\theta P]$ in the space of
the first plane and $[T_{\sigma e_4}((\theta E_k)P')]\to[T_{\sigma e_4}((\theta P)P')]$. The supports of the
$\theta E_k$ are in an open set around that of $\theta P$ between the two planes. By the sign of $\theta$ in §1 and
the graded symmetry the norm of $[\theta F]$ for the plane with this orientation is the norm of $[F]$ in $\mathcal H$.
So $[E_k]\to[P]$, and (17) holds.

(17) says that
$\int z(\lambda)\,\langle[P]_\lambda,[P']_\lambda\rangle\,d\mu=\int z(\lambda)\,\omega_\lambda((\theta P)P')\,d\mu$
for all $z\in L^\infty(\Lambda,\mu)$. So (3) holds almost everywhere for each pair, then for a countable dense set of
pairs, and then for all by continuity.

*(b)* By (3) the left side of (4) is the limit of
$\langle[\theta P]_\lambda,e^{-v_4H_\lambda-\mathrm i\mathbf v\cdot\mathbf P_\lambda}[P']_\lambda\rangle$. It is
enough to consider sequences with $v_4\to\infty$ or with $v_4\to t<\infty$, $|\mathbf v|\to\infty$. In the first case
$e^{-v_4H_\lambda}$ tends strongly to the projection to $\ker H_\lambda$. By $H_\lambda\ge|\mathbf P_\lambda|$ this
kernel consists of invariant vectors, that is of the multiples of $\Omega_\lambda$. In the second case
$e^{-v_4H_\lambda}[P']_\lambda$ converges in norm, and the first formula in (5) of Sectors gives the limit. The result
is $\langle[\theta P]_\lambda,\Omega_\lambda\rangle\langle\Omega_\lambda,[P']_\lambda\rangle$. By (3) for the pairs
$(\theta P,1)$ and $(1,P')$ this is $\omega_\lambda(P)\,\omega_\lambda(P')$.

*(c)* By Theorem 5 $[P]\in D(Q_\alpha)$ and $Q_\alpha[P]=[\mathsf q_\alpha P]$. For $h$ with support in $B_0$ take one
$f\in C_c^\infty(x_4>0)$ that is one near the positions in $B_0$.
$\mathsf q_\alpha T(O_1\cdots O_m)(h)=J_{\mu\alpha}(\partial_\mu f)\,T(O_1\cdots O_m)(h)$ is a product, since
$\operatorname{supp}\partial f$ is away from these positions. So its parts are continuous in $h$.
$Q_\alpha=\int^\oplus Q_{\alpha,\lambda}$. So (7) holds in almost every sector for a countable dense set of
$h$. It extends to all $h$, because $Q_{\alpha,\lambda}$ is closed. The same holds for the other operators. The last
statement is $\langle\Omega_\lambda,Q_{\alpha,\lambda}[P]_\lambda\rangle=0$, since
$Q_{\alpha,\lambda}^*\Omega_\lambda=0$.

*(d)* There is a countable set of products whose classes are total in $\mathcal H$. Then their parts are total in
$\mathcal H_\lambda$ for almost every $\lambda$. For combinations $F$ of products in $x_4>0$ write $[F]_\lambda$ for
the sum of the parts. By (3) $0\le s\,\omega'((\theta F)F)\le\omega_\lambda((\theta F)F)=\|[F]_\lambda\|^2$. So there
is a bounded operator $A$ on $\mathcal H_\lambda$ with $0\le A\le1/s$ and
$\omega'((\theta F)F')=\langle[F]_\lambda,A[F']_\lambda\rangle$. The translations by $t\ge0$ in time satisfy
$\theta T_{te_4}=T_{-te_4}\theta$, so the invariance of $\omega'$ gives $Ae^{-tH_\lambda}=e^{-tH_\lambda}A$, and in the
same way $A$ commutes with the translations of space. Hence $A\Omega_\lambda$ is invariant, and it is a multiple of
$\Omega_\lambda$ by Sectors, Theorem 3 (c). The factor is $\omega'(1)=1$. So
$\omega'(F')=\langle A\Omega_\lambda,[F']_\lambda\rangle=\omega_\lambda(F')$ for products $F'$ in $x_4>0$, and for all
products by translation. $\square$

**Theorem 4.** The fluxes do not depend on $f$, by Corollary 1 (b): two choices differ by fields of $\mathcal N$, with
a profile whose support is away from $P$ and $W$. For $\mathsf m_{\rho\sigma}$ use (8) of Symmetry.

(a) For lower words $E,E'$ with disjoint supports $\omega(\mathsf p_\nu E\,E')=-\omega((\partial_\nu^{\rm tot}E)E')$
by Symmetry, Lemma 1. Approximate $W$ by combinations of lower words beside the two products
$\Theta_{\mu\nu}(\partial_\mu f)E$ and $\partial_\nu^{\rm tot}E$. This gives
$\omega(\mathsf p_\nu E\,W)=-\omega((\partial_\nu^{\rm tot}E)W)=\omega(E\,\partial_\nu^{\rm tot}W)$. The last step is
translation invariance of $\omega$ for products, by Translations §3. Now approximate $P$ by lower words beside
$\Theta_{\mu\nu}(\partial_\mu f)W$ and $\partial_\nu^{\rm tot}W$. So
$\omega(\mathsf p_\nu P\,W)=\omega(P\,\partial_\nu^{\rm tot}W)=-\omega((\partial_\nu^{\rm tot}P)W)$. No limit is taken
in a differentiated approximating word: the derivative of $E$ is replaced by that of $W$ before $E$ tends to $P$. This
is why the two steps are needed.

(b) Let $f=1$ near a neighborhood $\mathcal U$ of the support of $P$, and let $E_k$ be combinations of lower words in
$\mathcal U$ that approximate $P$ beside the field $J_{\mu\alpha}(\partial_\mu f)$. Then
$\omega(\mathsf q_\alpha P)=\lim\omega(\mathsf q_\alpha E_k)=0$ by Symmetry, Theorem 2 (a), and since the current is
centered. The other fluxes are treated in the same way. For the last statement let $f$ and $f'$ be one near the
supports of $P$ and $W$, with disjoint supports. Then $f+f'$ is an admitted function for $PW$. $\square$

**Theorem 5.** Let $P$ have its support in $\mathcal U$, with the closure of $\mathcal U$ compact in $x_4>0$. Let
$f\in C_c^\infty(x_4>0)$ be one near the closure of $\mathcal U$. By Theorem 1 there are combinations $E_k$ of lower
words in $\mathcal U$ with $[E_k]\to[P]$ and $[J_{\mu\alpha}(\partial_\mu f)E_k]\to[J_{\mu\alpha}(\partial_\mu f)P]$.
By Symmetry, Theorem 4 (a), $[E_k]\in D(Q_\alpha)$ and $Q_\alpha[E_k]=[\mathsf q_\alpha E_k]$. $Q_\alpha$ is closed.
So $[P]\in D(Q_\alpha)$ and $Q_\alpha[P]=[\mathsf q_\alpha P]$. The formula for $Q_\alpha^*$ follows in the same way.
$\mathsf q_\alpha P=J_{\mu\alpha}(\partial_\mu f)P$ is itself a product with support in $x_4>0$, since
$\operatorname{supp}\partial f$ is away from $\mathcal U$. So $Q_\alpha\mathcal D^{\rm c}\subset\mathcal D^{\rm c}$. For
$H$ and $\mathbf P$ use $e^{-tH}[P]=[P_{te_4}]$ and the derivative at $t=0$, which is a class of the same kind by the
bounds of Limits §4 and, for the corrected scalars, Translations §3. The form is positive on products with
coincidences by Translations §4. $\square$

## 6. What this gives and what it does not

* **D08, D09.** The Hilbert space of all completed products of local fields is the closed span of the separated words
  of the fields of dimension at most $\frac92$. The [scope note](overlap_full_action_scope_dec26.md) of PR 981, blob
  **da65ecf42583402346574629e568ce28198f1bcf**, leaves open on the enlarged space the full preservation in D11, graded
  spacelike locality, and real-time energy bounds for all physical fields. By Corollary 2 the last two hold for the
  local polynomial fields. D11 and fields outside of these polynomials are not treated.
* **D12.** The same note asks for extremality on the larger algebra, for the inheritance by a chosen pure component,
  and for its infrared conditions. For the products of local fields Theorem 3 gives the first for almost every sector.
  For the second one has to choose the sector in the set of full measure of Theorem 3. If the selection of D12 is
  used, in [the adopted form](np-D12-supported-selection-adoption-dec27.md), blob
  **f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5**, this set has to be intersected with the good set there **before** the
  vector for the sector is chosen. [The D12 supplement](np-D12-central-sector-selection-boundary-dec27.md), blob
  **b9eca4d02f930e260e222476bee81e28c995c7cc**, allows this in its §1: further countable tests can be added to its
  good set. The choice needs the repair in
  [PR 982](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/982). The infrared
  conditions are those of §2 of the supplement. They are statements on the space $\mathcal H_\lambda$ and need no
  change.
* **F01, F05, F06.** The statements on localized charges and commutators in Operators and Sectors hold on the same
  space on which PR 981 has the closed charges, and the classes of all products are in the domain of the charges.
* **D06.2, E15.2, E16.2.** (5)–(7) are a second proof of the global identities on all coinciding products. By Theorem
  1 it is enough to test a linear relation between products of one region beside separated lower words outside of it.
  The separated values do not determine the coinciding products: these can be changed by local terms on the diagonals,
  as in Covariance of PR 981.

Not shown:

* any statement on the contact terms, or a covariant choice of the products. For these see Contacts, Ward and
  Covariance of PR 981;
* a real-time operator for a completed product with coincidences. The real-time fields are those of the single local
  fields;
* positivity of $\omega_\lambda$ at the planes of the other axes, its covariance under rotations for coinciding
  products, and clustering of $\omega_\lambda$ for coinciding products whose times overlap. For $\omega$ itself see
  Spacetime (4) of PR 981;
* the convergence (10) of Operators for localized charges on the classes of coinciding products, and the exchange of
  joint limits of localized charges with all real-time operations;
* sources with the measured links or the elementary letters of the lattice, background fields, and the matching with
  the original lattice current at the cutoff;
* a rate in (1) that is uniform in the number of fields;
* Theorem 1 with centered auxiliary observations among the $W_i$ or in $P$, and all identities at a finite cutoff or
  period;
* the vacuum energy. (2), Theorem 3, (6) and (7) use that it is zero. Selection and Symmetry, Proposition 1, give this
  for suitable sequences and almost every coupling in an interval;
* a mass gap, or the number of the sectors.

No gate is closed here, and no grade is proposed.

## 7. Finite check

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_schedule_coinciding_words_dec26.py

[The checker](check_overlap_schedule_coinciding_words_dec26.py) makes $760$ comparisons in exact arithmetic. It tests

* the subtraction in (10) and (11) in a free model on the line, for up to three labels of which two are at one point,
  with arbitrary contractions. The vectors $d_I$ are determined one after the other by the vanishing of the readings
  through the order $\varpi$. Then the sum (11) has readings above $\varpi$ only, while the coinciding product alone
  has lower ones. All labels are even here, so the signs in (11) and the orders $\varpi+\frac12$ are not tested. The
  same sums are then evaluated in a second way, without the reading at a common center: the letters of each label are
  the derivatives of a random polynomial at the point of this label, and all lengths are multiplied by $\lambda$. Then
  $X$ has no power of $\lambda$ through the order $\varpi$. This does not use the Taylor coefficients of the first
  way;
* the exponents (15);
* the cut away from the diagonal in §4, for chains of points with steps just below $a_q/m$. A larger threshold for the
  steps is the control;
* the analogue of (5) and (6) for the rotation symmetry of two components in a Gaussian chain. The current is read on
  the two links that surround a cluster with coincidences. Chains in which the symmetry is broken inside or outside of
  the cluster are the controls.

It tests no estimate of the packets, and neither Lemmas 1 and 2 nor Proposition 1. The two limits in the proof of (5),
the moments, Theorems 2, 3 and 5 and the signs for odd products are not tested by it. The second reader tested the
sign $\mp$ in the last statement of Theorem 4 (b) for one odd charge, with a program of its own, in a supersymmetric
chain.

## 8. Review

Two separate agents of the author's model family read this note. This is an AI review inside one model family and not
a cross-family review.

* *First reader, §§2–4.* No broken step. Three gaps: the start of the induction in §4 used words with coincidences in
  the $W_i$ although Generation has separated words there; the number of derivatives $\mathsf R$ was not defined from
  the fields alone; $\theta_I$ was out of its range for many labels. There were seven smaller points. All were repaired
  and read again. Then the reader checked Theorem 1 for several planes. It is right. The reason given for the common $E$
  in Generation was replaced, and three sentences on the planes were made precise.
* *Second reader, §§1, 5–7.* No error in the arguments of the first version, but one false statement: in the last part
  of Theorem 4 the condition on the support of $f$ was missing. The first checker had more than a thousand comparisons
  that could not fail. They were removed. Theorems 2 and 3 and Corollary 2 were read in the present version. They were
  found right as stated, with these points, which are repaired: extremality was claimed without a proof (now Theorem 3
  (d)); the choice of a sector and its infrared conditions were not separated; Contacts of PR 981 was cited where it is
  not needed; the limits of (4) were not stated. Theorem 3 (d) follows the argument proposed by this reader.
* The author replaced one own step in the proof of (17) that needed regularity near equal times.
* The last repairs of this first version, among them Theorem 3 (d), follow the proposals of the second reader. The
  reader has not read them again.
* *A reader of another model family* (OpenAI, [review
6518015287](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/985#pullrequestreview-6518015287)
  of the first published version, also an AI review) accepts Theorems 1 and 2 conditional on the packets. It asked for
  four things. They are done in this version: the common factor $M_{0,q}^{A|I|}$ is taken out before the induction for
  the mixed sets, with the reference levels of the single groups (Lemma 1, (12a)); the start $\mathcal K_1$ uses the
  bound (17a) of Generation, with each factor of $W$ as one group; the cancellation of the numbers is written out
  ((15a), (16a)); and the checker has a second evaluation. A common error in the Taylor coefficients of the first
  evaluation, which the first checker did not see, is now found. The reader also notes that the choice of a sector for
  D12 has to be made in the smaller set of full measure. This is in §6. The new text has not been read by the reader.

The review by the other model family names Theorems 1 and 2. A reading of Theorem 3 by another family is still asked
for.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
