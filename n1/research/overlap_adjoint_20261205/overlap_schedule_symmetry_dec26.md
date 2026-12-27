# Supersymmetry and rotations act on the local fields of every dimension

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, E11, E12.2, E14.2, E15.2, F01, F05 and F06.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **eb2a81264ab93037393f313f37a5b88426ff5632**. Use

* [Schedule generation](overlap_schedule_generation_dec26.md), blob **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**, here
  called *Generation*,
* [Schedule short distance](overlap_schedule_short_distance_dec26.md), blob **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**,
  here called *Short*,
* [Columns §§1–4](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
* [Schedule field equations, Theorem 1](overlap_schedule_field_equations_dec26.md), blob
  **674823e519b703f01a1f50f78ac91f3258a65b38**,
* [Older fields §§4–5](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**,
* [Higher action §§1, 5](overlap_higher_action_dec26.md), blob **291da9587c301e16e86a6a5c23bbd411f8a86413**,
* [Higher projection (7), (11)](overlap_higher_projection_dec26.md), blob **b10f9f6848ef295404d57761261cc4d8e24e401d**,
* [Cubic rotations, Theorem 1](overlap_cubic_rotations_dec26.md), blob **761076e776bd379ccd248d98130a9c9072e2fe91**,
* [Both deletions (7)](overlap_composite_contacts_dec25.md), blob **02e29204efe6f5ff3735143eb36d3046fb870056**,
* [Physical charges, Lemma 1](overlap_physical_charges_dec25.md), blob **3748d6370edb846beba2f360eb611057151418b2**,
* [Supercharge action §3](overlap_supercharge_action_dec25.md), blob **407b0cef3ceed85256150d3a01715276e270ec4a**,
* [Reflection §5](overlap_schedule_reflection_dec26.md), blob **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**,
* [Forward cone §5](overlap_forward_cone_dec26.md), blob **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**,
* [Rotations §6](overlap_rotations_dec26.md), blob **85f13a2f3805d247d5966581607b14f31523f1a6**,
* [Algebra, Theorem 2 and §8](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**,
  and for Proposition 1
* [Vacuum energy §§5–7](overlap_vacuum_energy_zero_dec26.md), blob **d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**,
* [Common §1](overlap_schedule_common_dec26.md), blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
* [Limits §1](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Original trajectory §1](overlap_antiperiodic_common_dec25.md), blob **7b906167516995dad0b39bbe0d74309ae5ea4eb4**, and
* [Original target §2](overlap_division_target_dec24.md), blob **6936a3f4221a396b3ca9ba879d862c113940fb99**.

The common schedule has the gauge-invariant local fields of every dimension. The supercurrents and the stress tensor
were known to act on those of dimension at most $4$ and $\frac92$. Here this is shown for all of them.

* The flux of a supercurrent around a field of dimension $w$ is a field of dimension at most $w+\frac12$, up to a
  number that is zero if the vacuum energy is zero. The flux of the stress tensor gives the derivative, and the flux
  of its moment gives a rotation of the field (Theorem 1).
* If the vacuum energy is zero, all correlations of separated local fields are covariant under $\mathrm{Spin}(4)$ and
  satisfy the supersymmetry identities. The maps on the fields satisfy the supersymmetry algebra (Theorem 2).
* At short distance the maps tend to those of the free vector multiplet, up to one phase. So the fields of each
  dimension have the spins of the free fields (Theorem 3).
* The charges and the Poincaré group act on the vectors of all words of local fields by the same formulas (Theorem 4).
* The vacuum energy **is** zero on common schedules for almost every coupling in an interval, if the periods are
  selected first (Proposition 1). Older fields and Generation had this as an open hypothesis.

The method is short. Put a thin shell of the current around a thin piece of the field. By Generation such a product is
a thin field of dimension at most $w+\frac12$, up to a remainder that decays like a field of one dimension more. The
sum over the pieces is a field of dimension at most $w+\frac12$ up to a power of the thickness. The space of these
fields has finite dimension. So the limit is again a field, and no coefficient has to be computed. The pieces of lower
dimension in the thin field itself are too large for this. They are removed first and treated by induction.

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes.
$m=0$. No grade is changed here.

## 1. Statements

**Fields.** Let $\omega=\omega_\infty$ be the functional of Generation §1. $\mathcal V_{\bar w}$ is the space of Short
§1 for a dimension $\bar w$ in one parity, with the elements $V=(v_{w,\gamma})$, $w+|\gamma|\le\bar w$. The field
$O(V;g)=\sum O(v_{w,\gamma};\partial^\gamma g)$ is centered to $\overline O(V;g)=O(V;g)-\omega(O(V;g))$. Let
$Ve_\nu\in\mathcal V_{\bar w+1}$ be the element with $\overline O(Ve_\nu;g)=\overline O(V;\partial_\nu g)$. A *word*
is a product of centered fields with supports at positive distances from each other. It is a *lower word* if the
dimensions are at most $\frac92$. Let $\mathcal N_{\bar w}\subset\mathcal V_{\bar w}$ be the space of all $V$ with
$\omega(\overline O(V;g)W)=0$ for all $g$ and all words $W$ away from $\operatorname{supp}g$. It is the space
$\mathcal N$ of Field equations. By Generation, Corollary 1 (b), it is enough to use lower words $W$. Put
$$
       \mathcal Q_{\bar w}=\mathcal V_{\bar w}/\mathcal N_{\bar w} .
$$
The tests are the same for all $\bar w$. So $\mathcal Q_{\bar w-1}\subset\mathcal Q_{\bar w}$, and $e_\nu$ is defined
on these spaces. An element is identified with its field here. In Short the coordinates of $\mathcal V_{\bar w}$
belong to a reference level $r$ that depends on $\bar w$. A change of $r$ is a fixed invertible matrix, by Short §1
and (7) of Columns. It does not raise $w+|\gamma|$ and commutes with $e_\nu$. In each argument we use one $r$ for all
dimensions that occur.

**Currents.** $J_{\mu\alpha}$, $\bar J_{\mu\dot\alpha}$ and the symmetric $\Theta_{\mu\nu}$ are the images under the
map $r$ of Older fields of the older conserved currents and of the stress tensor of Higher action §5. They are given
by elements of $V_{7/2}$ and of $\mathcal V_4$, and they are centered. $a>0$ and $t^\nu_{\alpha\dot\alpha}$ are the
constants there.

**Fluxes.** Let $E$ be a product of fields, and let $f\in C_c^\infty$ be one near the supports of $E$, with a support
away from the other factors of a word. Repeated indices are summed. Put
$$
 \begin{aligned}
  \mathsf q_\alpha E&=J_{\mu\alpha}(\partial_\mu f)E,\qquad \bar{\mathsf q}_{\dot\alpha}E=\bar J_{\mu\dot\alpha}(\partial_\mu f)E,\qquad
  \mathsf p_\nu E=\Theta_{\mu\nu}(\partial_\mu f)E ,\\
  \mathsf m_{\rho\sigma}E&=\big[\Theta_{\mu\sigma}(x_\rho\partial_\mu f)-\Theta_{\mu\rho}(x_\sigma\partial_\mu f)\big]E,\qquad
  L_{\rho\sigma}=x_\rho\partial_\sigma-x_\sigma\partial_\rho\quad(\rho\ne\sigma).
 \end{aligned}                                                                                                                             \tag{1}
$$
They do not depend on $f$ beside other fields, by Lemma 1.

**Theorem 1.** *Nothing is assumed on the vacuum energy. For each $\bar w$ there are unique linear maps
$\mathsf Q_\alpha,\bar{\mathsf Q}_{\dot\alpha}:\mathcal Q_{\bar w}\to\mathcal Q_{\bar w+1/2}$ and
$\Sigma_{\rho\sigma}:\mathcal Q_{\bar w}\to\mathcal Q_{\bar w}$ such that for all $V\in\mathcal V_{\bar w}$, all $g$
and all words $W$ away from $\operatorname{supp}g$*
$$
 \begin{aligned}
   \omega(\mathsf p_\nu\overline O(V;g)\,W)&=-\omega(\overline O(V;\partial_\nu g)\,W),\\
   \omega(\mathsf q_\alpha\overline O(V;g)\,W)&=\omega(\overline O(\mathsf Q_\alpha V;g)\,W)+c_\alpha(V;g)\,\omega(W),\\
   \omega(\mathsf m_{\rho\sigma}\overline O(V;g)\,W)&=\omega(\overline O(\Sigma_{\rho\sigma}V;g)\,W)-\omega(\overline O(V;L_{\rho\sigma}g)\,W)
                 +c_{\rho\sigma}(V;g)\,\omega(W) ,
 \end{aligned}                                                                                                                             \tag{2}
$$
*and the mirror of the second line. The numbers $c$ are the values of the left sides for $W=1$. The maps for different
$\bar w$ agree on the smaller spaces. If $e=0$, then $\mathsf Q_\alpha$, $\bar{\mathsf Q}_{\dot\alpha}$ on the fields
of dimension at most $4$, and $\Sigma_{\rho\sigma}$ on those of dimension at most $\frac92$, are the older maps
carried over by $r$, that is the maps of Older fields, Corollary 3 (c), and the $\Sigma$ of Cubic rotations (3).*

**Theorem 2.** *Let the vacuum energy $e$ of the older functional on the same sequences be zero.*

* *(a) If $f=1$ near all supports of a word $F$, then
  $\omega(\mathsf q_\alpha F)=\omega(\bar{\mathsf q}_{\dot\alpha}F)=\omega(\mathsf p_\nu F)=\omega(\mathsf m_{\rho\sigma}F)=0$.
  So the numbers $c$ in (2) are zero, and*
$$
       \sum_i\pm\,\omega\big(\overline O(V_1;g_1)\cdots\overline O(\mathsf Q_\alpha V_i;g_i)\cdots\overline O(V_n;g_n)\big)=0                          \tag{3}
$$
  *with the sign for moving $\mathsf Q_\alpha$ past the odd fields on its left, and the same for
  $\bar{\mathsf Q}_{\dot\alpha}$.*
* *(b) There is a continuous representation $D$ of $\mathrm{Spin}(4)$ on each $\mathcal Q_{\bar w}$ with the
  generators $\Sigma_{\rho\sigma}$, $D(-1)=(-1)^b$ on parity $b$, and for all words and all $u\in\mathrm{Spin}(4)$*
$$
     \boxed{\ \omega\Big(\prod_i\overline O\big(D(u)V_i;g_i\circ u^{-1}\big)\Big)=\omega\Big(\prod_i\overline O(V_i;g_i)\Big)\ } .                  \tag{4}
$$
* *(c) On the spaces $\mathcal Q_{\bar w}$*
$$
 \boxed{\ \{\mathsf Q_\alpha,\mathsf Q_\beta\}=\{\bar{\mathsf Q}_{\dot\alpha},\bar{\mathsf Q}_{\dot\beta}\}=0,\qquad
         \{\mathsf Q_\alpha,\bar{\mathsf Q}_{\dot\alpha}\}=-a\,t^\nu_{\alpha\dot\alpha}\,e_\nu\ }                                                   \tag{5}
$$
  *and $[\Sigma_{\rho\sigma},\mathsf Q_\alpha]=(\mathsf S_{\rho\sigma}\mathsf Q)_\alpha$ with the spinor matrices of
  Algebra (39), and the mirror. The minus sign in (5) is that of
  $\overline O(\partial_\nu v;g)=-\overline O(v;\partial_\nu g)$.*

**The free vector multiplet.** Let $X_\alpha,\bar X_{\dot\alpha}$ and $F_{\alpha\beta},\bar F_{\dot\alpha\dot\beta}$
be the components of the free gluino and curvature in two-component notation. The only contractions at different
points are $X$ with $\bar X$ and $F$ with $\bar F$. $\mathcal V_{\bar w}/\mathcal N^0$ is the space of invariant
polynomials of dimension at most $\bar w$ in their jets modulo the free equations. Let
$\mathsf Q^0_\alpha,\bar{\mathsf Q}^0_{\dot\alpha}$ be the derivations with
$$
 \mathsf Q^0_\alpha X_\beta=k_1F_{\alpha\beta},\quad \mathsf Q^0_\alpha\bar F_{\dot\alpha\dot\beta}=k_2\,\partial_{\alpha\dot\alpha}\bar X_{\dot\beta},\quad
 \mathsf Q^0_\alpha\bar X=\mathsf Q^0_\alpha F=0,\qquad
 \{\mathsf Q^0_\alpha,\bar{\mathsf Q}^0_{\dot\alpha}\}=a\,t^\nu_{\alpha\dot\alpha}\partial_\nu ,                                                     \tag{6}
$$
and the mirror for $\bar{\mathsf Q}^0$. $\partial_{\alpha\dot\alpha}\bar X_{\dot\beta}$ is symmetric in the dotted
indices by the free equation. The nonzero numbers $k_1,k_2$ depend on the normalization of the letters. $\Sigma^0$ is
the natural infinitesimal rotation of the jets.

**Theorem 3.** *Let $I_q$ be the change from the free coordinates at the scale $a_q$ to those of
$\mathcal V_{\bar w}$, that is $O(I_qV;f)=O^{[q]}(E_qV;f)$ with $E_q$ of Short (8). By (4) of Short
$I_q=a_r^{-4}\mathcal L_{q,r}^{-1}E_q$. For $q\to\infty$ in the interior of the plateaus, as maps modulo
$I_q^{-1}\mathcal N\to\mathcal N^0$:*

* *(a) $I_q^{-1}\Sigma_{\rho\sigma}I_q\to\Sigma^0_{\rho\sigma}$.*
* *(b) If $e=0$, there are phases with
  $e^{-\mathrm i\vartheta_q}a_q^{1/2}I_q^{-1}\mathsf Q_\alpha I_q\to\mathsf Q^0_\alpha$ and
  $e^{\mathrm i\vartheta_q}a_q^{1/2}I_q^{-1}\bar{\mathsf Q}_{\dot\alpha}I_q\to\bar{\mathsf Q}^0_{\dot\alpha}$.*
* *(c) If $e=0$, the representation $D$ on $\mathcal Q_{\bar w}$ is equivalent to the natural one on the invariant
  polynomials $\mathcal V_{\bar w}/\mathcal N^0$ of the free theory.*

**Theorem 4.** *Let $e=0$. Let $\mathcal D\subset\mathcal H$ be the span of $\Omega$ and of the classes $[F]$ of the
words $F$ of local fields of all dimensions with supports in $x_4>0$.*

* *(a) $\mathcal D$ is in the domain of all products of $H$, $\mathbf P$, $Q_\alpha$, $Q_\alpha^*$ of Generation,
  Corollary 2, and is invariant under them. $Q_\alpha[F]=[\mathsf q_\alpha F]$, where $\mathsf q_\alpha F$ is the
  graded sum of $\mathsf Q_\alpha$ on the factors, and
  $Q_\alpha^*[F]=-\sum_{\dot\beta}\mathsf S_{\alpha\dot\beta}[\bar{\mathsf q}_{\dot\beta}F]$ as in Forward cone (29).*
* *(b) The unitary representation of the Poincaré group in Generation, Corollary 2, acts on $[F]$ through (4): for a
  rotation $u$ of space $U(u)[F]=[uF]$, and for a boost $e^{-\theta K_k}[F]=[R^{(4k)}_\theta F]$ for small $\theta$.*
* *(c) Let $g$ have its support in $0<x_4<\tau$. The operator $\mathbf O(V;g)[F]=[\overline O(V;g)\,T_{\tau e_4}F]$ is
  well defined on $\mathcal D$, maps $\mathcal D$ to $\mathcal D$, and is closable. For $V$ of parity $b$, on
  $\mathcal D$*
$$
        \boxed{\ Q_\alpha\,\mathbf O(V;g)-(-1)^b\,\mathbf O(V;g)\,Q_\alpha\ =\ \mathbf O(\mathsf Q_\alpha V;g)\ } .                                           \tag{7}
$$

**Proposition 1.** *Let $I'$ be the interval of couplings of Vacuum energy, Theorem 1. For almost every coupling in
$I'$ the sequences of cutoffs and periods and the common schedule can be chosen such that the construction of
$\omega_\infty$ applies and the older functional on the same sequences has $e=0$.*

## 2. Conservation and translations

**Lemma 1.** *(a) Let $W$ be a word and $h\in C_c^\infty$ with support away from $W$. Then
$\omega(J_{\mu\alpha}(\partial_\mu h)W)=\omega(\bar J_{\mu\dot\alpha}(\partial_\mu h)W)=\omega(\Theta_{\mu\nu}(\partial_\mu h)W)=0$
and $\omega\big((\Theta_{\mu\nu}-\Theta_{\nu\mu})(h)W\big)=0$. The fluxes (1) do not depend on $f$ beside other
fields, and the flux of a product is the sum of the fluxes of its factors, with the sign for moving an odd current.*

*(b) The first line of (2) holds for all $V$, $g$ and $W$.*

*Proof.* (a) First let $W$ be a lower word. In the older functional the currents are conserved beside all words
through dimension five by (7) of Both deletions, which has no hypothesis on $e$. By (10) and Theorem 2 (b) of Older
fields this holds in $\omega$ beside lower words. For $\Theta$ use (14) of Older fields, which has no hypothesis on
$e$ either. Let $W=\overline O(V;g)W'$, and let $f$ be one near $\operatorname{supp}g$ with support away from $W'$.
Then (14) there holds with $f$ and with $f+h$, and the difference is $\omega(\Theta_{\mu\nu}(\partial_\mu h)W)=0$. For
$W=1$ the value is zero by centering. The symmetry of $\Theta$ is in Algebra, Theorem 2. Now let $W$ be any word. The
left sides are values of fields $\overline O(V';h)$ with $V'\in\mathcal V_{9/2}$ or $\mathcal V_5$, for example
$V'=\sum_\mu\Theta_{\mu\nu}e_\mu$. So $V'\in\mathcal N$ by Generation, Corollary 1 (b). If $f,f'$ are two choices for
$E$, then $h=f-f'$ has its support away from all other factors and from $E$. For $\mathsf m$ use
$$
   \Theta_{\mu\sigma}(x_\rho\partial_\mu h)-\Theta_{\mu\rho}(x_\sigma\partial_\mu h)
      =\Theta_{\mu\sigma}(\partial_\mu(x_\rho h))-\Theta_{\mu\rho}(\partial_\mu(x_\sigma h))-(\Theta_{\rho\sigma}-\Theta_{\sigma\rho})(h) .                     \tag{8}
$$
For a product replace $f$ by a sum of functions that are one near the single factors.

(b) For lower fields and lower words this is (14) of Older fields. Let $E$ be a linear combination of $1$ and of lower
words, and $W$ a lower word. Let $E^{(\nu)}$ be the sum over the factors with $\partial_\nu$ on the profile, and the
same for $W^{(\nu)}$. By (a) $\omega(\mathsf p_\nu E\,W)=-\omega(E^{(\nu)}W)$, and this is $\omega(E\,W^{(\nu)})$,
since $\omega$ is invariant under translations. Let $V\in\mathcal V_{\bar w}$, let $\mathcal U$ be a small
neighborhood of $\operatorname{supp}g$, and $f=1$ near its closure. By translation invariance let all supports be in
$x_4>0$. By Generation, Theorem 2 (a), there are combinations $E_n$ of lower words with supports in $\mathcal U$ and
$[E_nW_i]\to[\overline O(V;g)W_i]$ in $\mathcal H$ for the two words $W_1=\Theta_{\mu\nu}(\partial_\mu f)W$ and
$W_2=W^{(\nu)}$. The scalar products with $\Omega$ converge. So
$$
   \omega(\mathsf p_\nu\overline O(V;g)W)=\omega(\overline O(V;g)W^{(\nu)})=-\omega(\overline O(V;\partial_\nu g)W) .
$$
Now let $W$ be any word. Replace its factors one after the other by combinations of lower words, beside
$\Theta_{\mu\nu}(\partial_\mu f)\overline O(V;g)$ and $\overline O(V;\partial_\nu g)$ and the other factors, and pass
to the limit. $\square$

The same exchange of limits is used several times below. We refer to it as *replacing fields by lower words*.

## 3. A thin shell around a thin field

Use the notation of Generation §§2–6: interior levels $q$, $P_q$, $\epsilon=\frac1{100}$, $M_{0,q}=a_0/a_q$, and the
spaces $V_{\le\varpi}$. For $U\in\mathcal V_{\bar w}$, $d\in V_{\le\varpi}$, a profile $\varphi$ and $z\in\mathbb R^4$
put $\varphi_z(x)=\varphi((x-z)/a_q)$ and
$$
           O(U;\varphi)_z=O^{[q]}(U;\varphi_z),\qquad O(d,\varphi)_z=O^{[q]}(E_qd;\varphi_z) .
$$
$\overline O$ is the centered field. For products $A,B$ put
$\operatorname{cov}_W(A,B)=\omega(ABW)-\omega(AB)\,\omega(W)$.

*The words $W$.* In this section $W$ runs over the words with a fixed number of factors with fixed vectors, whose
profiles have bounded $C^{\mathsf r}$ norms and supports in a fixed ball, at distances at least $\delta_0$ from each
other and from the point $z$. $z$ runs over a bounded set. $C$ does not depend on the choice of $W$ in this class and
of $z$.

**Lemma 2.** *Let $w_1\in\{3,\frac72\}$, $0\le s\le w_1-1$, and let $\varpi=\bar w+s$ be a dimension of the parity of
$w_1+\bar w$. Let $U\in\mathcal V_{\bar w_1}$ with $|U|\le1$ and $\bar w_1\le\varpi+1$, where $w_1$ is the lowest
dimension of its parity. Let $h$, $\psi$ and a finite list of functions $\varphi$ in $C_c^\infty$ be fixed, with
$\int\psi=1$, such that $\operatorname{supp}h$ is disjoint from $\operatorname{supp}\psi$ and from all
$\operatorname{supp}\varphi$. For each $V'\in\mathcal V_{\bar w}$ and each $\varphi$ of the list there are
$$
          d_2\in V_{\le\bar w-1},\qquad d_{12}\in V_{\le\varpi},\qquad |d_2|+|d_{12}|\le P_q^C|V'| ,
$$
linear in $V'$ and independent of $z$ and $W$, with*
$$
 \Big|\operatorname{cov}_W\!\big(\overline O(U;h)_z,\ \overline O(V';\varphi)_z-\overline O(d_2,\psi)_z\big)-\omega\big(\overline O(d_{12},\psi)_zW\big)\Big|
        \le C\,|V'|\,M_{0,q}^{-(\varpi+1)+5\epsilon} .                                                                                       \tag{9}
$$

*Proof.* Let $|V'|\le1$, and first let $z=o$ be a point of $\Lambda_q$. We use Generation §5 with two labels. The
label $1$ is $O(U;h)_o$, and nothing is subtracted from it. The label $2$ is $Y_2=O(V';\varphi)_o-O(d_2,\psi)_o$.
These two terms are one label. They are never multiplied, so the supports of $\varphi$ and $\psi$ may meet. Put
$\varpi_1=w_1-1$, $\varpi_2=\bar w-1$ and $\varpi_{12}=\varpi$. The condition (13) there is $w_1+\bar w\ge\varpi+1$,
together with $\bar w\le\varpi+1$ and $\bar w_1\le\varpi+1$ for the single labels. In Generation the vectors of the
labels are homogeneous. This is used there only for the free coefficients $d^0$ and not for the estimates:

* The arrays of $O(U;h)_o$ have no readings below $w_1$. By the last line of the proof of Lemma 1 there they are at
  most $P_q^CM_{s,q}^{-\theta_1}$ for $s\le q$, with $\theta_1=w_1-\epsilon$.
* Lemma 3 there is stated for finite sums of labels. So there is a unique $d_2\in V_{\le\bar w-1}$ for which
  $\ell_{\bar w-1}$ vanishes on the arrays of $Y_2$, with $|d_2|\le P_q^C$. By Lemma 1 there these arrays are at most
  $P_q^CM_{s,q}^{-\theta_2}$, $\theta_2=\bar w-\epsilon$. If $\bar w$ is the lowest dimension, $d_2=0$.
* The arrays of the pair obey (4) there with $|B_s|\le P_q^CM_{s,q}^{-\theta_1-\theta_2}$, and
  $\theta_1+\theta_2\ge\theta+\epsilon$ for $\theta=\varpi+1-3\epsilon$. So Lemma 3 and Lemma 1 give a unique
  $d_{12}$, and arrays at most $P_q^CM_{s,q}^{-\theta}$ after $O(d_{12},\psi)_o$ is subtracted.

The vectors are linear in $V'$, because $\ell$ is linear and the conditions are linear. At finite regulators they are
finitely many bounded numbers for each $q$, for a basis of the $V'$ and the list of the $\varphi$. So they have limits
on a common subsequence of the regulators, as in Generation, and the limits are the vectors of the lemma. The proof of
Proposition 1 there uses only these bounds, (15) there, and Lemma 1 of Short above $q$. So for
$X=O(U;h)_oY_2-O(d_{12},\psi)_o-N$ with a number $N$, and also for the single labels,
$$
   \|[XW]\|\le C\,P_q^CM_{0,q}^{-\theta+\epsilon},\qquad \|[O(U;h)_oW]\|\le C\,P_q^CM_{0,q}^{-\theta_1+\epsilon},\qquad
   \|[Y_2W]\|\le C\,P_q^CM_{0,q}^{-\theta_2+\epsilon} .                                                                                                   \tag{10}
$$
Here the plane of the reflection is a grid link plane below all supports. The constants there depend on the words $W$
through the data of the class only. The scalar product with $\Omega$ bounds the values of $\omega$. For $W=1$ the last
two bounds hold for the mean values. So centering the two labels changes $XW$ by at most
$C\,P_q^CM_{0,q}^{-\theta_1-\theta_2+2\epsilon}$. With (10) for $W$ and for $W=1$ the number $N$ drops out. This gives
(9), since $P_q^C\le M_{0,q}^{\epsilon}$.

*Other centers.* Centered fields are invariant under all translations of $\mathbb R^4$. Fix a point $o\in\Lambda_q$ in
the bounded set, and use its vectors for all $z$ in it. The left side of (9) at $z$ for $W$ is the one at $o$ for the
translated word $T_{o-z}W$, which is in a class of the same kind. $\square$

## 4. The sum over the pieces

**Lemma 3.** *Let $d\in V_{\le\varpi}$, $|d|\le1$. (a) There is an element $D=(v_{w',\delta})$ of $\mathcal V_\varpi$
with $O^{[q]}(E_qd;f)=O(D;f)$ for all $f$ and $|v_{w',\delta}|\le C\,P_q^CM_{0,q}^{4-w'-|\delta|+\epsilon}$. (b) Let
$\psi\in C_c^\infty$, $g\in C_c^\infty(\mathbb R^4)$, $\gamma$ a multi-index and $m\in\mathbb N$. Then beside all
words away from $\operatorname{supp}g$, for large $q$,*
$$
  a_q^{-4}\int\mathrm dz\ a_q^{|\gamma|}\partial^\gamma g(z)\ \overline O(d,\psi)_z
     =\sum_{w'\le\varpi,\ |\beta|\le\varpi+|\gamma|+m}\overline O(v_{w',\beta};\partial^\beta g)+\mathcal R,\qquad
     |v_{w',\beta}|\le C\,P_q^CM_{0,q}^{\,4-w'-|\beta|+\epsilon} .                                                                                         \tag{11}
$$
*Here $v_{w',\beta}\in V_{w'}$ does not depend on $g$. $\mathcal R$ is a sum of fields of dimension at most $\varpi$
on profiles near $\operatorname{supp}g$ whose $C^{\mathsf r}$ norms are at most $C_gM_{0,q}^{2-m}$.*

*Proof.* In (b) the integral of the profiles is
$$
  a_q^{|\gamma|}\int\psi(y)\,\partial^\gamma g(x-a_qy)\,\mathrm dy
     =\sum_{|\kappa|\le m}\frac{(-1)^{|\kappa|}}{\kappa!}\int y^\kappa\psi\,\mathrm dy\ \ a_q^{|\gamma|+|\kappa|}\,\partial^{\gamma+\kappa}g(x)+O(a_q^{m+1}) ,
$$
also for all derivatives of the remainder. The values of words are linear and continuous in the profiles, so the
integral can be exchanged with $\omega$. So (b) follows from (a) and it remains to prove (a). By Short (4) the field
$O^{[q]}(E_qd;f)$ is $a_r^{-4}O(\mathcal L_{q,r}^{-1}E_qd;f)$, and by (7) of Columns
$\mathcal L_{q,r}^{-1}=M_{r,q}^4\,\mathcal M_r\cdots\mathcal M_{q-1}$. Write the components of an element at the level
$s$ as coefficients of $\partial^\alpha f$ in fixed units. By (6) of Columns one step then has the matrix elements
$$
   (w,\gamma')\to(w',\alpha),\quad \gamma'\le\alpha,\ w'+|\alpha-\gamma'|\le w:\qquad C\,\rho_s^{|\alpha-\gamma'|}\,M_s^{(w;w',\alpha-\gamma')} .
$$
By (5) of Columns $M_s^{(w;w,0)}$ is $L^{-w}H_w$ up to $L^{-w-9/10}$, and the other blocks are at most $L^{-w-9/10}$.
So the dimension can only be lowered, each time with at most as many derivatives as the dimension that is lost. Let it
be lowered from $u_{i-1}$ to $u_i$ at the level $s_i$, with $|\beta_i|\le u_{i-1}-u_i$ derivatives,
$q>s_1>s_2>\cdots$, from $u_0$ to $w'$. Since $\rho_s\le P_q^Ca_s$ for $s\le q$, this contribution to
$\mathcal M_r\cdots\mathcal M_{q-1}$ is at most
$$
   P_q^CM_{0,q}^{\epsilon/2}\ a_q^{u_0}\ \prod_i a_{s_i}^{-(u_{i-1}-u_i)+|\beta_i|}\ \le\ P_q^CM_{0,q}^{\epsilon/2}\ a_q^{\,w'+|\beta|},\qquad \beta=\sum_i\beta_i ,
$$
in units $a_0=1$, because $a_{s_i}\ge a_q$ and the exponents are not positive. Here the numbers in the $H_w$ telescope
to powers of $t_r/t_q$ and of $h_r/h_q$. The second ones are at most one, since $h_s$ does not decrease.
$t_r/t_q\le Cx_q^{1/2}$ and $x_q\le C(1+\log M_{0,q})$, so each fixed power of it is at most $CM_{0,q}^{\epsilon/4}$.
The factors $1+CL^{-9/10}$ of the single steps and the number of choices of the $s_i$ give at most
$CM_{0,q}^{\epsilon/4}$. A component of $E_qd$ on $a_q^{|\delta|}\partial^\delta f$ adds $\delta$ to $\beta$ and the
factor $a_q^{|\delta|}$. This gives (a), and so (11). In $\mathcal R$ the total factor is at most
$P_q^CM_{0,q}^{4-3+\epsilon}a_q^{m+1}$. $\square$

The important point is the exponent $w'+|\beta|$. A thin field of dimension $w$ contains fields of lower dimension
$w'$ at a fixed scale, and they are larger than $a_q^w$. But they come with the profile $\partial^\beta g$, and only
the total weight $w'+|\beta|$ counts.

## 5. Proof of Theorem 1

*Uniqueness and descent.* The maps are unique by the definition of $\mathcal N_{\bar w}$. If
$V\in\mathcal N_{\bar w}$, then $\overline O(V;g)$ vanishes beside the product of $W$ and the shell. So the left sides
are zero, and the maps are defined on $\mathcal Q_{\bar w}$. They agree for different $\bar w$ by uniqueness. If
$e=0$, these older maps satisfy (2) with $c=0$ in the older functional for lower fields and words, by Older fields,
Corollary 3 (c), and (3) of Cubic rotations. (10) and Theorem 2 (b) of Older fields carry this over to $\omega$, and
uniqueness applies. The first line is Lemma 1. It remains to show the existence of $\mathsf Q_\alpha$ and
$\Sigma_{\rho\sigma}$. We use induction on $\bar w$ in steps of one, in each parity. For $\bar w-1$ below the lowest
dimension the space is zero.

**A functional that is covariant under translations.** Let $V\in\mathcal V_{\bar w}$. In the case (J) let $s=\frac12$
and $F_V(g;W)=\omega(\mathsf q_\alpha\overline O(V;g)W)$. In the case (M) let $s=0$ and
$$
        F_V(g;W)=\omega(\mathsf m_{\rho\sigma}\overline O(V;g)W)+\omega(\overline O(V;L_{\rho\sigma}g)W) .                                                        \tag{12}
$$
Put $F_V^{\rm c}(g;W)=F_V(g;W)-F_V(g;1)\omega(W)$. We have to find a class $V^\sharp\in\mathcal Q_{\bar w+s}$ with
$F_V^{\rm c}(g;W)=\omega(\overline O(V^\sharp;g)W)$ for all $g$ and $W$. Fix $g$ and $W$. Let
$\chi,\psi\in C_c^\infty$ have integral one, and let $\phi\in C_c^\infty$ be one near
$\operatorname{supp}\chi\cup\operatorname{supp}\psi$. Since $\int\mathrm dz\,a_q^{-4}\chi_z=1$,
$$
        F_V(g;W)=a_q^{-4}\int\mathrm dz\,F_V(\chi_zg;W) .                                                                                      \tag{13}
$$
For large $q$ one can use $f=\phi_z$ in $F_V(\chi_zg;W)$. In the case (M) split $x_\rho=z_\rho+(x-z)_\rho$, and the
same for $x_\sigma$. The terms with $z$ in $\mathsf m_{\rho\sigma}$ are
$z_\rho\mathsf p_\sigma-z_\sigma\mathsf p_\rho$. By (b) of Lemma 1 they cancel the terms with $z$ in $L_{\rho\sigma}$.
Let $\mathsf m^z$, $L^z$ be the expressions with $x-z$ in place of $x$. Then
$$
     F_V(\chi_zg;W)=\omega(\mathsf m^z_{\rho\sigma}\overline O(V;\chi_zg)W)+\omega(\overline O(V;L^z_{\rho\sigma}(\chi_zg))W) .                                       \tag{14}
$$
The integral of the last term over $z$ as in (13) has the profile
$g\int(y_\rho\partial_\sigma\chi-y_\sigma\partial_\rho\chi)\,\mathrm dy+a_q\int\chi\,(y_\rho\partial_\sigma-y_\sigma\partial_\rho)g\,\mathrm dy$.
The first integral is zero, since $\rho\ne\sigma$. So this term is $O(a_q)$ for the fixed $V$.

**Thin products.** Now both cases have the integral over $z$ of $\omega(Y_z\overline O(V;\chi_zg)W)$ with a thin shell
$$
   Y_z=J_{\mu\alpha}(\partial_\mu\phi_z)=a_q^{-1}J_{\mu\alpha}\big((\partial_\mu\phi)_z\big)\quad\text{or}\quad
   Y_z=\mathsf m^z_{\rho\sigma}=\Theta_{\mu\sigma}\big((y_\rho\partial_\mu\phi)_z\big)-\Theta_{\mu\rho}\big((y_\sigma\partial_\mu\phi)_z\big) .
$$
By (4) of Short and (8) of Columns $Y_z$ is a finite sum of terms $\lambda_1\overline O(U;h)_z$ with $|U|\le1$ and
$|\lambda_1|\le CM_{0,q}^{\frac72-4+1+\epsilon}$ or $CM_{0,q}^{4-4+\epsilon}$, that is
$|\lambda_1|\le CM_{0,q}^{s+\epsilon}$ in both cases. The lowest dimension is $w_1=\frac72$ or $3$, so $s\le w_1-1$.
Also $\bar w_1=\frac72$ or $4$ is at most $\bar w+s+1$. In the same way
$\overline O(V;\chi_zg)=\lambda_2\overline O(V';\varphi^{(z)})_z$ with $|V'|\le1$,
$|\lambda_2|\le CM_{0,q}^{\bar w-4+\epsilon}$ and
$$
    \varphi^{(z)}(y)=\chi(y)g(z+a_qy)=\sum_{|\gamma|\le m}a_q^{|\gamma|}\partial^\gamma g(z)\,\chi^\gamma(y)+O(a_q^{m+1}),\qquad \chi^\gamma=\frac{y^\gamma\chi}{\gamma!} .
$$
Let $m$ be large. Apply Lemma 2 to the finite list of the $\chi^\gamma$. Let $d_2^\gamma\in V_{\le\bar w-1}$ and
$d_{12}^\gamma\in V_{\le\bar w+s}$ be the vectors, with the sum over the terms of $Y_z$ included in $d^\gamma_{12}$
and with $\lambda_1$ and $\lambda_2$ kept outside. The remainder of the Taylor sum is not used in Lemma 2. Its product
with $Y_z$ and $W$ is by (4) of Short a value of fields at the reference level. By Limits §1 it is at most
$CM_{0,q}^{C_0}$ times the norm of the remainder, uniformly in $z$. This includes the shell, the lifts and the number
of the pieces. $C_0$ depends on the number and the dimensions of the factors of $W$, but not on $m$. So the remainder
contributes at most $CM_{0,q}^{C_0-m-1}$. With $m\ge C_0+1$
$$
 F_V^{\rm c}(g;W)=\mathsf A+\mathsf B+O\big(M_{0,q}^{4}\cdot M_{0,q}^{s+\epsilon}\cdot M_{0,q}^{\bar w-4+\epsilon}\cdot M_{0,q}^{-(\bar w+s+1)+5\epsilon}\big)+O(a_q),     \tag{15}
$$
$$
 \begin{aligned}
  \mathsf A&=\lambda_1\lambda_2\sum_\gamma a_q^{-4}\int\mathrm dz\,a_q^{|\gamma|}\partial^\gamma g(z)\,\omega\big(\overline O(d_{12}^\gamma,\psi)_zW\big),\\
  \mathsf B&=\lambda_2\sum_\gamma a_q^{-4}\int\mathrm dz\,a_q^{|\gamma|}\partial^\gamma g(z)\,\operatorname{cov}_W\big(Y_z,\overline O(d_2^\gamma,\psi)_z\big) .
 \end{aligned}
$$
The error is $O(M_{0,q}^{-9/10})$. This is the main point: the number of the pieces, the two lifts and the derivative
in the shell cost the dimension $\bar w+s$ together, and the remainder in (9) has the decay of a field of dimension
$\bar w+s+1$.

**The term $\mathsf A$.** By Lemma 3 it is a sum of $\omega(\overline O(v_{w',\beta};\partial^\beta g)W)$ with
$w'\le\bar w+s$ and $|v_{w',\beta}|\le CM_{0,q}^{\bar w+s-w'-|\beta|+4\epsilon}$, up to $O(M_{0,q}^{-1})$ if $m$ is
large. In the terms with $w'+|\beta|\le\bar w+s$ the vectors define an element of $\mathcal V_{\bar w+s}$. In all
other terms $w'+|\beta|\ge\bar w+s+1$, since the dimensions in one parity differ by integers. These are
$O(M_{0,q}^{-1+4\epsilon})$.

**The term $\mathsf B$ in the case (J).** Replace the shell at $\phi_z$ by the shell with a fixed $f$, by Lemma 1. So
$\mathsf B$ is $F^{\rm c}$ of the field (11), with the factor $\lambda_2$ and with $\varpi=\bar w-1$. This is a sum of
$F^{\rm c}_{v}(\partial^\beta g;W)$ with $v=v_{w',\beta}$, $w'\le\bar w-1$ and
$|v|\le CM_{0,q}^{\bar w-w'-|\beta|+3\epsilon}$. By induction it is
$\omega(\overline O(\mathsf Q_\alpha v;\partial^\beta g)W)$ with $\mathsf Q_\alpha v\in\mathcal Q_{w'+s}$. The terms
with $w'+|\beta|\le\bar w$ define an element of $\mathcal Q_{\bar w+s}$. The others are $O(M_{0,q}^{-1+3\epsilon})$.

**The term $\mathsf B$ in the case (M).** The shell depends on $z$, so use the induction before the integral. Let
$D\in\mathcal V_{\bar w-1}$ be the element of Lemma 3 (a) with $\overline O(d_2^\gamma,\psi)_z=\overline O(D;\psi_z)$.
By (14) with $\psi_z$ in place of $\chi_zg$, and by the induction hypothesis,
$$
   \operatorname{cov}_W(\mathsf m^z_{\rho\sigma},\overline O(D;\psi_z))=\omega(\overline O(\Sigma_{\rho\sigma}D;\psi_z)W)-\omega(\overline O(D;(L_{\rho\sigma}\psi)_z)W) ,
$$
because $L^z\psi_z=(L\psi)_z$. For $v\in V_{w'}$ one has
$\Sigma_{\rho\sigma}(ve_\alpha)=(\Sigma_{\rho\sigma}v)e_\alpha+v\,[\partial^\alpha,L_{\rho\sigma}]$, where $ve_\alpha$
is $v$ on the derivative $\partial^\alpha$, and the commutator is a combination of derivatives of the same order
$|\alpha|$. The maps $\Sigma_{\rho\sigma}$ on the finite-dimensional spaces are fixed, so they cost a constant. By the
bounds in Lemma 3 (a) both terms have after the integral over $z$ the form (11) with the same bounds, the first one
with vectors in $\mathcal Q$. They give an element of $\mathcal Q_{\bar w}$ up to $O(M_{0,q}^{-1+3\epsilon})$, as in
the case (J).

**The limit.** The number $m$ depends on $W$. But the terms of (11) with $|\gamma|+|\kappa|>\bar w+s$ have a total
weight above $\bar w+s$, so they do not contribute to the elements of $\mathcal Q_{\bar w+s}$ found above. The limits
in Lemma 2 are taken on one subsequence for all $\chi^\gamma$. So together there are classes
$V_q^\sharp\in\mathcal Q_{\bar w+s}$, which do not depend on $g$ and $W$, with
$$
          F_V^{\rm c}(g;W)=\omega\big(\overline O(V_q^\sharp;g)W\big)+O\big(C_{g,W}M_{0,q}^{-9/10}\big) .                                                          \tag{16}
$$
There are finitely many pairs $(g_i,W_i)$ such that $V^\sharp\mapsto(\omega(\overline O(V^\sharp;g_i)W_i))_i$ is
injective on the finite-dimensional space $\mathcal Q_{\bar w+s}$. By (16) these numbers converge for $q\to\infty$. So
$V_q^\sharp$ converges to some $V^\sharp$, and (16) gives $F_V^{\rm c}(g;W)=\omega(\overline O(V^\sharp;g)W)$ for all
$g$ and $W$. $V^\sharp$ is linear in $V$ by uniqueness. It is $\mathsf Q_\alpha V$ in the case (J) and
$\Sigma_{\rho\sigma}V$ in the case (M). The mirror current is the same. $\square$

The proof does not give a formula for the maps. It does not use that the classes $V_q^\sharp$ are bounded, and no
coefficient has to be compared with the free theory. The one number that matters is $s+1\le w_1$: the current has at
least the dimension that its flux needs, and one more.

## 6. Zero vacuum energy

**Proof of Proposition 1.** *The order of the choices.* Fix the constants, the reference $x$ and $n_0$ of Original
trajectory, step 1. Vacuum energy uses an upper bound of $n_0$ by $b(x)$ too. So take $C_L$ and $x$ so large that the
least admissible $n_0$ above $C_Lb(x)$ is large enough for Original trajectory. Let $(N_j)$ be a sequence of cutoffs
as in Vacuum energy §5. It does not depend on the coupling. Proposition 2 there gives a sequence of periods $3^{i_n}$
with $e_{i_n}(\delta)\to0$ for almost every $\delta\in I'$. Take $x_*=x+\delta$ outside the null set of Theorem 1
there and outside the exceptional sets of Original trajectory, step 2, for this prescribed sequence of periods.
Original target §2 allows any prescribed sequence of periods, and it has a subsequence with bounded deficits. This is
the selection in the proof of Theorem 1 there. All later choices only take subsequences:

* steps 3 and 4 of Original trajectory take subsequences of the periods and of the cutoffs, here of $(N_j)$;
* Common, *Subsequence*, starts from any infinite set of original depths and takes one of them for each plateau;
* Limits §1, Short §1, Older fields and Generation take subsequences of the depths and then of the periods.

*The value of $e$.* Let $\omega_1$ be the older functional along the final sequences. For a fixed period of the
sequence, a limit of the functional along any subsequence of $(N_j)$ has the same number $e_{i_n}(\delta)$: by Vacuum
energy §5 it is determined by the limits of $D,D^P$ and $\beta'$ along $(N_j)$, if the limits of $D$ and $r$ there are
positive. By the proof of Lemma 5 there this holds for all but finitely many $\delta$, for each period, and these are
removed in the proof of Theorem 1 there. So $e=\lim e_{i_n}(\delta)=0$, as in the proof of Theorem 1 there. $\square$

The construction of the common schedule uses the bare couplings and spacings of the original trajectory. So nothing is
changed in the older functional by it. For a sequence that is given in advance we do not know $e=0$.

## 7. Proof of Theorem 2

(a) For lower words $F$ the equations hold in the older functional by (7) and (11) of Higher projection, and the flux
of the translations is zero since $\omega$ is invariant. In (11) there the function $f$ has a large radius. By (8) the
flux does not depend on $f$. By (10) of Older fields they hold in $\omega$ for lower words. Replace the fields of $F$
by lower words one after the other, with $f=1$ near the neighborhoods used, beside the shell. For $F=\overline O(V;g)$
this gives $c=0$. (3) is the sum over the factors.

(b) *Invariance.* Let $R(t)$ be the lift of the rotation with
$\frac{\mathrm d}{\mathrm dt}g\circ R(t)^{-1}=-L_{\rho\sigma}(g\circ R(t)^{-1})$. Choose linear representatives of
$\Sigma_{\rho\sigma}$ in $\mathcal V_{\bar w}$. The derivative of
$$
     t\mapsto\omega\Big(\prod_i\overline O\big(e^{t\Sigma_{\rho\sigma}}V_i;g_i\circ R(t)^{-1}\big)\Big)
$$
is by (2) the flux of $\mathsf m_{\rho\sigma}$ around the whole transformed word. It is zero by (a). This is the
argument of Cubic rotations §3.

*Representation.* The lifts $R_{\rho\sigma}(t)$ generate $\operatorname{Spin}(4)$. Let a product of them be equal to
$1$, and let $\mathsf M$ be the product of the matrices $e^{t\Sigma}$. The profiles return. On the spaces for
$\bar w=4$ and $\frac92$ the maps $\Sigma$ are those of Cubic rotations (3) by Theorem 1. So there the matrices
$e^{t\Sigma}$ are those of the representation of $\operatorname{Spin}(4)$ of Theorem 1 of Cubic rotations, and
$\mathsf M=1$. Invariance gives $\omega(\overline O(V;g)W)=\omega(\overline O(\mathsf MV;g)W)$ for all lower words
$W$, that is $\mathsf MV=V$ in $\mathcal Q_{\bar w}$. So $D$ is well defined and a homomorphism. It is continuous,
since the product of the six one-parameter groups in a fixed order is a local coordinate at $1$. $D(-1)=(-1)^b$ holds
on the lower spaces by the same theorem. A word is zero unless it is even. So
$\omega(\overline O(D(-1)V;g)W)=(-1)^b\omega(\overline O(V;g)W)$ for lower $W$.

(c) Let $E$ be a lower word. (15) of Higher action holds for $E$ beside lower words in $\omega$, by (10) of Older
fields. The nested shells are products of fields of dimension at most $4$. Replace the other fields by lower words. So
(15) there holds beside all words $W$. Let $V\in\mathcal V_{\bar w}$, and let $E_n$ be combinations of lower words in
a small neighborhood of $\operatorname{supp}g$ that approximate $\overline O(V;g)$ beside the finitely many products
of $W$ with the shells. Then
$$
 \omega\big(\{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}\overline O(V;g)W\big)=a\,t^\nu_{\alpha\dot\alpha}\,\omega(\mathsf p_\nu\overline O(V;g)W)
      =-a\,t^\nu_{\alpha\dot\alpha}\,\omega(\overline O(Ve_\nu;g)W) .
$$
The left side is $\omega(\overline O(\{\mathsf Q_\alpha,\bar{\mathsf Q}_{\dot\alpha}\}V;g)W)$ by (2) twice: the outer
shell is one of the words beside the inner flux, and the numbers are zero by (a). The other two equations are the
same.

*Spin of the charges.* Let $f=1$ near the supports of $f_2$, $f_1=1$ near $\operatorname{supp}f$, and $f_2=1$ near
$\operatorname{supp}g$. The commutator of $\mathsf m_{\rho\sigma}$ and $\mathsf q_\alpha$ on $\overline O(V;g)$ is the
flux of $\mathsf m_{\rho\sigma}$ with $f_1-f_2$ around $J_{\mu\alpha}(\partial_\mu f)$ alone. $J$ is in $\mathfrak M$.
So (38) of Algebra gives, transferred to $\omega$ in the same way,
$$
   \mathsf S_{\rho\sigma}J_\mu(\partial_\mu f)+J_\sigma(\partial_\rho f)-J_\rho(\partial_\sigma f)-J_\mu(L_{\rho\sigma}\partial_\mu f)
        =\mathsf S_{\rho\sigma}J_\mu(\partial_\mu f)-J_\mu(\partial_\mu L_{\rho\sigma}f) .
$$
$L_{\rho\sigma}f$ vanishes near the other supports. So the last term is zero by Lemma 1. $\square$

## 8. Proof of Theorem 3

*Free currents.* Let $\mathcal V_{7/2}$, $\mathcal V_4$ be the spaces of free fields modulo $\mathcal N^0$. The
checker computes in exact arithmetic modulo a prime:

* the vectors $(j_\mu)$ of elements of dimension $\frac72$ with $\partial_\mu j_\mu=0$ modulo $\mathcal N^0$ form a
  space of dimension $4$. It is spanned by the two components of $J^0_{\mu\alpha}$, which is
  $F_{\alpha\beta}\bar X_{\dot\beta}$ with $\mu$ written as $\beta\dot\beta$, and the two components of its mirror
  $\bar J^0_{\mu\dot\alpha}$;
* the symmetric tensors $(\theta_{\mu\nu})$ of dimension at most $4$ with $\partial_\mu\theta_{\mu\nu}=0$ modulo
  $\mathcal N^0$ form a space of dimension $8$, and all of them have dimension $4$. Those that are covariant under the
  proper signed permutations of the axes form a space of dimension $2$. It is spanned by the stress tensors $T^F$ and
  $T^X$ of the two free fields.

*The currents at short distance.* In $\mathcal Q$ choose representatives in a fixed complement of $\mathcal N^0$. For
large $q$ it is a complement of $I_q^{-1}\mathcal N$ too, since these spaces tend to $\mathcal N^0$ by Theorem 1 of
Field equations. Put
$$
        \theta_q=I_q^{-1}\Theta,\qquad j_q=a_q^{-1/2}I_q^{-1}J,\qquad \bar\jmath_q=a_q^{-1/2}I_q^{-1}\bar J .
$$
Let $f^{(q)}(x)=f(x/a_q)$. By Theorem 1 of Short words of the fields $O(I_qV;f^{(q)})$ with separated supports tend to
the free words of the $\Phi(V_i;f_i)$, and their mean values tend to zero. So by (2) for these fields, in centered
pairings,
$$
 \begin{aligned}
  \theta_{q;\mu\nu}\text{ on }\partial_\mu\phi\ \text{ around } V\text{ on }f&\ \text{ is }\ -V\text{ on }\partial_\nu f ,\\
  \theta_{q;\mu\sigma}\text{ on }y_\rho\partial_\mu\phi-(\rho\leftrightarrow\sigma)\ \text{ around } V\text{ on }f&\ \text{ is }\ I_q^{-1}\Sigma_{\rho\sigma}I_qV\text{ on }f\ \ -\ \ V\text{ on }L_{\rho\sigma}f ,\\
  j_{q;\mu\alpha}\text{ on }\partial_\mu\phi\ \text{ around } V\text{ on }f&\ \text{ is }\ a_q^{1/2}I_q^{-1}\mathsf Q_\alpha I_qV\text{ on }f ,
 \end{aligned}                                                                                                                             \tag{17}
$$
where each vector stands for its normalized field at the scale $a_q$. On bounded sets of vectors all these pairings
converge to the free ones, uniformly. Finitely many free pairings separate the points of
$\mathcal V_{\bar w}/\mathcal N^0$. So the maps on the right are determined by the left sides, with bounds that do not
depend on $q$.

(a) *$\theta_q$ is bounded.* Otherwise there is a subsequence with $|\theta_q|\to\infty$ and
$\theta_q/|\theta_q|\to\theta^0\ne0$ modulo $\mathcal N^0$. $\theta_q$ is symmetric, and conserved beside all words,
by Lemma 1. It is covariant under the proper signed permutations. For the older $\Theta$ this follows from (17) of
Algebra, since $J$ and the maps $\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}$ are covariant (Supercharge action §3,
Remark 3). The map $r$ commutes with these permutations by Older fields, Theorem 2 (c), $E_q$ by the proof of Theorem
5 of Short, and $\mathcal L_{q,r}$ by Reflection §5. The same sources give the covariance of $J$ and $\bar J$, which
is used in (b), and that all these maps commute with the antilinear reflections. So $\theta^0=xT^F+yT^X$. By the first
line of (17) the flux of $\theta^0$ on $\partial_\mu\phi$ is zero around all free fields. Around
$F^a_{\mu\nu}F^a_{\mu\nu}$ it is $x$ times the derivative, and around a bilinear of $X$ it is $y$ times the
derivative. So $\theta^0=0$, a contradiction. In the same way each limit point of the bounded $\theta_q$ is
$xT^F+yT^X$ with $x=y=1$. So $\theta_q\to T^F+T^X$ modulo $\mathcal N^0$. The second line of (17) gives (a), because
the flux of the moment of $T^F+T^X$ is the infinitesimal rotation of the free fields. Here only the contractions of
one letter of $T^F+T^X$ with a field count. If both letters are contracted with letters of one field, the flux through
a sphere is homogeneous in its radius of a negative degree, and it does not depend on the radius. So it is zero, as in
the proof of Lemma 1 of Physical charges.

(b) Let $j_q=(j_{q;\mu\alpha})$. If $|j_q|$ is divided out, each limit point is conserved. As an array in $\alpha$ it
is an intertwiner for the lifts of the proper signed permutations from the spinor representation $d$ of the index
$\alpha$ to the space of the four conserved currents, which is $d\oplus\bar d$. $d$ and $\bar d$ are irreducible and
inequivalent for this finite group. So by Schur's lemma the limit point is a multiple of $J^0$. Hence
$$
    j_q=c_qJ^0+o(|c_q|),\qquad \bar\jmath_q=\bar c_q\bar J^0+o(|c_q|),
$$
the second one because $\bar J$ is the reflection of $J$, and $\bar J^0$ is the reflection of $J^0$. The last line of
(17) gives $a_q^{1/2}I_q^{-1}\mathsf Q_\alpha I_q=c_q\mathsf Q^0_\alpha+o(|c_q|)$, where $\mathsf Q^0_\alpha$ is the
flux of $J^0$. By Lemma 1 of Physical charges it is an odd derivation given by the contractions of one letter of
$J^0$, it has the form (6) with nonzero $k_1,k_2$, and
$\{\mathsf Q^0_\alpha,\bar{\mathsf Q}^0_{\dot\alpha}\}=\kappa\,t^\nu_{\alpha\dot\alpha}\partial_\nu$ modulo
$\mathcal N^0$ with $\kappa\ne0$. In (5) use $I_q^{-1}e_\nu I_q=a_q^{-1}e_\nu$, with the $I_q$ of the two spaces. So
$$
       |c_q|^2\,\kappa\,t^\nu_{\alpha\dot\alpha}\partial_\nu\,(1+o(1))=a\,t^\nu_{\alpha\dot\alpha}\partial_\nu .
$$
So $|c_q|^2\kappa\to a>0$. Normalize $J^0$ so that $\kappa=a$. Then $|c_q|\to1$, and $\vartheta_q$ is the phase of
$c_q$.

(c) Let $u=\prod_kR_k(t_k)$ be a product of lifts. By (a) $I_q^{-1}D(u)I_q=\prod_ke^{t_kI_q^{-1}\Sigma_kI_q}$ tends to
the natural action $D^0(u)$ on $\mathcal V_{\bar w}/\mathcal N^0$. The trace of $D(u)$ on $\mathcal Q_{\bar w}$ does
not depend on $q$. So it is the trace of $D^0(u)$. Continuous representations of a compact group with the same
character are equivalent. $\square$

By (c) for $\bar w$ and $\bar w-1$ the spins in $\mathcal Q_{\bar w}/\mathcal Q_{\bar w-1}$ are those of the free
polynomials of dimension $\bar w$ modulo the field equations and with total derivatives counted. The convergence of
the phase $\vartheta_q$ is not shown.

## 9. Proof of Theorem 4

(a) Let $F$ be a word in $x_4>0$ and $f$ a function with support in $x_4>0$ that is one near its supports. Apply
Generation, Theorem 2 (a), and then Older fields, Theorem 3, to the factors of $F$, beside $1$ and beside the shell
$J_{\mu\alpha}(\partial_\mu f)$. So there are combinations $E_n$ of words of the bilinears and of the images of the
older currents with $[E_n]\to[F]$ and $[\mathsf q_\alpha E_n]\to[\mathsf q_\alpha F]$ in the norm. By Generation,
Corollary 2, $Q_\alpha[E_n]=[\mathsf q_\alpha E_n]$. Forward cone has this for words at points. Both sides are
continuous in the points, and $Q_\alpha$ is closed, so it holds for smeared words too. Again since $Q_\alpha$ is
closed, it follows for $F$: $[F]\in D(Q_\alpha)$ and $Q_\alpha[F]=[\mathsf q_\alpha F]$. This is a class of words by
(2). The same holds for $Q_\alpha^*$ with (29) of Forward cone. The values of words are smooth under translations. So
$H[F]$ is the class of the sum over the factors with $\partial_4$ on the profile, and $\mathrm iP_k[F]$ that with
$\partial_k$. All these vectors are in $\mathcal D$.

(b) Let $\theta$ be the reflection $x_4\to-x_4$, and let $V\mapsto\theta V$ be the antilinear map on
$\mathcal Q_{\bar w}$ for which the reflection $\mathbf\Theta$ of the functional maps $\overline O(V;g)$ to
$\overline O(\theta V;\bar g\circ\theta)$. Put $D'(u)=\theta D(\theta u\theta)\theta^{-1}$, with the automorphism
$u\mapsto\theta u\theta$ of $\operatorname{Spin}(4)$. All words are invariant under $D'$ too, since
$\omega(\mathbf\Theta F)$ is the conjugate of $\omega(F)$. On the fields of $\mathfrak M$ one has $D'=D$, as in
Rotations §6. Let first $V$ be of dimension at most $\frac92$. For words $W$ of fields of $\mathfrak M$ (4) for $D$
and $D'$ gives $\omega(\overline O(D'(u)V;g)W)=\omega(\overline O(D(u)V;g)W)$, and these words separate the points of
the lower spaces, by Older fields, Theorem 3. So $D'=D$ there. Now let $V$ have any dimension, and let $W$ be a lower
word. By the first step $D$ and $D'$ act in the same way on $W$. So the same equation holds, and lower words separate
points by Generation, Corollary 1 (b). So $D'=D$.

Hence for rotations $u$ of space $[F]\mapsto[uF]$ preserves scalar products and extends to a unitary operator on
$\mathcal H$. It is equal to $U(u)$ on the dense set of words of $\mathfrak M$. For the rotations
$R_\theta=R^{(4k)}_\theta$ it follows that $\langle[F],[R_\theta G]\rangle=\langle[R_\theta F],[G]\rangle$ for small
$\theta$. As in Rotations §6 this is a symmetric local semigroup on $\mathcal D$. It has a unique self-adjoint
generator $K'$. On the words of $\mathfrak M$ it is the local semigroup of Rotations, whose generator $K_k$ is unique
too. So $K'=K_k$.

(c) Let $\overline O=\overline O(V;g)$, $F$ and $G$ be in $x_4>0$. By translation invariance
$$
   \big\langle[G],[\overline O\,T_{\tau e_4}F]\big\rangle=\omega\big((\mathbf\Theta G)\,\overline O\,T_{\tau e_4}F\big)
        =\pm\big\langle[\overline O{}'\,T_{\tau e_4}G],[F]\big\rangle,\qquad \overline O{}'=\mathbf\Theta(T_{-\tau e_4}\overline O) ,
$$
where the support of $\overline O{}'$ is in $0<x_4<\tau$, and the sign depends on the parities only. So if $[F]=0$,
the left side is zero for all $G$. Hence $\mathbf O(V;g)$ is well defined on $\mathcal D$. Its adjoint is defined on
$\mathcal D$, so it is closable. By (a) $Q_\alpha\mathbf O(V;g)[F]$ is the class of
$\mathsf q_\alpha(\overline O\,T_{\tau e_4}F)$. This is the sum of the flux around $\overline O$ and of $(-1)^b$ times
the one around $T_{\tau e_4}F$, and $\mathsf q_\alpha$ commutes with translations. This is (7). $\square$

In (7) the field is smeared in the four Euclidean directions, together with the heat factor $e^{-\tau H}$ that belongs
to the shift. For one-sided products in Euclidean time this contains all graded commutators of the charges with local
fields. It is not yet a statement on fields at real time.

## 10. What this gives and what it does not

* **All dimensions.** The supersymmetry and rotation identities of separated words now include each gauge-invariant
  local polynomial in the curvature, the gluino and their covariant derivatives. This was known through dimension $4$
  for the supercurrent and $\frac92$ for rotations on the common schedule.
* **No hypothesis on $e$.** With Proposition 1 the theorems hold without a further hypothesis for almost all couplings
  of an interval, with the selected sequences. They remain conditional on the packets and their November inputs.
* **Separated words only.** Nothing is said on coinciding arguments. The contact terms of the Ward identities,
  products of several currents at one point, and the action on time ordered or renormalized products are not treated.
* **No matrices.** The maps are shown to exist, and their limits at short distance are given. The mixing coefficients
  at a finite scale are not computed. The rate in Theorem 3 is not stated, and the phase is not identified with the
  one in Short, Theorem 4.
* **No real time fields.** For dimension at least $5$ energy bounds, common domains of the fields at real time, and
  locality of operators are not proved here. (7) is an equation on Euclidean words.
* **Vacuum and spectrum.** No uniqueness of the vacuum, no gap and no condensate is claimed.

**Relation to the gates.** This addresses parts of the clauses on the full hierarchy of physical fields.

* D06.2: rotations with the spin of the gluino on separated words of all gauge-invariant local fields. Counterterms
  for the anisotropy, the mixing of sources and other sources are not treated.
* D08: the group and the charges on the vectors of all words.
* E12.2 and E15.2: the transformation and the algebra on every generator, on separated fields. Contacts, coefficients,
  schemes and improvements, identities of the renormalized source functional, the matching of anomalies and strata
  where the vacuum density vanishes are not treated.
* F05 and F06: a dense domain that is invariant under $H$, $\mathbf P$, the charges, their adjoints and the operators
  $\mathbf O(V;g)$, and the graded commutators in the form (7). The exchange of limits of localized charges with
  products is not treated here. For F01 it supplies this domain only, and no localized charge.

For the selected sequences it removes the hypothesis $e=0$ that was left in Older fields and Generation. **No grade is
proposed here.**

## 11. Finite check

  python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_schedule_symmetry_dec26.py

[The checker](check_overlap_schedule_symmetry_dec26.py) makes 25515 comparisons. It tests

* the exponents of Lemma 2 and of (15) for all dimensions through $30$, that the first terms of $\mathsf A$ and
  $\mathsf B$ above the top are at most $M_{0,q}^{-9/10}$, and that without the subtraction of $d_2$ the remainder is
  not small from dimension $6$ on;
* the bound of a chain of lowerings in Lemma 3, the Taylor formula there, (8), the splitting of the moment in §5, the
  commutators $[\partial^\alpha,L_{\rho\sigma}]$, and the last display in §7;
* the free conserved currents and tensors in §8, by exact ranks modulo a prime: $4$ in dimension $\frac72$, $50$
  vectors and $8$ symmetric tensors in dimension $4$ modulo null elements, no symmetric tensor in dimension $3$, and
  $2$ covariant tensors, which are $T^F$ and $T^X$;
* (6): for given variations of the free letters of this form the brackets of equal chirality vanish, the mixed bracket
  has the same nonzero constant on both letters, and one duality of $F$ is moved;
* that the two spinor representations of the lifted signed permutations are irreducible and inequivalent.

It tests no estimate of the packets, and it does not test the limit in §5. It does not compute the free fluxes of
$J^0$, $T^F$ and $T^X$. They are taken from Physical charges, Lemma 1, and from the free stress tensors.

## 12. Review

Two separate agents of the same model family as the author read the note against the cited files. They share blind
spots with the author. One read §§1–5, the other §§1, 6–11 and the checker. They found no false lemma, but one false
constant and one gap that was not trivial.

* In Theorem 3 (b) the change $I_q$ of coordinates was defined with the reference levels of two different spaces. This
  gave a wrong factor in the limit for some dimensions. $I_q$ is now defined by the fields.
* In Theorem 4 (b) the proof of $D'=D$ used that words of $\mathfrak M$ separate the points for all dimensions. The
  cited theorem has this only beside words of dimension at most $\frac92$. The proof now has two steps.
* The sources first cited for the conservation of $J$ and $\Theta$ assume $e=0$, which Theorem 1 does not. Other
  sources without this hypothesis are used now.
* Lemma 2 did not state all hypotheses that Generation needs. The remainder of the Taylor sum in §5 was estimated by a
  bound that does not cover it, and its order depends on $W$, which was not said. A bound for $t_r/t_q$ in Lemma 3 was
  false and is replaced by one that is enough. An identification of the phase in Theorem 3 was not proved and is
  deleted.
* Statement (a) of Lemma 3 was used but not stated. Several citations were missing or too weak, among them those for
  the free fluxes and the covariance of the currents. The list of gates claimed too much for F01 and E15.2.
* In the checker one loop of $14520$ comparisons and four other comparisons could not fail. They are replaced by tests
  that can.

The second one computed the numbers of the free conserved currents again by another method, with form factors in
spinor variables, and found the same: $4$, $50$, $8$, $0$ and $2$. Both read the repairs and accepted them. Their last
remarks, on the order of the Taylor sum and on citations, are included and were not read again.

This supports no grade. A reading by another model family is asked for, above all of Lemmas 2 and 3, of §5, of §8 and
of Proposition 1.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
