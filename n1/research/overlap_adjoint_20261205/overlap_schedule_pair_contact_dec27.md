# The local contact of two supercurrents on the common schedule and in the original products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, E12.2 and E15.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 27 December 2026 UTC.
Input main **a2b86692fb5ed3d94287b00247ac9cf6a46db63a**. Use
[Null operators](overlap_schedule_null_operators_dec26.md), blob **bd745e458279910f444eaa5ad59139a968b680b9**,
[Coinciding points](overlap_coinciding_ward_dec25.md), blob **f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**,
[Current contacts](overlap_current_contacts_dec26.md), blob **45912f1080e1fef6680f00a638a5fa509117777d**,
[Ward numbers](overlap_ward_numbers_dec26.md), blob **104952de812bf6e26c15c6c6e9cc9f2222f0ff49**,
[Algebra](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**,
[Older fields](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**,
[Generation](overlap_schedule_generation_dec26.md), blob **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**,
[Symmetry](overlap_schedule_symmetry_dec26.md), blob **3d37f7dc1b91786a7556e9a66f32785911267f97**,
[Matching](overlap_current_comparison_matching_dec26.md), blob **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**,
[Low contacts](overlap_current_comparison_contacts_dec26.md), blob **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**,
[Field equations](overlap_schedule_field_equations_dec26.md), blob **674823e519b703f01a1f50f78ac91f3258a65b38**,
[Breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**, and
[the original identity](double_current_legendre_contacts_dec08.md), blob **b7e0a3ef6ad909ba5007fa9b676501a9a087f98a**.

E13.2 asks for the local contact of two supercurrents, for any number of them at one point, and that "the complete
original current-current contact and every extension" agree in one prescription. Two constructions of the products are
in use. The older one has a fixed block ratio, and its contacts are known explicitly. The newer one has a ratio that
grows towards the cutoff, the common schedule. It has fields of all dimensions, and for it only the existence and the
size of the contacts were known. Here the two are put together.

* **Two currents.** In every renormalized product on the common schedule the divergence of $T(\bar JJ)$ is the stress
  tensor with the coefficient $a$ of the supersymmetry algebra, one improvement with a fixed coefficient, and one
  bilinear with a derivative on the position of the divergent current. The sum of the last terms for the two currents
  is fixed. There is no surface term, no gauge term and no other field (Theorem 1).
* **Any number of currents.** There are products on the common schedule that agree with the older ones on all words of
  currents and bilinears, with all coincidences. Their Ward identities have the same local terms: for one, two and
  three labels at the point of the current, and no others. The products with one stress tensor agree as well, if of
  one of the two kinds of currents at most two occur (Theorem 2).
* **Numbers.** If the vacuum energy density is zero, the remaining numbers in these identities can be removed for any
  number of currents on the common schedule too (Theorem 3).
* **The original contact.** The modified original lattice variation, with its actual current mixing, bosonic and fermionic terms, the breaking of the lattice action and the subtractions of the completed product, has the same combined continuum contact (Theorem 4).

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes. No
grade is changed here.

*Research integration correction (27 December UTC): the original author head 6bd55f02e48047b7962258a26a5b3b32ac586595 is preserved in Git ancestry. Theorems 1–3 and checker are unchanged. Theorem 4 now uses the direct exact modified current row and completed finite-difference contact forest rather than assuming all FE null rows are summation-by-parts rows. The signed independent repair and original scope audits accompany this file. No grade claim.*


## 1. Notation and statements

**The two functionals.** $\omega$, $Z[\eta;W]$, the completed products $T$ and the words $W$ are those of Null
operators §1. $\omega_1$ is the older functional on the same sequences, and $r$ is the map of Older fields, Theorem 2:
products of centered fields of dimension at most $\frac92$ at positive distances have the same values, if the field
$V$ of $\omega_1$ is replaced by $rV$. We write
$J_{\mu\alpha},\bar J_{\mu\dot\alpha},R_\lambda,\chi,\bar\chi,\Theta_{\mu\nu}$ for the images under $r$ of the fields
of Current contacts §1, with their normalization, and $\mathcal C^1,\mathcal C^3,t^\mu,\varsigma,a$ as in Algebra (3),
(5), (17). $\Theta_{\mu\nu}$ is one symmetric representative with mean zero. $\mathcal N$ is the space of the null
fields: those that are numbers beside all $W$.

A *low field* is an element of $V_3$ or $V_{7/2}$. These are $6+24$ fields, and the currents and bilinears are among
them. $\sigma=4-\Delta$ is $1$ on $V_3$, $\frac12$ on $V_{7/2}$ and $0$ for $\Theta$. A *low word* is a product of
several completed products of low fields at positive distances from each other. $h|$ is the restriction of a function
of several positions to one common point. $O(h|)$ is the field $O$ with this profile. Repeated indices are summed.

**Products.** An *admissible change* of $T$ is one of Null operators, Proposition 1: each set of at least two labels
at one point can be replaced by local fields and numbers at that point, with constant coefficients, such that
dimension plus number of derivatives is at most $4-\sum\sigma_i$. The mean of a single field can be subtracted. $T'$
is *a product on the common schedule* if it is $T$ or an admissible change of $T$. If the vacuum energy density is
zero, the rotation-covariant product of [Covariance](overlap_full_action_covariance_dec26.md), blob
**1557853631869268666bd7bf68d3ff42cfce6106**, is one.

**Theorem 1 (two currents).** *Let $T'$ be any product on the common schedule. (a) There are $c_{\mu\nu},c'_{\mu\nu}$
in $V_3$ and numbers $n,n'$ with at most four derivatives such that for all $h\in C_c^\infty(\mathbb R^8)$, beside all
$W$ away from $\operatorname{supp}h$,*
$$
 \begin{aligned}
  T'(\bar J_{\mu\dot\alpha}J_{\nu\alpha})(\partial^x_\mu h)&=a\,t^\rho_{\alpha\dot\alpha}\big(\Theta+\tfrac12\mathcal C^1+\tfrac\varsigma4\mathcal C^3\big)_{\nu\rho}(h|)
         +c_{\mu\nu}\big((\partial^x_\mu h)|\big)+n(h),\\
  T'(\bar J_{\mu\dot\alpha}J_{\nu\alpha})(\partial^y_\nu h)&=-a\,t^\rho_{\alpha\dot\alpha}\big(\Theta-\tfrac12\mathcal C^1+\tfrac\varsigma4\mathcal C^3\big)_{\mu\rho}(h|)
         -c'_{\mu\nu}\big((\partial^y_\nu h)|\big)-n'(h),
 \end{aligned}                                                                                                                             \tag{1}
$$
$$
       \boxed{\ c_{\mu\nu}+c'_{\mu\nu}=a\,\big(t^\mu_{\alpha\dot\alpha}R_\nu-t^\nu_{\alpha\dot\alpha}R_\mu\big)\ } .                                                                     \tag{2}
$$
*For $T'(JJ)$ and $T'(\bar J\bar J)$ the first terms are the fluxes $\mathsf q_\alpha J_{\nu\beta}$ and
$\bar{\mathsf q}_{\dot\alpha}\bar J_{\nu\dot\beta}$, which are improvements, and $c+c'=0$.*

*(b) An admissible change of the product of the two currents replaces $c,c'$ by $c+e,c'-e$, and each $e_{\mu\nu}$ in
$V_3$ occurs. So one can reach $c=c'=\frac a2(t^\mu R_\nu-t^\nu R_\mu)$, and $c=c'=0$ for equal currents. The terms
with $(h|)$ in (1), and (2), do not change.*

*(c) Let $O_1,\dots,O_m$ be local fields of any dimensions. The coefficients in the identity (5) of Null operators can
be chosen such that for $T'(\bar J_{\mu\dot\alpha}J_{\nu\alpha}O_1\cdots O_m)(\partial^x_\mu h)$, with any
coincidences of the positions, the terms in which only $J_\nu$ meets the divergent current are (1), with the same $a$,
$c$, $n$.*

**What the contact consists of.** This is the list asked for in E13.2.

* *Stress tensor.* The coefficient $a>0$ is that of $\{\mathsf q,\bar{\mathsf q}\}=a\,\partial$. It is the same in all
  products and for both currents.
* *Improvement.* $\frac12\mathcal C^1$ and $\frac\varsigma4\mathcal C^3$ are the only two covariant combinations of
  the $\partial_\lambda R_\tau$ that are conserved identically. Their coefficients are fixed.
* *Derivative term.* $c$ can be moved to the other current, but by (2) it cannot be removed from both.
* *Surface term.* There is none. $\mathcal C^1$ and $\mathcal C^3$ are of the form
  $\partial_\kappa\Sigma_{[\nu\kappa]\rho}$, so their flux is zero. For $h=f\otimes g$ with $f=1$ near
  $\operatorname{supp}g$ the term with $c$ vanishes, and of $n$ only the number $m\,t^\nu_{\alpha\dot\alpha}\int g$ of
  Algebra (23) is left. It is zero if the vacuum energy is.
* *Gauge term.* There is none, since all fields here are gauge invariant.
* *Field equations.* $\Theta$ is a field modulo $\mathcal N$. Another representative changes (1) by a null field. This
  is zero beside $W$, and beside further labels at the same point it is one more contact of the form of Null
  operators, Theorem 1.

**Theorem 2 (any number of currents).** *Let $T_1$ be the older product in the standard scheme of Current contacts,
Lemma 1, on currents, bilinears and at most one $\Theta$, and with no change of the products of the other low fields.
There is a product $T^*$ on the common schedule with the following properties.*

*(a) For all low fields $A_i$, all smooth functions $\Phi$ of the positions with compact support and all low words*
$$
           \boxed{\ \omega\big(T^*(rA_1\cdots rA_n)(\Phi)\;rW\big)=\omega_1\big(T_1(A_1\cdots A_n)(\Phi)\,W\big)\ } .                                                 \tag{3}
$$
*$rW$ is the low word $W$ with the images of its labels and with $T^*$ in the place of $T_1$.*

*(b) $T^*$ has the properties (S1)–(S3) and (9) of Current contacts. Let $A_1,\dots,A_n$ be currents and bilinears.
Beside all words $W$ of local fields away from the supports*
$$
  T^*(p\!\cdot\!J_\varepsilon\,A_1\cdots A_n)=\sum_iT^*\big(C_\varepsilon(p;A_i)A_{\{i\}^c}\big)+\sum_{i<j}T^*\big(C_\varepsilon(A_i,A_j)A_{\{i,j\}^c}\big)
         +\sum_{i<j<k}T^*\big(C_\varepsilon(A_i,A_j,A_k)A_{\{i,j,k\}^c}\big)                                                                    \tag{4}
$$
*up to numbers, and the same for $\bar J$. The contacts are the tensors (3), (12), (13) and Theorem 1 (c) of Current
contacts, with the same $a$ and $\varsigma$.*

*(c) Let $A_K$ be a set of bilinears and of $n_J$ currents $J$ and $n_{\bar J}$ currents $\bar J$ with
$\min(n_J,n_{\bar J})\le2$. Then (3) holds up to numbers for $T^*(\Theta_{\mu\nu}A_K)$ as well.*

*Up to numbers* means here: up to terms in which some of the labels are replaced by a number supported at one point.
For the generating functionals such numbers are a common factor of $Z[\eta;W]$ for all $W$. In (c) we give no bound
for the number of derivatives in them.

So, up to numbers, all terms of (4) without $\Theta$ agree with those of the older identity one by one. The terms with
$\Theta$ agree one by one for at most six currents among the $A_i$. For more currents their sum agrees.

**Theorem 3 (numbers).** *$T^*$ in Theorem 2 can be chosen such that the numbers in (4) are equal to those of the
older identity. If the vacuum energy density $e$ of the older functional is zero, $T^*$ can be chosen such that (4)
holds without any numbers, for each $n$ and beside each $W$.*

**Theorem 4 (the original contact, with the modified row and its completed subtractions).** *Let $\mathcal E_1,\mathcal E_2$ be the two lattice equations in Breaking §1 in the output spin channel of $\bar J_{\dot\alpha}$, and $\delta^q_f$ the variation (2) there. Use the charge projection of Breaking (18). Let $k_1,q_N,\hat u,w,\Lambda_N$ be the actual coefficients of Breaking (8),(12), and let $\kappa\ne0$ be the fixed normalization of the image $\bar J=r\bar J^{\rm old}$ relative to $J^u$ in that spin channel. All quantities are on the same common trajectory and at the same cutoffs and periods.*

*At each cutoff define the following odd raw insertions:*
$$
 A_N(f)=-\frac{\kappa}{a_N\Lambda_N}\mathcal D_N[w](f),\qquad
 R_N(f)=-\frac{\kappa k_1}{a_N\Lambda_N}(\mathcal E_1-q_N\mathcal E_2)^{(-)}(f),\qquad
 G'_N(f)=R_N(f)-A_N(f).
$$
*The charge label $(-)$ denotes the channel of Breaking (8); exchange the chiralities and use their own reflected or rotated coefficients for the other channel. In particular $G'_N=-\kappa k_1 G^{(-)}$ in the notation of Breaking (13).*

*Complete $A_N$ by Products, using its exact expression in the low current stencils on the finite-difference and derivative profiles in the proof below. For all local polynomial fields $O_1,\ldots,O_m$, all compact smooth tests $f$ and $\Phi$, and $W$ a product of local fields at positive support/read distance from these tests, one has*
$$
\begin{aligned}
 &\omega\big(T(\bar J_{\mu\dot\alpha}O_1\cdots O_m)(\partial_\mu f\otimes\Phi)\,W\big)\\
 &\quad=\lim_d\lim_N\omega_{d,N}\Big(\delta^{R_N}_f[T_N(O_1\cdots O_m)(\Phi)\,W]
      +\sum_{K\ne\varnothing}\pm C_N^*(f;O_K)\,T_N(O_{K^c})(\Phi)\,W\Big).
\end{aligned}\tag{5}
$$
*Here $\delta^{R_N}_f$ is exactly $-\kappa k_1(a_N\Lambda_N)^{-1}\delta^{q_N}_f$ on the charge $+1$ part of the word in this channel. Its terms acting on the separated spectator $W$ can equivalently be omitted in this limit. The notation $C_N^*(f;O_K)T_N(O_{K^c})(\Phi)$ means evaluation on the original joint test, with the positions in $K$ and the current position identified according to the contact prescription. The counters are the actual linear-label contact coefficients, including numbers and the translation scalar correction. They are the sum of the Products completion coefficients of $A_N$ and the coefficients $c_N(G'_N;O_K)$ of Breaking (14). At finite cutoff the former retain the exact current finite-difference profiles: a centered difference divided by $a_N$ counts as one profile derivative. The local degree bound in these units is $w_K=\frac92+\sum_{i\in K}(\Delta_i-4)$. No assertion is made that every finite-difference profile evaluation is itself an exact ordinary Taylor jet of this order in the original test $f$ at a single point. The limiting local fields and ordinary profile derivatives of the contacts are those of Theorems 1–3 and Null operators, Theorem 1.*

*For $m=1$ and $O_1=J_{\nu\alpha}$ the left side is the first line of (1), with $h=f\otimes g$. If $f=1$ near $\operatorname{supp}g$ it is $a\,t^\rho_{\alpha\dot\alpha}(\Theta+\frac12\mathcal C^1+\frac\varsigma4\mathcal C^3)_{\nu\rho}(g)$, up to the number $m\,t^\nu_{\alpha\dot\alpha}\int g$. The number is zero if the vacuum energy is. For currents and bilinears the change from $T$ to $T^*$ in Theorems 2–3 gives (4) with its stated numbers or, for $e=0$, without numbers. All these statements concern the combined modified variation and its subtractions.*

## 2. Proof of Theorem 1

*Form.* $V=\sum_\mu\bar J_{\mu\dot\alpha}e_\mu$ is in $\mathcal N_{9/2}$, by Symmetry, Lemma 1 (a), and its number is
zero since it is odd. Null operators, Theorem 1, with Proposition 1 there, holds for $T'$. For the one label
$J_{\nu\alpha}$ it has $W_A=\frac92-\frac12=4$. So there are $C_\beta\in\mathcal V_{4-|\beta|}$ and numbers with
$|\beta|\le4$. $\beta$ counts derivatives in $y-x$ at fixed $x$, that is
$\partial^y=(\partial^x+\partial^y)-\partial^x$. Move the total derivative to the field. The lowest dimension is
three, so
$$
       T'(\bar J_{\mu\dot\alpha}J_{\nu\alpha})(\partial_\mu^xh)=O(E_\nu;h|)+c_{\mu\nu}\big((\partial_\mu^xh)|\big)+n(h),\qquad E_\nu\in\mathcal V_4,\quad c_{\mu\nu}\in V_3 .                    \tag{6}
$$
For $h=f\otimes g$ with $f=1$ near $\operatorname{supp}g$ the left side is the flux of $\bar J_{\dot\alpha}$ around
$J_\nu(g)$, and the second term is zero. This is a product at positive distances of fields of dimension $\frac72$. So
by Older fields (10) and Algebra (17) it is
$a\,t^\rho r(\Theta+\frac12\mathcal C^1+\frac\varsigma4\mathcal C^3)_{\nu\rho}(g)$ beside all words of low fields, up
to numbers. By Older fields, Theorem 3, this holds beside words of all fields of dimension at most $\frac92$. By Older
fields, Theorem 2 (c), $r(R_\lambda e_\mu)=(rR_\lambda)e_\mu$ modulo $\mathcal N$. By Generation, Corollary 1 (b), the
equation then holds beside all $W$. This is the first line of (1). The second line is the same for $J$, after the
exchange of the two odd labels.

*The rule (2).* Put $h=\partial^y_\nu\Psi$ in the first line and $h=\partial^x_\mu\Psi$ in the second line, and sum.
The left sides are equal. As in the proof of (14) of Coinciding points the terms with $\Theta$ and $\mathcal C^3$
cancel by conservation, and the terms with $\mathcal C^1$ give the right side of (2). So the difference $e_{\mu\nu}$
of the two sides of (2) satisfies
$$
       e_{\mu\nu}\big((\partial^x_\mu\partial^y_\nu\Psi)|\big)=\text{number}\qquad\text{for all }\Psi .                                               \tag{7}
$$
Let $B_\mu=(\partial^x_\mu\Psi)|$ and $S_{\mu\nu}=(\partial^x_\mu\partial^x_\nu\Psi)|$. These are arbitrary functions,
with $S$ symmetric, and $(\partial^x_\mu\partial^y_\nu\Psi)|=\partial_\nu B_\mu-S_{\mu\nu}$. So the symmetric part of
$e$ is null, and it is zero because $V_3\cap\mathcal N=0$. The rest gives
$\sum_\nu\partial_\nu e_{\mu\nu}\in\mathcal N$ for each $\mu$. The derivatives $\partial_\nu v_i$ of a basis of $V_3$
are independent modulo $\mathcal N$. For $\omega_1$ this is shown in Ward numbers, after (26), for the neutral ones,
and for the two charged ones by their free limits. $r$ carries it over, since its kernel is the space of the older
null fields. So $e=0$. No covariance of $T'$ is used. For equal currents the right side of (2) is replaced by zero in
the same way, because $\mathsf q_\alpha J_{\mu\beta}$ is symmetric in $\alpha,\beta$.

*(b)* The change $u(\bar J_\mu,J_\nu)(\Phi)=e_{\mu\nu}(\Phi|)$ has dimension $3=4-\sigma_{\bar J}-\sigma_J$. By (1) it
adds $e_{\mu\nu}((\partial^x_\mu h)|)$ to the first and $e_{\mu\nu}((\partial^y_\nu h)|)$ to the second line. For
equal currents $c'_{\mu\nu;\alpha\beta}=c_{\nu\mu;\beta\alpha}$, so $c+c'=0$ says that $-c$ has the symmetry of
$T'(JJ)$.

*(c)* By Null operators, Theorem 1, the coefficients $C_{A,\beta}$, $s_{A,\beta}$ depend on $V$ and on the fields in
$A$ only. By Corollary 1 (a) there they are unique up to null fields, and a change by a null field moves its contacts
to larger sets. $\square$

*The two improvements.* A combination $k^{\lambda\tau}_{\nu\rho}\partial_\lambda R_\tau$ with
$\partial_\nu\partial_\lambda R_\tau k^{\lambda\tau}_{\nu\rho}=0$ identically has $k$ antisymmetric in $\nu,\lambda$.
The proper signed permutations have two invariant tensors of this kind, and they give $\mathcal C^1$ and
$\mathcal C^3$. The free coefficient $e$ in (b) is one of five covariant tensors for $\bar JJ$, and one of four if all
rotations are asked for. The checker counts them.

## 3. Proof of Theorem 2

**Step 1: low fields.** Let $T_1^{\min}$ be the minimal scheme of Coinciding points, Lemma 1. By Low contacts (3) and
§4, in the two successive limits,
$$
      \omega_1\big(T_1^{\min}(A_1\cdots A_n)\,\cdots\big)=\sum_\pi\pm\,\omega\Big(T\Big(\prod_{B\in\pi}v_B(A_B)\Big)\cdots\Big)                                    \tag{8}
$$
for all products of low fields and all coincidences. On one label $v$ is the matrix $U$, that is $r$ on low fields, by
Older fields, Theorem 2 (c). On two odd labels $v_B$ is a bilinear without derivative and a number. On all other sets
it is a number, with at most $4-\sum_B\sigma_i$ derivatives. $T_1$ differs from $T_1^{\min}$ on low fields by a
bilinear for each pair of currents, and by numbers if we want them (Current contacts, Lemma 1). The composition of the
two changes has the same form. Only a pair of odd labels gives a field. So the bilinear from such a pair can occur in
a further block only in a number. Its $\sigma=1$ is the sum of those of the two labels, so the bounds hold. $r$ is
invertible on low fields. So there is an admissible change of $T$ that acts on sets of low fields only, and for which
(3) holds. The change commutes with the proper signed permutations, the reflections, the translations and the charge,
since $T$ and $T_1$ do, and since there are no null fields in $V_3$. For numbers take the mean over the finite group.
A set that contains another label is not changed so far.

**Step 2: (S1).** $T^*(\bar JJ)$ satisfies (1) with some $c$. Compare the first line beside one bilinear $B(g)$ with
that of $T_1$, which has $c_1=\frac a2(t^\mu R_\nu-t^\nu R_\mu)$. By (3) the left sides are equal, and by (10) of
Older fields so are the terms with $h|$. So $v_{\mu\nu}=(c-r c_1)_{\mu\nu}\in V_3$ has $\omega(v_{\mu\nu}(f)B(g))=0$
for all $f,g$ with disjoint supports and all $B\in V_3$, for each $\mu$, since the $(\partial^x_\mu h)|$ are
arbitrary. The reflected two-point matrix of $V_3$ is strictly positive, by Matching §§2–3 with (6). So $v=0$, and
$c'=c$ by (2). For equal currents the argument is the same.

**Step 3: translations.** Let $E=T^*(A_1\cdots A_n)(\Phi)$ with currents and bilinears, and
$\partial_\nu E=-T^*(A_1\cdots A_n)(\sum_i\partial_{i\nu}\Phi)$. Let $\mathsf p_\nu E$ be the flux of $\Theta_\nu$
around $E$.

**Lemma 1.** *Nothing is assumed on the vacuum energy. (a) $\omega((\mathsf p_\nu E-\partial_\nu E)W)=0$ for all $W$
away from $\operatorname{supp}\Phi$. (b) Consider Null operators, Theorem 1, for $V=\sum_\mu\Theta_{\mu\nu}e_\mu$ and
sources of currents and bilinears. The coefficients can be chosen such that the only terms without a derivative on
$f$, numbers included, are those of one label $A$, and they are $-A(\partial_\nu g)$.*

*Proof.* *Beside low words.* By Null operators, Theorem 3,
$a\,t^\nu_{\alpha\dot\alpha}\mathsf p_\nu E=\{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}E$ beside all $W$. This
holds around $T(e^{O(\eta)})$, so also around $E$, which is a finite sum of such products. Beside a low word $W$ the
right side is the value of low words: the two currents of the fluxes, $E$ and $W$ are at positive distances. By (3)
its value is that of $T_1$. There the algebra on composites is Coinciding points, Theorem 4 with Theorem 5:
$\{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}E_1=a\,t^\nu_{\alpha\dot\alpha}\partial_\nu E_1$. By (3) again this
is the value of $a\,t^\nu_{\alpha\dot\alpha}\partial_\nu E$. The four matrices $t^\nu$ are independent. This gives the
first statement beside low words, $W=1$ included.

*Beside all words.* Use induction on the number of labels. For one label it is Symmetry (2), and we choose the element
$-Ae_\nu$ as the coefficient. Its number is zero, by the value for $W=1$. Let the coefficients and numbers without a
derivative on $f$ vanish for all sets with $2,\dots,k-1$ labels, and let $|A|=k$. By (5) of Null operators with $f=1$
near the support of $\Phi$
$$
       \mathsf p_\nu E-\partial_\nu E=\sum_\kappa\Big[O\big(C_\kappa;(\partial^\kappa\Phi)|\big)+s_\kappa\!\int(\partial^\kappa\Phi)|\Big],                                                                 \tag{9}
$$
where $\kappa$ counts derivatives in the differences of the positions of $A$. So the functions
$(\partial^\kappa\Phi)|$ are arbitrary, and each term of the sum is zero beside all low words. By (6) of Null
operators $C_\kappa\in\mathcal V_{5-\sigma_A}$ and $\sigma_A\ge1$, so its dimension is at most four. By Older fields,
Theorem 3, each field of dimension at most $\frac92$ is approximated by low words with supports close to its own. So
by the proof of Generation, Corollary 1 (b), $C_\kappa$ is the number $-s_\kappa$ beside all words of fields of
dimension at most $\frac92$. By that corollary it is so beside all $W$, and $C_\kappa\in\mathcal N$. By Null
operators, Corollary 1 (a), we can subtract the operator of $C_\kappa$ with $F=f\prod\partial^\kappa\eta$. It removes
$C_\kappa$ and $s_\kappa$ for $A$ and changes only sets with more labels. $\square$

**Step 4: (S2), (S3) and the tensor with itself.** We now extend $T^*$ to sets with $\Theta$. The changes that are
needed have the form $(\Theta,O)\to O$ for low $O$, $(\Theta,j,j')\to V_3$ for two currents, and
$(\Theta,\Theta)\to V_4$ or $\partial V_3$. They are admissible: $\sigma_\Theta=0$, and in the four cases dimension
plus derivatives is $4-\sigma_O$, $3$, $4$ and $4$. They do not act on products of low fields, so (3) remains true.
The proofs of Theorem 3 of Coinciding points, of Lemmas 1–3 and Theorem 1 of Current contacts use the following
properties of the product, and no other property of $\omega_1$.

1. *The identity (9), (10) of Coinciding points*, for $J$, $\bar J$ or $\Theta_\nu$ with the lists that occur. This is
   Null operators, Theorem 1. The bound $W_A=\bar w-\sigma_A$ with $\bar w=\frac92$ or $5$ is the bound (10) there.
   The contact on a set does not depend on the other labels. The terms with one label and without $\partial^x$ are the
   flux modulo $\mathcal N$. By Corollary 1 (a) there we choose them equal to the tensors in item 4. So for $J$ with
   $\Theta$ no field of dimension $\frac92$ is left, and for $\Theta$ with $\Theta$ none of dimension $\frac92$ or
   $5$, although the bound allows them. For the sets with two or more labels that occur the bound is at most $4$.
2. *Covariance.* The contacts commute with the proper signed permutations and with the charge modulo four. One takes
   the mean of the coefficients over the finite double cover. This is allowed, since $T^*$ is covariant.
3. *Independence.* There are no null fields in $V_3$ and $V_{7/2}$. The $\partial_\lambda R_\tau$ and
   $\partial_\lambda\chi,\partial_\lambda\bar\chi$ are independent modulo $\mathcal N$. The symmetric traceless part
   of $\partial_\lambda R_\tau$ is not zero, and the components of $\Theta$ are independent of these fields. $\Theta$
   is symmetric and conserved beside all $W$, by Symmetry, Lemma 1 (a). These hold for $\omega_1$ and are carried over
   by $r$, which commutes with the signed permutations modulo $\mathcal N$.
4. *Fluxes on single fields.* The fluxes of $J$, $\bar J$, $\Theta_\nu$ and of the rotations on
   $J,\bar J,R,\chi,\bar\chi,\Theta$ are the tensors (13)–(18), (33), (38) of Algebra. They are values at positive
   distances, of fields of dimension at most $\frac92$. So (10) of Older fields and Generation, Corollary 1 (b), carry
   them over, as in §2.
5. *The flux of $\Theta_\nu$ on composites* of currents and bilinears, with the terms without $\partial^x$. This is
   Lemma 1.
6. *The freedom to change the product* by the terms listed above, by pairs of currents, and by numbers. This is Null
   operators, Proposition 1.

For (S3) the proof in Current contacts also uses that $T(j_\mu B)(\partial_\mu^{y}\Psi)$ is a combination of single
fields of the multiplet for a second current $B$. This is (1). So (S2), (S3) and (9) of Current contacts can be
reached. The relations (5), (7), (8) there are obtained by using the identity twice in two orders, and their
consequences are linear algebra with the tensors in item 4. Hence (4) with the contacts stated. In (4) $W$ is any word
of local fields, since items 1 and 5 are proved beside all of them.

**Step 5: products with one tensor.** Let $\mathsf h$ be the source of $\Theta$, $j$ those of the currents and
bilinears, and $G_W[\mathsf h;j]=Z[\mathsf h,j;W]/Z[\mathsf h,j;1]$ for $T^*$, with a low word $W$, and $G^1_W$ the
same for $T_1$. By (3) $G_W[0;j]=G_W^1[0;j]$. Let $D_K(g;W)$ be the part of $\partial_{\mathsf h}(G_W-G_W^1)$ at
$\mathsf h=0$ with the labels $A_K$, on a function $g$ of the positions, with the indices $\nu\rho$ of
$\Theta_{\nu\rho}$. (c) says that $D_K=0$. This is shown by induction on $|K|$, for all $W$ at once. The case
$K=\varnothing$ is included in (i) below.

*Support.* Let the positions fall into two groups at a positive distance. Let $j_1$ be the sources near $\Theta$ and
$j_2$ the others. Both products factorize, and with $W''=T(e^{O(j_2)})$ and $W'=W''W$
$$
          G_W[\mathsf h;j_1+j_2]=\frac{Z[\mathsf h,j_1;W']}{Z[\mathsf h,j_1;W'']}=\frac{G_{W'}[\mathsf h;j_1]}{G_{W''}[\mathsf h;j_1]} .
$$
On the right there are fewer labels next to $\Theta$. So $D_K=0$ here by the induction hypothesis, and $D_K$ is
supported on the total diagonal.

*(i) The currents.* The quotient $G_W$ satisfies the identities without numbers, since a number multiplies both
$Z[\cdot;W]$ and $Z[\cdot;1]$. Let $1,\dots,n_J$ be the labels $J$ in $K$. Take (4) for $\bar J_{\bar\varepsilon}$
with the list $J(\psi)A_K$, and the same identity for $T_1$. By (3) all terms without $\Theta$ agree. $\Theta$ occurs
with $J(\psi)$ removed, at its position $y$, and with the label $i\le n_J$ removed, at its position $y_i$. Let the
test function $h$ vanish if the position $x$ of the divergent current is one of the $y_i$. Then only the first term is
left, and $t^\rho_{\alpha\dot\alpha}D_{K;\nu\rho}(h|_{x=y};W)=0$ for all $\nu,\alpha,\dot\alpha$. The $t^\rho$ are
independent. The function $h=\prod_i(x-y_i)_{\lambda_i}\,g$, with a cutoff in $x$, is allowed. Let $\xi_i$ be the
position of $A_i$ minus that of $\Theta$. So
$$
           D_K\Big(\prod_{i\le n_J}\xi_{i\lambda_i}\;g\,;W\Big)=0\qquad\text{for all }g\text{ and all }\lambda_1,\dots,\lambda_{n_J},                                           \tag{10}
$$
and $D_K=0$ if $n_J=0$. The same holds for the labels $\bar J$, with $J_\varepsilon$ and $\bar J(\bar\psi)$.

*(ii) The tensor.* By (S3) the divergence of $\Theta$ in both products has contacts with one label only, and they are
the same. By (3) their terms agree. So $D_{K;\nu\rho}(\partial^x_\nu g;W)=0$, where $x$ is now the position of
$\Theta$ and $\partial^x$ is taken at fixed positions of $A_K$.

*Algebra.* The products are bounded by $C^m$ norms of the test function, so $D_K$ is a distribution of finite order on
the total diagonal, and $D_{K;\nu\rho}(g;W)=\sum_kd^k_{\nu\rho}((\partial_\xi^kg)|)$. Let
$d_{\nu\rho}(p)=\sum_kd^k_{\nu\rho}p^k$, a polynomial in the variables $p_i\in\mathbb R^4$, one for each $\xi_i$. Its
coefficients are functionals of functions of $x$. Let $P$ be the transposed derivative on them. Then (ii) says
$$
            \sum_\nu\Big(P-\sum_ip_i\Big)_\nu\,d_{\nu\rho}(p)=0,\qquad d_{\nu\rho}=d_{\rho\nu},                                                       \tag{11}
$$
and (10) says $\partial_{p_{1\lambda_1}}\cdots\partial_{p_{n_J\lambda_{n_J}}}d=0$ for all components.

* *$n_J=1$.* $d$ does not depend on $p_1$. The coefficient of $p_{1\nu}$ in (11) is $d_{\nu\rho}=0$.
* *$n_J=2$.* Apply $\partial_{p_{1\lambda}}\partial_{p_{2\kappa}}$ to (11). This gives
  $\partial_{2\kappa}d_{\lambda\rho}+\partial_{1\lambda}d_{\kappa\rho}=0$. The first term does not depend on $p_1$ and
  the second not on $p_2$. So $\partial_{2\kappa}d_{\lambda\rho}=m_{\kappa\lambda\rho}$ and
  $\partial_{1\lambda}d_{\kappa\rho}=-m_{\kappa\lambda\rho}$, with $m$ independent of $p_1,p_2$, and
  $d_{\nu\rho}=-p_{1\lambda}m_{\nu\lambda\rho}+p_{2\lambda}m_{\lambda\nu\rho}+n_{\nu\rho}$. Since $d$ is symmetric,
  $m$ is symmetric in its first and third and in its second and third index, so it is totally symmetric. The terms
  quadratic in $p_1$ in (11) are $p_{1\nu}p_{1\lambda}m_{\nu\lambda\rho}=0$. So $m=0$, and $n=0$ as in the first case.

So $D_K=0$ if $\min(n_J,n_{\bar J})\le2$. Smaller sets satisfy the same condition.

*The numbers in (c).* It remains to see that the common factor is local. Let the positions fall into two groups as
above, with $j_2\ne0$. Then $Z[\mathsf h,j_1+j_2;1]=G_{W''}[\mathsf h;j_1]\,Z[\mathsf h,j_1;1]$. So the part of
$\log Z[\mathsf h,j;1]$ that is linear in $\mathsf h$ and contains labels of both groups comes from $G_{W''}$, and it
agrees for the two products. Hence for the labels $A_K$ the difference of $\partial_{\mathsf h}\log Z[\mathsf h,j;1]$
at $\mathsf h=0$ is supported on the total diagonal. It is translation invariant and of finite order, so it is a
number supported at one point. $\square$

*Remark.* For three $J$ and three $\bar J$ the conditions (10) and (11) have solutions, for example
$d_{\nu\rho}=s_\kappa s_\lambda b_{\nu\kappa\rho\lambda}$ with $s=P-\sum p_i$ and $b$ with the symmetries of the
curvature tensor. Dimensional analysis excludes such terms, but we have no proof that the difference of the two
products has this property. It is used nowhere.

**Corollary 1 (order of the collisions).** *For $T^*$, currents and bilinears, and low words $W$, Theorem 2 of Current
contacts holds: away from the total diagonal the product depends only on the products of fewer labels and not on the
order in which the labels are brought together, and in nested limits (16) there the only counterterm with a field is
one bilinear for each pair of currents. The divergences of any number of currents in one product can be taken in any
order.*

*Proof.* Both sides of the statements are values in (3), with the bilinears $rv$ in the place of $v$. The scales $a_q$
and the ratio $L$ in (16) there are those of the older integration. The last sentence is Null operators, Corollary 1
(c). $\square$

## 4. Proof of Theorem 3

**Sources.** Let $j$ be the sources of the currents and bilinears and $\mathsf h$ that of $\Theta$. The *weight* of a
local functional counts one for a derivative, $\sigma$ for a source and $-\frac12$ for $\varepsilon$, as in Ward
numbers §1. Let $W_0[j]+W_1[\mathsf h;j]+O(\mathsf h^2)$ be the logarithm of the generating functional of $T^*$ with
$W=1$, and $W_0^1,W_1^1$ the same for $T_1$, where $T_1$ includes a choice of the numbers. By (3) we can choose $T^*$
with $W_0=W_0^1$. The contacts in (4) are the same tensors. So with the operator $S_\varepsilon$ and with
$\theta_\varepsilon(j)$ of Ward numbers (3)
$$
   S_\varepsilon W_0+W_1[\theta_\varepsilon(j);j]=a_\varepsilon[j],\qquad S_\varepsilon W_0+W^1_1[\theta_\varepsilon(j);j]=a^1_\varepsilon[j].                                                    \tag{12}
$$
$a_\varepsilon$ is a local functional of weight at most four, by (6) of Null operators. It is the same beside all $W$.
With $D=W_1-W_1^1$
$$
            b_\varepsilon[j]:=a_\varepsilon[j]-a_\varepsilon^1[j]=D[\theta_\varepsilon(j);j] .                                                                                    \tag{13}
$$
$D$ is a distribution. For sets with at least three $J$ and three $\bar J$ we do not know that it is local, and for
the others we have no bound for the number of derivatives. But (13) is enough.

**Lemma 2.** *There is a local functional $u[\mathsf h;j]$, linear in $\mathsf h$, of weight at most four, covariant
under proper signed permutations and charge, with at least one source $j$ in each term, such that
$b_\varepsilon[j]=u[\theta_\varepsilon(j);j]$.*

*Proof.* The part of $b$ with one source $j$ is $D[\theta_\varepsilon(j);0]$. It is zero, because $\Theta$ has mean
zero in both products. In this proof we use only functionals with at least two sources $j$, and $u$ with at least one.

*The form $\ell$.* Let $w$ be the highest weight in $b$, and $b_w$ this part. The space of the local functionals of
weight $w$ that are linear in $\varepsilon$ has finite dimension. Let $\ell$ be a linear form on it with
$\ell(u[\theta_\varepsilon(j);j])=0$ for all $u$ of weight $w$. It is enough to show that $\ell(b_w)=0$ for all such
$\ell$.

*Test functions.* As in (22) of Ward numbers there are homogeneous polynomials $P_K$ in the differences of the
positions, of the degree $w+\frac12-\sigma_K$, such that $\langle b',P\Gamma\rangle=\ell(b')\int g$ for $b'$ of weight
$w$, and zero for $b'$ of lower weight. Here $\Gamma_n$ is a symmetric function of $n$ positions with
$\Gamma_n(z,\dots,z)=g(z)$. By the first paragraph of the proof of Lemma 10 there, with $w$ in the place of four,
$\theta^\top(P\Gamma)=0$ as a function. The reason is that $\Gamma_{|K|+1}$ has the same value for each current that
is moved to the point of $\varepsilon$, and that a polynomial that pairs to zero with every $u$ is zero. So the values
of $D[\theta_\varepsilon(j);j]$ on the test functions $P_K\Gamma_{|K|+1}$ vanish for each functional $D$ that is
linear in $\mathsf h$, local or not.

*Conclusion.* By (13) $\ell(b_w)\int g=\langle b,P\Gamma\rangle=0$. Hence $b_w=u_w[\theta_\varepsilon(j);j]$ with
$u_w$ of weight $w$. The operation $u\mapsto u[\theta_\varepsilon(j);j]$ and $b_w$ are covariant, so we can take the
mean of $u_w$ over the finite group. Replace $D$ by $D-u_w$ and continue with the next weight. $\square$

*Proof of Theorem 3.* The change of $T^*$ that replaces $W_1$ by $W_1-u$ is admissible. It changes only numbers of
sets with exactly one $\Theta$. So (3) and all contacts with fields remain. By (12) $a_\varepsilon$ becomes
$a_\varepsilon-u[\theta_\varepsilon(j);j]=a^1_\varepsilon$. This is the first statement. If $e=0$, take for $T_1$ the
product $T^\circ$ of Ward numbers, Theorem 1 (b). For it $a^1_\varepsilon=0$. $\square$

For almost every coupling in an interval the sequences can be chosen such that $e=0$: Symmetry, Proposition 1. In this
case (1) has no numbers for $T^*$, and with $c=c'$ it reads
$$
 \begin{aligned}
  T^*(\bar J_{\mu\dot\alpha}J_{\nu\alpha})(\partial^x_\mu h)&=a\,t^\rho_{\alpha\dot\alpha}\Big[\big(\Theta+\tfrac\varsigma4\mathcal C^3\big)_{\nu\rho}(h|)
        -\tfrac12\big(R_\nu((\partial^y_\rho h)|)-\delta_{\nu\rho}R_\lambda((\partial^y_\lambda h)|)\big)\Big],\\
  T^*(\bar J_{\mu\dot\alpha}J_{\nu\alpha})(\partial^y_\nu h)&=-a\,t^\rho_{\alpha\dot\alpha}\Big[\big(\Theta+\tfrac\varsigma4\mathcal C^3\big)_{\mu\rho}(h|)
        +\tfrac12\big(R_\mu((\partial^x_\rho h)|)-\delta_{\mu\rho}R_\lambda((\partial^x_\lambda h)|)\big)\Big].
 \end{aligned}                                                                                                                             \tag{14}
$$

## 5. Proof of Theorem 4 and the original coefficient

*Proof.* The current $r\bar J^{\rm old}$ is conserved beside all $W$ and is a combination of the same two currents, since $r$ commutes with the charge and signed permutations. By Short distance on the schedule, Theorem 4, blob **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**, it is $\kappa J^u$, with $\kappa\ne0$ by invertibility on the low fields. Line §1, blob **033ce6d20691f5d7dcf0cb69eda3142b63755f15**, gives the same identification.

We first identify the completed insertion of $A_N$. By Breaking (8) the third reading of the row $w$ is zero. In the formula (7) of [the supercurrent note](overlap_supercurrent_separated_dec25.md), blob **c7243f773b7215c5e43a3654569860108ad099b8**, its bare field contains only $S,T$, on the indicated discrete difference and derivative profiles. Its exact centered summation by parts is (14) there. Consequently $A_N(f)$ is the normalized current $\kappa J_N^{u_N}$ on $\partial_\mu f$, plus a finite linear combination of the same raw low current stencils on smooth profiles of size $O(a_N^2)$ relative to their bare normalization by $\Lambda_N^{-1}$. More precisely the difference of the centered first difference and the first derivative is $a_N^2 r_{N,\mu}(f)$, with $\|r_{N,\mu}(f)\|_{C^r}\le C_r\|f\|_{C^{r+3}}$ for every fixed $r$; this follows by Taylor's formula with integral remainder. Use the spin-signed profiles across the antiperiodic seam.

There is an exact singleton identification, not just an equality of two bare readings. [Conservation](overlap_physical_current_breaking_dec26.md), blob **477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**, §3 (2) is the transport of the summed raw current including $(h_Nt_N)^{-1}$. Its inverse is Products (3) in the same raw basis. The current has no lower reading and no singleton scalar. Conservation (3), applied to $\hat u$ of Breaking (8), gives the actual normalization $\Lambda_N$ of Breaking (12). The norm of the reference vector for the extra profiles is at most $C_\epsilon a_N^2 M_{0,N}^{2\epsilon}$. Thus we may complete the product of each summand of $A_N$ using the very same Products current and its actual profile. Products, blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**, §§2,4 and Derivatives, blob **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**, (8) make this operation multilinear on profiles, with their diagonal derivatives retained. The uniform test bound at fixed period of Limits, blob **6cb1cb6755310124994ad9b99596bf95b2c66336**, (1), §4, and the scalar correction of Translations, blob **5f988c639db34254db83b538ce41e709b3d2a66e**, (5),(6), show that the extra profiles tend to zero in every such completed product. This uses the completed products, not the unsubtracted left side of Breaking (18). Hence
$$
 \lim_d\lim_N\omega_{d,N}\big(T_N(A_N O_I)(f\otimes\Phi)W\big)
 =\omega\big(T(\bar J_{\mu\dot\alpha}O_I)(\partial_\mu f\otimes\Phi)W\big).
$$

The coefficient of the nilpotent source of $A_N$ is linear in that source. By the finite exponential of Products §4, exactly as in Field equations (18a),
$$
 T_N(A_N O_I)(f\otimes\Phi)=A_N(f)T_N(O_I)(\Phi)
       +\sum_{K\ne\varnothing}\pm C_N^A(f;O_K)T_N(O_{K^c})(\Phi).
$$
The coefficients $C_N^A$ include the scalar correction of Translations (5) and are independent of the spectators or labels outside $K$. Their local degree bound is that of Products (2),(4),(8) with the dimension of the current $7/2$ and one derivative of its input profile, i.e. $w_K$ as in the statement. Here they are evaluated on the actual finite-difference profiles just described.

By Breaking (8),(13), $A_N=R_N-G'_N$ exactly. The normalized row $G'_N=-\kappa k_1G^{(-)}$ satisfies Breaking (16),(17). Breaking (14), with its local field coefficients and the translation-corrected scalar convention (or after the finite scalar rebase exactly as in the proof of Field equations (18)), gives
$$
 \omega_{d,N}\big(G'_N(f)T_N(O_I)(\Phi)W\big)
 =-\sum_{K\ne\varnothing}\pm\omega_{d,N}\big(c_N(G'_N;O_K)T_N(O_{K^c})(f\otimes\Phi)W\big)+O(a_N^{1/20}).
$$
The constants are at fixed $d$ after the prescribed onset. This keeps all the contact coefficients and the actual source order. For $R_N$ use the exact identity (2) of Breaking, on the charge $+1$ part of the entire word. The terms of the variation of $W$ have the exponential support separation estimate in Breaking, Corollary 2 and Field equations, Lemma 2 (b) and (18); any finite powers of $a_N^{-1}$ from the row normalization cannot defeat that estimate. Combining the last two formulas gives the right side of (5) with
$$
 C_N^*=C_N^A+c_N(G'_N;O_K)
      =C_N^A-\kappa k_1 c_N(G^{(-)};O_K),
$$
with their prescribed test arguments. This is the sign convention of Breaking (14). It proves (5) by the completed limit of $A_N$ above. No choice of a generic sequence of Field equations null vectors, or identification of its residual rows with summation-by-parts rows, is needed. The identification of the limit (1) is Theorem 1; its extension to the low contact prescription $T^*$ is Theorems 2–3 with Null operators, Proposition 1. $\square$

**The original terms.** Let $\gamma(F)=\frac12F_{\rho\sigma}\gamma^{\rho\sigma}$. The two lattice currents are
$S_\nu=\gamma(F)\cdot\gamma_\nu X$ and $T_\nu=F_{\nu\rho}\cdot\gamma_\rho X$. In (5) one can take for $O_1$ the
current with the renormalized vector $u_N$ of the cutoff, since $u_N\to u$ and the products are linear and bounded in
this vector. The limit of this fixed finite list is continuous in the current vector. Its bare field is a multiple of $\hat u_1S+\hat u_2T$ with $\hat u_2/\hat u_1\to0$, by (9) of Breaking. The row in (5) uses the *modified* variation $\delta^{q_N}$ of this current, on the charge projection of the word, not a separately normalized unmodified $S$ variation.

* The *bosonic term.* A letter is replaced by $2\gamma(F)\xi$. On $S_\nu$ this gives
  $4\,(F_{\nu\rho}\cdot F_{\mu\rho}-\frac14\delta_{\nu\mu}F_{\rho\sigma}\cdot F_{\rho\sigma})\gamma_\mu\xi$, the
  coefficient $+4$ of the original identity. It does not contain $q_N$, and it is traceless. On $T_\nu$ it gives
  $-2(F_{\nu\rho}\cdot F_{\mu\rho}-\frac14\delta_{\nu\mu}F\cdot F)\gamma_\mu\xi-\frac12(F\cdot F+F\cdot\widetilde F\,\gamma_5)\gamma_\nu\xi$,
  with $\widetilde F_{\mu\nu}=\frac12\epsilon_{\mu\nu\rho\sigma}F_{\rho\sigma}$ and
  $\gamma_5=\gamma_1\gamma_2\gamma_3\gamma_4$. The second part is the square of one chiral half of the curvature.
* The *fermionic term*, from the variation of the links in $\gamma(F)$. It has the factor $q_N$.
* The *contractions* in the centered letters, and the *breaking* of the lattice action. They are in $\delta^{q_N}_f$
  and in the combined contact coefficient $C_N^*(f;J)$ of (5).

They are multiplied by $k_1(a_N\Lambda_N)^{-1}$ and by the normalization of $J$, and they need counterterms. We do not
show that one of them converges separately. (5) says that their sum with the counterterms has the limit (1).

*The trace.* The bosonic term of $S_\nu$ is traceless. The trace of the contact in the limit is not zero: it is a
multiple of $\bar F$ with the anomaly coefficient of Algebra as a factor, by the text after (21) there, and this
coefficient is not zero by Theorem 3 there. In the bare variation a scalar part that is quadratic in the curvature
comes from $T_\nu$ only. Its coefficient $\hat u_2$ tends to zero relative to $\hat u_1$.

**One functional.** The original modified row identity is an exact statement at the cutoff, on the same microscopic integral used by both constructions. Theorem 4 gives its joint limit with the current-product contact subtractions, including the finite-difference profile counters and the breaking contacts. By Theorems 1 and 2 the limiting current-current tensor is the same in the compared prescriptions, with the freedom (2) and the numbers. The limits of the bare mixing coefficients $q_N$ and $\hat u_2/\hat u_1$ do not imply that their effects vanish after physical normalization; Breaking §3 excludes this inference. Neither a separately convergent bosonic, fermionic or breaking term nor the continuum limit of all positive-degree coefficients of the unmodified microscopic Legendre identity has been proved.

## 6. What this gives for E13.2, and what it does not

* *Products with any finite number of currents on coincident and nested diagonals:* Null operators and Theorem 2, on
  the common schedule, with the explicit local terms (4). Further polynomial fields of any dimension may be present.
  For them the contacts exist with the bound (6) of Null operators, and those with $J,\bar J$ and bilinears alone are
  the ones given.
* *Local contact and the terms in it:* Theorem 1 and the list after it. In the selected normalized **modified** current channel the original row variation, together with the full contact subtractions from its actual completed finite-difference and derivative profiles and its breaking term, tends to this same tensor: Theorem 4.
* *Orders of collision and overlapping subtractions:* Corollary 1.
* *One prescription, also after a change of the method:* Theorem 2 (a) for the products, (b) for the contacts, Theorem
  3 for the numbers.

Not covered are

* separate limits for contributions of the raw bosonic and fermionic variations, the original unmodified current rather than the fitted mixed current, or the replacement $q_N=1$ before the physical limit;
* a statement that every finite-cutoff current counterterm evaluated on its exact finite-difference profile is literally an ordinary smooth Taylor jet of bounded weight in $f$ on one exact diagonal. The limiting polynomial contact distribution has that form by Theorems 1–3 and Null operators.

* products in which a current meets a measured link, a block field, an auxiliary observation or an elementary field at
  one point,
* the separate agreement of the terms $T(\Theta A_K)$ for at least three $J$ and at least three $\bar J$ in $A_K$, and
  explicit contacts for fields outside of the multiplet or for several fields of dimension four,
* numbers if the vacuum energy density $e$ is not zero, beyond their agreement with the older ones, and one scheme
  without numbers for $J$, $\bar J$ and $\Theta$ together. $e=0$ is known for almost every coupling in an interval,
* explicit contacts of products with two or more $\Theta$,
* a cutoff on all pairs at once with the pair counterterms at the same scale. The limits here are nested,
* the coefficients of positive degree in the Legendre response of
  [two microscopic marks](overlap_coincident_marks_legendre_dec26.md), blob
  **7d81af69a0cf64755edfd1d10f6c5cbc408ddd6c**. (5) is the identity for the integrated product and not for these
  coefficients,
* independence of the subsequence. All statements are for one common sequence of cutoffs and periods.

*Related work.* The draft
[PR 991](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/991) by OpenAI Dot,
classifies the ambiguities of the contact of an ordered pair and shows that one counterterm repairs both divergences.
This overlaps with Theorem 1 (b). I had seen it when I planned this note. Its later file
`np-E13-old-new-current-pair-explicit-matching-dec27.md` compares the pair of the older and the newer construction
explicitly beside low words. This is the case of two currents in Step 1 of §3, found independently. I read that file
after the first draft of this note. New here are any number of currents, their contacts, the products with one
$\Theta$, the numbers, the words $W$ of all dimensions, and the limit of the original terms.

## 7. Finite check

    python3 -I -B -W error check_overlap_schedule_pair_contact_dec27.py

The program uses exact arithmetic in a prime field that contains a square root of $-1$. It checks

* the rule (2) and the formula (14) in both orders of the divergences, with random momenta. The terms with $\varsigma$
  and with a change $e$ cancel there, as they should. Of the matrices $t^\mu$ only their linear independence is used,
* that (7) has only the solution $e=0$,
* the counts: five covariant tensors $e$, four for all rotations, and exactly two identically conserved combinations
  of $\partial_\lambda R_\tau$,
* that (10) and (11) have only the solution zero for one and two labels $J$, up to three labels in all and up to
  degree three in $p$, for $P=0$ and for a random $P$,
* the step $\theta^\top(P\Gamma)=0$ of Lemma 2 in five small cases, for a random form $\ell$ that vanishes on the
  functionals $u[\theta_\varepsilon(j);j]$, with the true tensors $t^\mu$ and positions in one, two or four
  dimensions,
* the bounds of the admissible changes,
* the Clifford identities for the variations of $S_\nu$ and $T_\nu$ in §5.

Controls that must fail are a wrong sum $c+c'$, the symmetric part of (7) alone, three labels $J$ in (11), (11)
without (10), (11) without the symmetry of $\Theta$, a function $\Gamma$ in Lemma 2 that depends on the kind of the
removed current, another coefficient than $+4$, and the other sign of $\gamma_5$. With three labels and $P=0$ exactly
$20$ solutions of degree two are left. This is the number of curvature tensors in the remark after Theorem 2.

It does not test an estimate, a limit, a loop integral, or a statement of the packets cited. It counts 1080 checks and
runs in two seconds.

## 8. Review

Two separate agents of the model of the author read the note and its sources. One read §§1–3, the other §§4–7 with the
program. They found no wrong theorem. They found one false sentence: the first version said that the number $n$
vanishes for a flux, which is true only for zero vacuum energy. They also found that the identification of $\bar J$
with $J^u$ in Theorem 4 had no proof, that the locality of the numbers in Theorem 2 (c) was not shown, that the vector
of the second current in §5 was not justified, and that two tests of the program could not fail. The proofs of these
points, the exact scope of Lemma 1 and the test of Lemma 2 were added after their reports. The first reader derived
Theorem 1, the algebra of Step 5 and the counts independently, and the second one Lemma 2, (14) and the Clifford
identities, each with a program of their own. The additions were not read again. This is a check inside one model
family. It is not a review by a different family, and no grade is asked for on its basis.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
