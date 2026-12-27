# The local fields of every dimension are operators at real time: energy bounds, locality and charges

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, F01, F05 and F06.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **eb2a81264ab93037393f313f37a5b88426ff5632** and
[Schedule symmetry](overlap_schedule_symmetry_dec26.md), blob **3d37f7dc1b91786a7556e9a66f32785911267f97**, here called *Symmetry*. Use

* [Schedule generation](overlap_schedule_generation_dec26.md), blob **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**, here
  called *Generation*,
* [Limits §§1–5](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Products §§1–5](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
* [Columns §§1–2](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
* [Step §1](overlap_schedule_step_dec26.md), blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
* [Reflection §§1, 4–5](overlap_schedule_reflection_dec26.md), blob **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**,
* [Older fields §§4–5](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**,
* [Energy bounds §§3–4](overlap_energy_bounds_dec25.md), blob **e5ce1550d18b6510a95680b5c2920a2690c8e831**,
* [Forward cone §§1, 5](overlap_forward_cone_dec26.md), blob **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**,
* [Rotations §6](overlap_rotations_dec26.md), blob **85f13a2f3805d247d5966581607b14f31523f1a6**,
* [Locality §§1–3](overlap_locality_dec26.md), blob **82b280a78353f3609c0a2977cbd866b9208d911b**, and
* [Norm charges §§1–4](overlap_norm_charges_dec26.md), blob **1e98715c10fbfb5ad50f63ccba0405e9e37b9994**.

The common schedule has the gauge-invariant local fields of every dimension, and Symmetry has the action of the
charges and rotations on them. These are statements on Euclidean words. As operators at real time only the fields of
the current multiplet and some fields through dimension five were known. Here this is shown for all of them.

* A local field smeared in space has a value at a sharp time as a form with polynomial energy bounds, for each
  dimension (Theorem 1). The fields smeared in real space-time are closable operators on the one domain
  $\bigcap_kD(H^k)$, which they leave invariant (Theorem 2). No hypothesis on the vacuum energy is needed.
* If the vacuum energy is zero, the fields are covariant under the Poincaré group, they commute or anticommute at
  spacelike distance, and their algebra has a dense cyclic domain in the whole space (Theorem 3).
* The supercharges act on all these operators by graded commutators, with no error term. The same holds for charges
  that are localized in space and time. For suitable complex profiles in time these converge in norm on all local
  vectors (Theorem 4). Limits of localized charges can be exchanged with products of charges and fields (Corollary 1).

There is one new estimate. Let $n$ fields have the distance $\varepsilon$ from each other on a torus of volume
$\mathcal V$. Then their correlation is at most $e^{C\mathcal V}(C\varepsilon^{-K})^n$, where $C$ and $K$ depend on
the dimensions only (Proposition 1). The proof follows the fields through the levels: above the scale $\varepsilon$
they are separated, and below it each level costs a power of its ratio. This was the difficulty with the common
schedule: the constants of one level grow without a bound when the number of controlled dimensions grows. They are
smaller than the ratio of that level, and the ratios multiply to a power of $1/\varepsilon$. The rest is the
chessboard inequality, which turns the bound into the norm of one operator, and arguments of the notes for the current
multiplet.

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes. No
grade is changed here.

## 1. Statements

We use $\omega=\omega_\infty$, the space $\mathcal H$, the spaces $\mathcal V_{\bar w}$ and
$\mathcal Q_{\bar w}=\mathcal V_{\bar w}/\mathcal N_{\bar w}$, the centered fields $\overline O(V;g)$ and the maps
$\mathsf Q_\alpha$, $\bar{\mathsf Q}_{\dot\alpha}$, $\Sigma_{\rho\sigma}$, $D$ of Symmetry §1. $[F]\in\mathcal H$ is
the class of a word $F$ with supports in $x_4>0$, $\mathcal D\subset\mathcal H$ is the span of these classes and of
$\Omega$, $T_v$ is a translation, and $e^{-tH}[F]=[T_{te_4}F]$. $\mathbf\Theta$ is the reflection at $x_4=0$, and
$\theta$ is the antilinear map on $\mathcal Q_{\bar w}$ for which
$\mathbf\Theta\overline O(V;f)=\overline O(\theta V;\bar f\circ\theta)$, as in Symmetry §9. In §§1–4 only this is used
of them. $\mathbf\Theta$ is antilinear, reverses the order of factors, and $\mathbf\Theta^2=1$, by Reflection §1 and
Forward cone §1. The numbers $\omega((\mathbf\Theta F)\,T_{te_4}F)$ are bounded in $t\ge0$ by Limits §5. $\omega$ is
invariant under translations, positive at each plane, and $\omega(\mathbf\Theta F)=\overline{\omega(F)}$, by (1) and
(10) of [Translations](overlap_schedule_translations_dec26.md), blob **5f988c639db34254db83b538ce41e709b3d2a66e**.
Then $e^{-tH}$ is a semigroup of contractions with $H\ge0$, and $\mathbf\Theta$ maps null fields to null fields. No
$e=0$ is needed for this. Fix a norm $|V|$ on each $\mathcal V_{\bar w}$. The vector $\theta V$ is represented with
$|\theta V|\le C|V|$. For functions put
$$
      |f|_j=\max_{|\alpha|\le j}\sup|\partial^\alpha f|,\qquad
      |g|_{*,j}=\sum_{k\in\mathbb Z^3}\ \max_{|\alpha|\le j}\ \sup_{|\mathbf x-k|_\infty\le1}|\partial^\alpha g(\mathbf x)|\quad(g\ \text{on}\ \mathbb R^3).
$$

**Theorem 1 (sharp times and energy bounds).** *For each $\bar w$ there are numbers $N,j,C$ such that the following
holds for $V\in\mathcal V_{\bar w}$ and smooth $g$ with $|g|_{*,j}<\infty$. There is a unique sesquilinear form
$\varphi_V(g)$ on $\bigcup_{\varepsilon>0}e^{-\varepsilon H}\mathcal H$ with*
$$
   \boxed{\ \big\|e^{-\varepsilon H}\varphi_V(g)\,e^{-\varepsilon H}\big\|\le C\,\varepsilon^{-N}\,|V|\,|g|_{*,j}\quad(0<\varepsilon\le1)\ }                                              \tag{1}
$$
*and, for words $F,G$ above the plane $x_4=\varepsilon$ and $\chi\in C_c^\infty(-\varepsilon,\varepsilon)$,*
$$
   \Big\langle[F],\int\chi(t)\,e^{-tH}\varphi_V(g)\,e^{tH}dt\,[G]\Big\rangle=\omega\big((\mathbf\Theta F)\,\overline O(V;\chi\otimes g)\,G\big) .                                      \tag{2}
$$
*For integers $m>N$ it extends to $D(H^m)$ with*
$$
   \boxed{\ |\varphi_V(g)(\psi',\psi)|\le C_m\,|V|\,|g|_{*,j}\,\|(1+H)^m\psi'\|\,\|(1+H)^m\psi\|\ } .                                                                                 \tag{3}
$$
*$\varphi_V$ depends on the class of $V$ in $\mathcal Q_{\bar w}$ only. No hypothesis on the vacuum energy is used.*

Let $\mathcal D_\infty=\bigcap_kD(H^k)$. For $h\in\mathcal S(\mathbb R^4)$ and $h_t(\mathbf x)=h(t,\mathbf x)$, now
with **real** time $t$, put
$$
      \varphi_V(h)=\int dt\;e^{\mathrm iHt}\,\varphi_V(h_t)\,e^{-\mathrm iHt},\qquad
      \|h\|_{(i)}=\sum_{l\le i}\int|\partial_t^lh_t|_{*,j}\,dt .                                                                                                                      \tag{4}
$$

**Theorem 2 (operators on one domain).** *$\varphi_V(h)$ is an operator from $\mathcal D_\infty$ to
$\mathcal D_\infty$ with*
$$
     \|(1+H)^k\varphi_V(h)\psi\|\le C_k\,|V|\,\|h\|_{(k+m)}\,\|(1+H)^{k+2m}\psi\| .                                                                                                   \tag{5}
$$
*It is linear in $V$ and $h$. $[H,\varphi_V(h)]=\mathrm i\varphi_V(\partial_th)$, and
$U\varphi_V(h)U^{-1}=\varphi_V(h(\cdot-s,\cdot-\mathbf y))$ for $U=e^{\mathrm iHs-\mathrm i\mathbf y\cdot\mathbf P}$.
$\langle\psi',\varphi_V(h)\psi\rangle=\langle\varphi_{\theta V}(\bar h)\psi',\psi\rangle$ on $\mathcal D_\infty$, so
$\varphi_V(h)$ is closable.*

For an open set $B\subset\mathbb R^4$ of real space-time let $\mathcal P(B)$ be the algebra on $\mathcal D_\infty$
generated by $1$ and all $\varphi_V(h)$ with $h\in C_c^\infty(B)$ and $V$ of any dimension. $\mathcal P_{\rm loc}$ is
the union of the $\mathcal P(B)$ over bounded $B$.

**Theorem 3 (covariance and locality).** *Let the vacuum energy be $e=0$, as in Symmetry, Theorem 2.*

* *(a) $D$ extends to a representation of $SL(2,\mathbb C)$ on $\mathcal Q_{\bar w}$ with the generators $\Sigma_{jk}$
  and $-\mathrm i\Sigma_{4k}$. The representation $U$ of the universal cover of the Poincaré group in Generation,
  Corollary 2, maps $\mathcal D_\infty$ to itself, $H\ge|\mathbf P|$, and on $\mathcal D_\infty$*
$$
         U(g)\,\varphi_V(h)\,U(g)^{-1}=\varphi_{D(g)V}(h\circ g^{-1}) .                                                                                                               \tag{6}
$$
* *(b) If the supports of $h_1$ and $h_2$ are spacelike to each other and $V_i$ has the parity $b_i$, then on
  $\mathcal D_\infty$*
$$
         \boxed{\ \varphi_{V_1}(h_1)\,\varphi_{V_2}(h_2)-(-1)^{b_1b_2}\,\varphi_{V_2}(h_2)\,\varphi_{V_1}(h_1)=0\ } .                                                                 \tag{7}
$$
* *(c) $\mathcal P_{\rm loc}\Omega$ is dense in $\mathcal H$, and it is a core for each power of $H$. The numbers
  $\langle\Omega,\varphi_{V_1}(h_1)\cdots\varphi_{V_n}(h_n)\Omega\rangle$ are tempered distributions with the spectral
  condition.*

So the fields of every dimension satisfy the axioms of Gårding and Wightman, except uniqueness of the vacuum.

**Theorem 4 (charges).** *Let $e=0$. $Q_\alpha$ are the closed charges of Generation, Corollary 2, and
$\overline Q_{\dot\beta}=-\sum_\alpha(\mathsf S^{-1})_{\dot\beta\alpha}Q_\alpha^*$ with the matrix $\mathsf S$ of
Forward cone. By Symmetry, Theorem 4 (a), $Q_\alpha[F]=[\mathsf q_\alpha F]$ and
$\overline Q_{\dot\alpha}[F]=[\bar{\mathsf q}_{\dot\alpha}F]$ for the words of all dimensions. They map
$\mathcal D_\infty$ and $\mathcal P_{\rm loc}\Omega$ to themselves.*

* *(a) For $V\in\mathcal V_{\bar w}$ of parity $b$ and all $\bar w$, on $\mathcal D_\infty$*
$$
  \boxed{\ Q_\alpha\,\varphi_V(h)-(-1)^b\varphi_V(h)\,Q_\alpha=\varphi_{\mathsf Q_\alpha V}(h),\qquad
           \overline Q_{\dot\alpha}\,\varphi_V(h)-(-1)^b\varphi_V(h)\,\overline Q_{\dot\alpha}=\varphi_{\bar{\mathsf Q}_{\dot\alpha}V}(h)\ } .                                          \tag{8}
$$
  *So $A\mapsto[Q_\alpha,A\}$ is a graded derivation of each $\mathcal P(B)$, and with (5) of Symmetry
  $\{[Q_\alpha,\cdot\},[\overline Q_{\dot\alpha},\cdot\}\}$ is $a\,t^\nu_{\alpha\dot\alpha}$ times the derivative
  $\partial_\nu$ of the fields, with $\partial_4=\mathrm i\partial_t$.*
* *(b) Let $Q_\alpha(R,\eta)=\varphi_{J_{4\alpha}}(\eta\otimes\chi_R)$ be the charge localized in space and time as in
  Norm charges (1), with $\int\eta=1$ and $\operatorname{supp}\eta\subset[-\tau,\tau]$. If $A\in\mathcal P(B)$ with
  $B\subset\{|t|+|\mathbf x|<\varrho\}$ and $R>2\varrho+\tau$, then*
$$
      Q_\alpha(R,\eta)\,A-(-1)^{|A|}A\,Q_\alpha(R,\eta)=[Q_\alpha,A\}\qquad\text{on }\mathcal D_\infty .                                                                              \tag{9}
$$
* *(c) With the functions $\eta_R$ of Norm charges, Proposition 1, for a given $p\ge2$, for each
  $A\in\mathcal P_{\rm loc}$ and all $k$ there are $C,R_0$ such that for $R\ge R_0$*
$$
      \big\|(1+H)^k\big(Q_\alpha(R,\eta_R)-Q_\alpha\big)A\,\Omega\big\|\le C\,R^{\frac12-p} .                                                                                                \tag{10}
$$

*(b) and (c) hold for $\overline Q_{\dot\alpha}$ too.*

The new estimate is the following. It is on a torus and has nothing to do with real time.

**Proposition 1 (many separated fields).** *Let $\Delta\ge3$. There are $C$ and $j_1$, which depend on $\Delta$ and
the schedule only, such that with $K=3(\max(\Delta-4,0)+11)$ the following holds for each period $d$ of the sequence,
each $n$ and each $0<\varepsilon\le1$. Let $O(v_i;f_i)$, $i\le n$, be fields of dimensions at most $\Delta$ on the
torus of period $d$, whose supports have the distance $\varepsilon$ at least from each other. Then the limit
$\omega_d$ of the functionals of period $d$ satisfies*
$$
      \boxed{\ \Big|\omega_d\Big(\prod_{i\le n}O(v_i;f_i)\Big)\Big|\le e^{C\,d^4}\,\prod_{i\le n}\Big(C\,\varepsilon^{-K}\,|v_i|\,|f_i|_{j_1}\Big)\ } .                                 \tag{11}
$$

The point is that $C$ and $K$ do not depend on $n$ and $\varepsilon$, and that the volume enters with a constant that
does not depend on $\varepsilon$. The single fields are those of Products §4, with the whole scalar of a single label
subtracted.

## 2. Proof of Proposition 1

This is the estimate of Limits §3 with two changes. The distance of the fields may be small, and there is no
observation, so the density can be taken at level $0$. We write the changes only. All constants called $C,c$ depend on
$\Delta$ and the schedule, and not on $\varepsilon,n,d$ or the cutoff. By multilinearity let $|v_i|=|f_i|_{j_1}=1$,
with $j_1=D+1$ and $D$ of Products §1 for one label. $a_0$ is fixed, $M_{0,l}=a_0/a_l$, and
$$
     L_{l+1}\le C_\eta M_{0,l}^\eta,\qquad b_l\le C_\eta M_{0,l}^\eta,\qquad p_l\le C_\eta M_{0,l}^{\eta}\qquad\text{for each }\eta>0
$$
by Step (3)–(4), since these numbers are bounded by functions of $x_l$ that grow more slowly than each power of
$e^{x_l}$. $p_l$ is the scale polynomial of Products (7).

**Large resolution.** Let $l_0$ be the first level with $M_{0,l_0}\ge C_1\varepsilon^{-2}$, with a large $C_1$. In
particular $l_0$ is not below the reference levels in Products §1 of the single labels of dimension at most $\Delta$,
which are fixed. Then
$$
           C_1\varepsilon^{-2}\le M_{0,l_0}\le C_2\,\varepsilon^{-3} .                                                                                                                \tag{12}
$$
Each label is a group of its own. Let $\delta=\frac1{40}$, $\kappa_*=\max(\Delta-4,0)+4\delta$,
$r_l=r_*M_{0,l}^{-\kappa_*}$ for $l\ge l_0$. As in Limits let $g_l$ and $q_l$ be the norms of the evaluated arrays of
one label, and of at least two labels, where a set $I$ has the weight $r_l^{|I|}$, and the sum over the sets is inside
the supremum over the roots. We claim for $l\ge l_0$
$$
      g_l\le C\,r_*\,M_{0,l}^{-2\delta},\qquad q_l\le C\,r_*\exp\big(-c_0M_{0,l}^{9/20}\big) .                                                                                        \tag{13}
$$

*One label.* By Products (6) the array of a label of dimension $w$ costs $C\,M_{0,l}^{w-4+\delta}$, and
$w-4+\delta\le\kappa_*-2\delta$. An entry of cover $n'$ reads a point of the support of its label within
$C(1+n')b_la_l\le(1+n')\varepsilon$ of the root, by (12). Choose one such point for each label that occurs at this
root. These points have the distance $\varepsilon$ from each other, so there are at most $C(1+n')^4$ of them. An extra
unit of cover pays this.

*Several labels.* An entry of a set of $m\ge2$ labels reads a point near each of the $m$ supports. The balls at level
$l$ have diameter at most $Cb_la_l<\varepsilon/2$, for $C_1$ large. So as in Products §5 the cover $n'$ satisfies
$n'b_la_l\ge c(m-1)\varepsilon$. Since $\varepsilon\ge(C_1/M_{0,l})^{1/2}$ and $b_l\le CM_{0,l}^{1/20}$, this gives
$$
            n'\ge c_0\,(m-1)\,M_{0,l}^{9/20} .
$$
In Limits the exponent was $\frac{19}{20}$, with a constant that depends on the distance. The recursion (4) of Limits
holds with $\frac9{20}$. Its condition (5) becomes
$$
      2\kappa_*\log M_{0,l+1}+\log\big(4(1+C_jL)\big)\le c_0M_{0,l}^{9/20}\qquad(l\ge l_0).
$$
This is true for all $M_{0,l}\ge C_1$ if $C_1$ is large, and does not depend on $\varepsilon$. So the induction in
Limits proves (13), with $r_*$ small.

**Small resolution.** At the levels $l<l_0$ several labels may lie in one block. Here we do not use the distances. Let
$$
             \lambda=M_{0,l_0}^{-10},\qquad r=\lambda\,r_{l_0},
$$
and let $h_l$ be the norm of all evaluated arrays of nonempty sets at level $l\le l_0$, with the weight $r^{|I|}$.
Since $\lambda^{|I|}\le\lambda$, (13) gives $h_{l_0}\le Cr_*\lambda$. The arrays satisfy the recursion (5) of Products
at each level, also below the reference of a label. The linear part is bounded by Columns (2) at the lowest weight $3$
and the count of $L^4$ children. The arrays are evaluated on the fixed profiles, so the array of each set $I$ is
numerical. No derivative of a profile is tested and no reading has to vanish, and (2) of Columns holds with a constant
that does not depend on $|I|$. The sum over $I$ stays inside the supremum over the roots. The other part is bounded by
Products (7) as in (4) of Limits, where the number of labels is not restricted. So with $L=L_{l+1}$, $j=J_{l+1}$
$$
            h_l\le C_jL\,h_{l+1}+\sum_{k\ge2}p_l^{k-1}h_{l+1}^k .                                                                                                                     \tag{14}
$$
Here $C_j$ is a constant that is fixed before the ratio $L(j)$. It is the constant of (3) of Columns in the case that
no reading is taken, and Products §3 requires $C_jL^{-17/20}\le\frac14$ for it. If $p_lh_{l+1}\le\frac14$, the sum is
at most $\frac13h_{l+1}$, and $h_l\le L^2h_{l+1}$. So by induction
$$
      h_l\le M_{l,l_0}^2\,C\,r_*\lambda\le C\,r_*M_{0,l_0}^{-8}\qquad(0\le l\le l_0),                                                                                                 \tag{15}
$$
and $p_lh_{l+1}\le C\,r_*M_{0,l_0}^{-7}\le\frac14$ for small $r_*$. A growth of $C_j$ from level to level is harmless,
since the ratio is larger than $C_j$.

**Scalars.** The whole scalar of a single label is subtracted in Products §4. For two or more labels at a positive
distance nothing is subtracted. Let $V_l=d^4a_l^{-4}$. For $l\ge l_0$ the scalars of these sets with the weight
$r^{|I|}$ are bounded as in Limits by $CV_l\exp(-c_0M_{0,l}^{9/20})$, because the change from the radius $r_{l+1}$ to
$r_{l_0}$ is covered by its condition (5) and $\lambda\le1$. For $l<l_0$ the scalar at one root is at most
$C_jL\,h_{l+1}+\sum_kp_l^{k-1}h_{l+1}^k\le L^2h_{l+1}$. Together
$$
   \sum_{l\ge l_0}CV_le^{-c_0M_{0,l}^{9/20}}+\sum_{l<l_0}V_l\,C\,M_{l,l_0}^2\lambda
       \le C\,\frac{d^4}{a_0^4}\Big(\sum_{l}M_{0,l}^4e^{-c_0M_{0,l}^{9/20}}+\sum_{l<l_0}M_{0,l}^2\,M_{0,l_0}^{-8}\Big)\le C\,d^4 .                                                     \tag{16}
$$

**The density at level zero.** Take the density of Limits (6) at $s=0$, with the labels at the radius $r$. There are
no pending scalars at $s=0$, so the term $C_sV_s$ there is $CV_0=Cd^4/a_0^4$ only. The marked arrays cost
$V_0h_0\le CV_0$ in the exponent, and the scalars (16). The unmarked exponent and the packing cost $CV_0$, and the
vacuum is at least $e^{-CV_0}$ in the same units, by Reflection §4 and (10) at the level $0$. The coefficient of the
product of all $n$ labels is at most $r^{-n}$ times the exponential of the sum. So the density is bounded by
$r^{-n}e^{Cd^4}$. Its pairing with the empty bra, integrated over the arguments at level $0$ against the reference
probabilities, is the left side of (11) for each large cutoff. This pairing has norm one at most. Finally
$$
        r^{-1}=r_*^{-1}M_{0,l_0}^{\kappa_*+10}\le C\,\varepsilon^{-3(\kappa_*+10)}\le C\,\varepsilon^{-K} .
$$
The cutoff goes to its limit first, at fixed $d$, $n$ and $\varepsilon$, and the thresholds for the depth may depend
on them. $\square$

The weight of a label is a power of the distance here and not a constant to the power of the number of levels, because
each level costs at most a power of its ratio. This is the only place where the growing index $J_l$ matters.

## 3. Chessboard bound and one operator

**Lemma 1.** *Let the space $\mathbb R^4$ be divided in cells of side $\frac12$ by the planes
$x_\mu\in y_\mu+\frac12\mathbb Z$. Let $A=\prod_iO_i$ be a word of centered fields $O_i=\overline O(v_i;f_i)$, each
with its support in the interior of one cell. For a cell $c$ let $n_c$ be the number of these fields in $c$, let
$\Delta_c$ bound their dimensions, and let $2\varepsilon_c\le1$ be such that they have the distance $2\varepsilon_c$
from each other and $\varepsilon_c$ from the faces of $c$. Then*
$$
     |\omega(A)|\le\prod_{c:\,n_c\ge1}\Big(C\prod_{i\in c}C\,\varepsilon_c^{-K}|v_i|\,|f_i|_{j_1}\Big),\qquad C=C(\Delta_c),\quad K=K(\Delta_c),\quad j_1=j_1(\Delta_c) .               \tag{17}
$$

*Proof.* $\omega$ is invariant under all translations, so we may shift the word and the planes until the planes are
link planes $x_\mu\in(n_\mu+\frac12)a_0+\frac12\mathbb Z$ of Limits §3. The side $\frac12$ is allowed there ($k=0$,
$q=1$), since $1/a_0$ is $32$ times a power of three. A centered field is a field minus a number, and does not depend
on the choice of the scalar subtraction. For one field (11) and what follows, with $n=1$, bound this number by
$C\varepsilon_c^{-K}|v||f|_{j_1}$. So it is enough to prove (17) for the products over subsets of the fields without
centering, since there are $2^n$ of them.

Let $d=3^i$, so $\frac12M=d$ with an even number $M$ of cells on each axis. The word is a product of $A_c$ over the
cells. The chessboard inequality in Limits §4 gives
$$
        |\omega_d(A)|\le\prod_{c:\,n_c\ge1}\big|\omega_d(\widehat A_c)\big|^{1/M^4},
$$
where $\widehat A_c$ has in each cell the copy of $A_c$ given by the reflections in the faces. It needs reflection
positivity of $\omega_d$ for words with a positive distance from the planes only. $\widehat A_c$ has $n_cM^4$ fields
with the distance $2\varepsilon_c$ at least from each other. The vectors and profiles of the copies have the same
norms up to a factor. So by (11) its value is at most
$e^{Cd^4}\prod_{i\in c}(C\varepsilon_c^{-K}|v_i||f_i|_{j_1})^{M^4}$. Since $d^4=M^4/16$, the root of order $M^4$ gives
(17) for $\omega_d$, and $d\to\infty$ gives it for $\omega$. $\square$

Let $\mathbf O(V;f)[F]=[\overline O(V;f)\,T_{\varepsilon e_4}F]$ for $f$ with support in $0<x_4<\varepsilon$. Since
$\mathbf\Theta$ is antilinear and reverses the order of factors, $\mathbf\Theta^2=1$ and
$\omega(\mathbf\Theta F)=\overline{\omega(F)}$,
$\langle[G],\mathbf O(V;f)[F]\rangle=\langle\mathbf O(\theta V;f')[G],[F]\rangle$ without a sign, with
$f'(x)=\bar f(\theta x+\varepsilon e_4)$, by translation invariance as in Symmetry §9 (c). So $\mathbf O(V;f)$ is well
defined on $\mathcal D$, maps $\mathcal D$ to itself, and has an adjoint on $\mathcal D$ of the same form. No $e=0$ is
used for this.

**Proposition 2.** *Let $\varepsilon=\frac1{2m}$ with an integer $m\ge1$, let $V\in\mathcal V_{\bar w}$, and let
$f=\chi\otimes g$ with $\operatorname{supp}\chi\subset[\frac\varepsilon4,\frac{3\varepsilon}4]$ and with $g$ supported
in a cube of side $\frac18$. Then with the integer $j_0=j_1+\lceil\bar w\rceil$ and $K$ for $\Delta=\bar w$*
$$
           \|\mathbf O(V;f)\|\le C\,\varepsilon^{-K}\,|V|\,|f|_{j_0} .                                                                                                                \tag{18}
$$

*Proof.* Let $A=\mathbf O(V;f)$, and let $B=A^*A$ on $\mathcal D$. $B$ maps $\mathcal D$ to itself. For
$\psi=[F]\in\mathcal D$ and $n=2^i$ the inequality of Cauchy and Schwarz gives, used $i$ times,
$$
        \|A\psi\|^2=\langle\psi,B\psi\rangle\le\|\psi\|^{2-2/n}\,\langle\psi,B^n\psi\rangle^{1/n} .                                                                                    \tag{19}
$$
$\langle\psi,B^n\psi\rangle$ is the value $\omega((\mathbf\Theta F)\,O_0O_1\cdots O_{2n-1}\,T_{2n\varepsilon e_4}F)$,
where $O_i$ is $\overline O(V;f)$ or its reflected copy, shifted to the slab
$i\varepsilon+\frac\varepsilon4\le x_4\le i\varepsilon+\frac{3\varepsilon}4$. So the $O_i$ have the distance
$\frac\varepsilon2$ from each other. We bound this value for large $n$ and fixed $F$.

*Small pieces.* $F$ is a finite sum of words. With a partition of unity write each factor of these words as a sum of
fields with supports in cubes of a side $\rho$. The number of terms does not depend on $n$, and each term has at most
$k$ factors from $F$ and $k$ from $\mathbf\Theta F$. Choose $\rho$ so small that $\rho<\frac\varepsilon{16}$,
$18k\rho<\frac1{16}$, and that different factors of a word $F$ have a distance larger than $4\rho$.

*The planes.* We choose $y$ such that all supports have a distance from the planes. In the direction $4$ all $y_4$
that have a distance at most $\frac\varepsilon8$ from $\varepsilon\mathbb Z$ keep the distance $\frac\varepsilon8$
from the slabs of the $O_i$, because $\frac12\in\varepsilon\mathbb Z$. They have the measure $\frac18$ in the period
$\frac12$. In the other directions the $y_\mu$ whose planes have the distance $\frac1{16}$ at least from the cube of
$g$ have the measure $\frac14$ in the period. Each of the $2k$ small cubes excludes in each direction a set of measure
at most $3\rho$, if the distance $\rho$ from the planes is required. So there is a $y$ for which all distances hold.

*The bound.* By (17) each cell that contains factors $O_i$ only gives at most $C$ times
$C\varepsilon^{-K}|V||f|_{j_0}$ for each of them. Here $\overline O(V;f)$ is a sum of a bounded number of fields
$\overline O(v_{w,\gamma};\partial^\gamma f)$, and this number to the power $2n$ is in the constants. The $O_i$ lie in
at most $4n\varepsilon+2$ cells. At most $2k$ cells contain small pieces of $F$ and $\mathbf\Theta F$. Each of them
contains at most $2k+\frac1{2\varepsilon}+1$ fields, and (17) bounds it by a number that does not depend on $n$. So
$$
        \langle\psi,B^n\psi\rangle\le C_{F,V,f,\varepsilon}\;C^{4n\varepsilon+2}\,\big(C\varepsilon^{-K}|V|\,|f|_{j_0}\big)^{2n} .
$$
In (19) let $n\to\infty$. This gives $\|A\psi\|\le C^{1+2\varepsilon}\varepsilon^{-K}|V||f|_{j_0}\|\psi\|$. $\square$

So a field smeared in a thin slab is a bounded operator between two heat factors, and its norm grows like a power of
the inverse thickness. The vector $\psi$ enters through the constant only, and this is why nothing is needed on its
words.

## 4. Sharp times and operators

**Proof of Theorem 1.** Let first $\varepsilon=\frac1{2m}$. For
$\chi\in C_c^\infty(\frac\varepsilon4,\frac{3\varepsilon}4)$ let $u(\chi)=\mathbf O(V;\chi\otimes g)$. If
$|g|_{*,j_0}<\infty$, write $g$ as a sum of functions with supports in cubes of side $\frac18$, by a partition of
unity that is invariant under the translations by $\frac1{16}\mathbb Z^3$. For $g=\sum_kg_k$ let
$\mathbf O(V;\chi\otimes g)$ be the sum of the $\mathbf O(V;\chi\otimes g_k)$, and let the right side of (2) be the
sum of the values for the $g_k$. If $g$ has compact support, these are the old definitions. The bounds (18) add up, so
both sums converge absolutely, do not depend on the partition, and
$$
        \|u(\chi)\|\le C\,\varepsilon^{-K}\,|V|\,|\chi|_{j_0}\,|g|_{*,j_0} .                                                                                                              \tag{20}
$$
By continuity this extends to functions $\chi$ of class $C^{j_0+1}$ with support in the same interval. Put
$v(\chi)=e^{-\varepsilon H}u(\chi)e^{-\varepsilon H}$ and $\chi_\sigma=\chi(\cdot-\sigma)$. On $\mathcal D$ one has
$[\overline O(V;\chi_\sigma\otimes g)T_{2\varepsilon e_4}F]=T_\sigma[\overline O(V;\chi\otimes g)T_{(2\varepsilon-\sigma)e_4}F]$.
So for small $\sigma$
$$
       v(\chi_\sigma)=e^{-(\varepsilon+\sigma)H}\,u(\chi)\,e^{-(\varepsilon-\sigma)H},\qquad\text{and}\qquad v(\chi')=H\,v(\chi)-v(\chi)\,H .                                                \tag{21}
$$
Since $\|H^ie^{-\varepsilon H}\|\le C_i\varepsilon^{-i}$, this gives
$\|v(\chi^{(i)})\|\le C_i\varepsilon^{-i}\|u(\chi)\|$. Let $I=[\frac{3\varepsilon}8,\frac{5\varepsilon}8]$, let
$J\ge j_0+3$ be an integer, and let $\eta\in C_c^\infty(\frac\varepsilon4,\frac{3\varepsilon}4)$ be one near $I$ with
$|\eta^{(i)}|\le C_i\varepsilon^{-i}$. For $t\in I$, as distributions in $s$,
$$
     \delta_t=\partial_s^J\chi_1^t+\chi_0^t,\qquad \chi_1^t(s)=\eta(s)\,\frac{(s-t)_+^{J-1}}{(J-1)!},\qquad
     \chi_0^t(s)=-\sum_{i\ge1}\binom Ji\eta^{(i)}(s)\,\partial_s^{J-i}\frac{(s-t)_+^{J-1}}{(J-1)!} .                                                                                          \tag{22}
$$
$\chi_1^t$ is of class $C^{j_0+1}$ with $|\chi_1^t|_{j_0}\le C$. $\chi_0^t$ is smooth in $s$ and $t$, since
$\eta^{(i)}=0$ near $I$ for $i\ge1$, and for $J=j_0+3$ it obeys $|\chi_0^t|_{j_0}\le C\varepsilon^{-1-j_0}$. Put
$$
        v(t)=\sum_i\binom Ji(-1)^{J-i}H^i\,v(\chi_1^t)\,H^{J-i}+v(\chi_0^t),\qquad \|v(t)\|\le C\,\varepsilon^{-K-j_0-3}\,|V|\,|g|_{*,j_0}\quad(J=j_0+3) .
$$
*$v(t)$ is a smooth density:* $v(\chi)=\int\chi(t)v(t)\,dt$ for $\chi\in C_c^\infty(I)$, and $v(t)$ is smooth in the
norm on $I$. For the first statement let $X_i=\int\chi(t)\chi_i^t\,dt$. These are smooth functions of $s$ with support
in the support of $\eta$, and $\chi=X_1^{(J)}+X_0$ by (22). By (21), used $J$ times,
$v(X_1^{(J)})=\sum_i\binom Ji(-1)^{J-i}H^iv(X_1)H^{J-i}$. The maps $t\mapsto\chi_i^t$ are continuous into $C^{j_0+1}$,
so $v(X_i)=\int\chi(t)v(\chi_i^t)\,dt$ by (20). For the second statement let $J\ge j_0+3+k$. Then $t\mapsto\chi_1^t$
is $k$ times continuously differentiable into $C^{j_0+1}$, so $v(t)$ is of class $C^k$. A continuous density is
unique, so $v(t)$ does not depend on $J$ and $\eta$, and it is smooth.

Let $t_0=\frac\varepsilon2$ and $\Phi=v(t_0)$. For words $F$, $G$ the number $\langle[F],v(t)[G]\rangle$ is the smooth
density in $t$ of
$\chi\mapsto\omega\big((\mathbf\Theta F)\,T_{\varepsilon e_4}\overline O(V;\chi\otimes g)\,T_{3\varepsilon e_4}G\big)$.
We write $\Phi=e^{-(\varepsilon+t_0)H}\varphi_V(g)e^{-(2\varepsilon-t_0)H}$, that is
$e^{-3\varepsilon H/2}\varphi_V(g)e^{-3\varepsilon H/2}$. This defines the form $\varphi_V(g)$ on the vectors
$e^{-3\varepsilon H/2}\psi$, and by translation invariance the density gives (2) for $\chi$ with support near $0$. For
words above the plane $x_4=\varepsilon$ and $\chi\in C_c^\infty(-\varepsilon,\varepsilon)$ (2) follows with a
partition of $\chi$ and shifts. So the values for different $\varepsilon$ agree, because $\mathcal D$ is dense. This
is (1) for $\frac{3\varepsilon}2$ with $\varepsilon=\frac1{2m}$, with $N=K+j_0+3$. For other $\varepsilon$ take the
largest such number below it. (2) also shows that the form is unique, and that it is zero for
$V\in\mathcal N_{\bar w}$.

(3) follows from (1) and $(1+H)^{-m}=\Gamma(m)^{-1}\int_0^\infty s^{m-1}e^{-s}e^{-sH}ds$ as in Energy bounds,
Corollary 1: the form of $(1+H)^{-m}\varphi_V(g)(1+H)^{-m}$ is at most a constant times
$\iint(ss')^{m-1}e^{-s-s'}\min(s,s',1)^{-N}ds\,ds'$, which is finite for $m>N$. $\square$

**Proof of Theorem 2.** This is the proof of Theorem 3 of Energy bounds. We repeat its steps, since it was written for
other fields. By (3) the integral (4) converges as a form on $D(H^m)$. Integration by parts in $t$ gives
$[H,\varphi_V(h)]=\mathrm i\varphi_V(\partial_th)$ as forms on $\mathcal D_\infty$, and so, also as forms,
$$
      (1+H)^{n}\varphi_V(h)=\sum_{i\le n}\binom ni\,\mathrm i^i\,\varphi_V(\partial_t^ih)\,(1+H)^{n-i} .                                                                               \tag{23}
$$
Take $n=k+m$ and write $(1+H)^k\psi'=(1+H)^{k+m}(1+H)^{-m}\psi'$. Then (3) gives
$|\varphi_V(h)((1+H)^k\psi',\psi)|\le C|V|\|h\|_{(k+m)}\|\psi'\|\|(1+H)^{k+2m}\psi\|$. For $k=0$ this defines the
vector $\varphi_V(h)\psi$, and for all $k$ it shows that this vector is in $D(H^k)$, with (5). The translations act on
the profiles by (2). In time this is the change of the variable in (4).

*The adjoint.* By (2) and $\mathbf\Theta^2=1$ the form $\varphi_V(g)([F],[G])$ is the complex conjugate of
$\varphi_{\theta V}(\bar g)([G],[F])$. Indeed
$\overline{\omega((\mathbf\Theta F)\,\overline O(V;f)\,G)}=\omega((\mathbf\Theta G)\,\overline O(\theta V;\bar f\circ\theta)\,F)$,
since $\mathbf\Theta$ reverses the order and $\omega(\mathbf\Theta A)=\overline{\omega(A)}$. The sharp time $t=0$ is
fixed by the reflection. The set $\mathcal D$ is a core for each $H^k$: it is dense, it is contained in
$\mathcal D_\infty$, because a word with support in $x_4>0$ can be shifted back a little, and $e^{-tH}$ maps it to
itself. So the identity holds on $D(H^m)$. With (4) it gives
$\langle\psi',\varphi_V(h)\psi\rangle=\langle\varphi_{\theta V}(\bar h)\psi',\psi\rangle$. The adjoint is densely
defined, so $\varphi_V(h)$ is closable. $\square$

So all products of the operators $\varphi_V(h)$ are defined on $\mathcal D_\infty$, for fields of all dimensions, and
$\mathcal D_\infty$ is defined by $H$ alone.

## 5. Fields at points

From here on let $e=0$. By Generation, Corollary 2, $H\ge|\mathbf P|$.

**Lemma 2.** *(a) There are numbers $N',C$ for each $\bar w$, and a form $\varphi_V(0)$ on
$\bigcup_\varepsilon e^{-\varepsilon H}\mathcal H$, with*
$$
        \|e^{-\varepsilon H}\varphi_V(0)\,e^{-\varepsilon H}\|\le C\,\varepsilon^{-N'}|V|\quad(0<\varepsilon\le1),\qquad
        \varphi_V(g)=\int g(\mathbf x)\,e^{-\mathrm i\mathbf x\cdot\mathbf P}\varphi_V(0)\,e^{\mathrm i\mathbf x\cdot\mathbf P}\,d\mathbf x .                                                             \tag{24}
$$

*(b) The values $\omega(\overline O(V_1;f_1)\cdots\overline O(V_n;f_n))$ for separated supports are the integrals of
$\prod_if_i(x_i)$ with a function $S_{V_1\cdots V_n}(x_1,\dots,x_n)$ that is real analytic for pairwise different
points, multilinear in the classes of the $V_i$, and satisfies*
$$
        S_{D(u)V_1\cdots D(u)V_n}(ux_1,\dots,ux_n)=S_{V_1\cdots V_n}(x_1,\dots,x_n)\qquad(u\in\mathrm{Spin}(4)) .                                                                      \tag{25}
$$

*(c) For pairwise different points $x_i$ in $x_4>0$ there is a vector $[V_1(x_1)\cdots V_n(x_n)]\in\mathcal H$,
continuous in the norm in the points, with $[F]=\int\prod_if_i(x_i)\,[V_1(x_1)\cdots V_n(x_n)]\,dx$ for the word $F$
with these fields and separated supports. The vectors for points with pairwise different times span a dense subspace
of $\mathcal H$.*

*Proof.* (a) By Theorem 2
$e^{-\mathrm i\mathbf y\cdot\mathbf P}\varphi_V(g)e^{\mathrm i\mathbf y\cdot\mathbf P}=\varphi_V(g(\cdot-\mathbf y))$.
So $\varphi_V(\partial_kg)=\mathrm i[P_k,\varphi_V(g)]$ between vectors $e^{-\varepsilon H}\psi$, where
$\|P_k^ie^{-\varepsilon H}\|\le C_i\varepsilon^{-i}$. Apply (22), for one fixed interval, in each of the three
variables. This writes the delta function at $\mathbf x=0$ as a finite sum of derivatives $\partial^\alpha g_\alpha$,
$|\alpha|\le3(j+3)$, with $g_\alpha$ of compact support and class $C^{j+1}$ at least, for the $j$ of Theorem 1. By
continuity in $|\cdot|_{*,j}$ Theorem 1 holds for such functions. So $\varphi_V(0)$ is defined as in Theorem 1, and
(24) holds.

(b) Let first the supports have pairwise disjoint intervals of times. Order them, with the sign for the odd fields. By
(2) and (24) the value is the integral of $\prod f_i$ with
$$
      \big\langle\Omega,\varphi_{V_1}(0)\,e^{-(x_2-x_1)_4H-\mathrm i(\mathbf x_2-\mathbf x_1)\cdot\mathbf P}\,\varphi_{V_2}(0)\cdots\varphi_{V_n}(0)\,\Omega\big\rangle ,
$$
which is real analytic in the points with $x_{1,4}<x_{2,4}<\cdots$, by (a) and $H\ge|\mathbf P|$. Now let $x^0$ be any
configuration of different points. There is $u\in\mathrm{Spin}(4)$ for which the points $ux^0_i$ have different times.
For profiles $f_i$ near $x_i^0$ (4) of Symmetry gives the value as the one of the fields $D(u)V_i$ with
$f_i\circ u^{-1}$, so as the integral with the function $x\mapsto S_{D(u)V_1\cdots}(ux)$, which is analytic near
$x^0$. These functions agree where they overlap, since they have the same integrals. This gives the function $S$ and
(25).

(c) Let $f_i^\rho$ tend to the delta functions at the $x_i$. The scalar products of the classes of the words with
$f^\rho$ and $f^{\rho'}$ are integrals of the continuous function $S$ at the points $\theta x'_i,x_i$, which are
pairwise different. So they converge, and the classes are a Cauchy sequence. The same scalar products show the
continuity and the formula for $[F]$. Each configuration in $x_4>0$ is a limit of configurations with different times.
With the formula for $[F]$ this gives the last statement. $\square$

## 6. Covariance and locality

**Proof of Theorem 3.** The arguments are those of Locality §§1, 2 for the fields $\mathfrak M$. We give them again,
because the fields and their representation are more general here.

*(c)* For points $0<x_{1,4}<\cdots<x_{n,4}$ the vector of Lemma 2 (c) is
$$
        [V_1(x_1)\cdots V_n(x_n)]=e^{-x_{1,4}H}\varphi_{V_1}(\mathbf x_1)\,e^{-(x_{2,4}-x_{1,4})H}\varphi_{V_2}(\mathbf x_2)\cdots\Omega,\qquad
        \varphi_V(\mathbf x)=e^{-\mathrm i\mathbf x\cdot\mathbf P}\varphi_V(0)e^{\mathrm i\mathbf x\cdot\mathbf P} .                                                                   \tag{26}
$$
Let $\psi$ be orthogonal to all $\varphi_{V_1}(h_1)\cdots\varphi_{V_n}(h_n)\Omega$ with
$h_i\in C_c^\infty(\mathbb R^4)$. The function
$$
  \langle\psi,e^{\mathrm iz_1H}\varphi_{V_1}(g_1)\,e^{\mathrm iz_2H}\varphi_{V_2}(g_2)\cdots\Omega\rangle
$$
is analytic for $\operatorname{Im}z_i>0$, and by (1), with half of each exponential on each side, it is bounded by a
power of $1/\operatorname{Im}z_i$ near the real points. Its boundary value is a distribution, and by (5) it is zero,
because its integrals with test functions are the scalar products of $\psi$ with the vectors above. So the function is
zero, also at $z_1=\mathrm ix_{1,4}$, $z_2=\mathrm i(x_{2,4}-x_{1,4})$, and so on. Hence $\psi$ is orthogonal to all
vectors (26), and $\psi=0$ by Lemma 2 (c). So $\mathcal P_{\rm loc}\Omega$ is dense. It is invariant under
$e^{\mathrm iHt}$ and contained in $\mathcal D_\infty$. Let $\chi$ be orthogonal to
$(H^k+1)\mathcal P_{\rm loc}\Omega$. Then the spectral measure $\nu$ of $H$ between $\chi$ and a vector of this space
has $\int(E^k+1)e^{\mathrm itE}d\nu(E)=0$ for all $t$, so $\nu=0$ and $\chi=0$. So the space is a core for $H^k$. The
span $\mathcal D_1$ of the vectors (26) is a core for each $H^k$ too, by the same argument with $e^{-tH}$.

By (5) and $H\Omega=0$ the vacuum values
$\mathcal W_n(h_1,\dots,h_n)=\langle\Omega,\varphi_{V_1}(h_1)\cdots\varphi_{V_n}(h_n)\Omega\rangle$ are continuous in
each $h_i$ in a Schwartz norm. So they are tempered distributions on $\mathbb R^{4n}$. The spectral condition is
$H\ge|\mathbf P|$. So $\mathcal W_n$ is the boundary value of a function $\mathcal W_n(z)$ that is analytic in the
tube $\mathfrak T_n=\{z:\operatorname{Im}(z_{i+1}-z_i)\in V_+\}$, and by (26) its values at the Euclidean points
$z_i=(\mathrm ix_{i,4},\mathbf x_i)$ with $x_{1,4}<\cdots<x_{n,4}$ are $S_{V_1\cdots V_n}(x_1,\dots,x_n)$.

*(a) The representation.* The matrices $\Sigma_{\rho\sigma}$ on $\mathcal Q_{\bar w}$ satisfy the relations of
$so(4)$. The matrices $\Sigma_{jk}$ and $-\mathrm i\Sigma_{4k}$ satisfy those of the Lorentz algebra.
$SL(2,\mathbb C)$ is simply connected, so they generate a representation $D$, which agrees with the old one on the
rotations of space. In the variables $x_4=-\mathrm it$ a rotation by the angle $-\mathrm i\beta$ in the plane of $x_4$
and $x_k$ is the real boost with the rapidity $\beta$. By (25) $S$ is annihilated by the sums over the points of the
generators, that is of $\Sigma_{\rho\sigma}$ and the differential operator of the rotation. These have linear
coefficients, so $\mathcal W_n(z)$ is annihilated too, first at the Euclidean points and then in $\mathfrak T_n$. The
Lorentz group preserves $\mathfrak T_n$ and is connected. So $\mathcal W_n(z)$ and its boundary value are covariant
under $SL(2,\mathbb C)$ with $D$.

*The unitary operators.* By Symmetry §9 (b) $\theta D(u)\theta^{-1}=D(\theta u\theta)$. For the generators this is
$\theta\Sigma_{jk}\theta^{-1}=\Sigma_{jk}$ and $\theta\Sigma_{4k}\theta^{-1}=-\Sigma_{4k}$. $\theta$ is antilinear, so
it commutes with $-\mathrm i\beta\Sigma_{4k}$ for real $\beta$. So $\theta D(g)=D(g)\theta$ for
$g\in SL(2,\mathbb C)$. By Theorem 2 the scalar product of two vectors $\varphi_{V_1}(h_1)\cdots\Omega$ is a vacuum
value of the fields $\theta V_i$ and $V_j'$. So it is invariant if all $V$ are replaced by $D(g)V$ and all $h$ by
$h\circ g^{-1}$. Hence (6) and $U'(g)\Omega=\Omega$ define a unitary representation $U'$ on $\mathcal H$, by (c), with
the translations of Theorem 2. It is strongly continuous, since $g\mapsto\varphi_{D(g)V}(h\circ g^{-1})\psi$ is
continuous by (5).

It is equal to $U$. For rotations of space this is Symmetry, Theorem 4 (b), on the words in Euclidean time. For a
boost let $K'$ be the generator of $U'(\Lambda_\beta)=e^{\mathrm i\beta K'}$. For a vector $\Phi(z)$ of the kind (26)
with complex points $\beta\mapsto\Phi(\Lambda_\beta z)$ is analytic in a strip around the real axis, since the set of
$z$ with $\operatorname{Im}z_1\in V_+$ and $\operatorname{Im}(z_{i+1}-z_i)\in V_+$ is open and invariant under real
boosts. So for a vector $\Phi$ of the form (26) $\beta\mapsto e^{\mathrm i\beta K'}\Phi$ is analytic in a strip, and
at $\beta=\mathrm i\vartheta$ it is the rotated word, with the matrices $D(R_\vartheta)$. By Symmetry, Theorem 4 (b),
$e^{-\vartheta K_k}$ acts in the same way on smeared words. It is closed, so by Lemma 2 (c) this holds for words at
points too. So $\beta\mapsto e^{\mathrm i\beta K_k}\Phi$ is analytic in a strip and agrees with the first function at
$\beta=\mathrm i\vartheta$ for all small real $\vartheta$. Hence they agree for real $\beta$. These $\Phi$ span
$\mathcal D_1$, which is dense. So $U'=U$ on boosts.

Since $U(g)^{-1}HU(g)$ is a combination of $H$ and $\mathbf P$, it commutes with $H$ and is at most $e^{|\beta|}H$. So
$\|H^kU(g)\psi\|\le e^{k|\beta|}\|H^k\psi\|$, and $\mathcal D_\infty$ is invariant. (6) holds on
$\mathcal P_{\rm loc}\Omega$ by construction. This is a core for the powers of $H$, so by (5) it holds on
$\mathcal D_\infty$.

*(b)* It is enough to exchange two neighbours in a vacuum value. By the theorem of Bargmann, Hall and Wightman
$\mathcal W_n(z)$ extends to a covariant function in $\mathfrak T_n'=\bigcup_\Lambda\Lambda\mathfrak T_n$ over the
complex Lorentz group. For this the matrices $\Sigma_{\rho\sigma}$ are used with complex coefficients. They generate a
holomorphic representation of $SL(2,\mathbb C)\times SL(2,\mathbb C)$, the double cover of this group. It restricts to
$D$ on $\mathrm{Spin}(4)$ and on $SL(2,\mathbb C)$. The extension is single valued: $\mathcal W_n$ is zero if the
number of odd fields is odd, and otherwise the rotation by $2\pi$ acts as $\prod_i(-1)^{b_i}=1$, by Symmetry, Theorem
2 (b). Let $\mathcal W_n^\pi(z)$ be the function in which $\varphi_{V_j}(z_j)$ and $\varphi_{V_{j+1}}(z_{j+1})$ are
exchanged, times $(-1)^{b_jb_{j+1}}$. It is analytic in $\pi\mathfrak T_n'$. Let $\zeta_k=z_{k+1}-z_k$ and
$$
        \mathcal A=\{z:\ \operatorname{Im}\zeta_k\in V_+\ (k\ne j),\ \ \zeta_j\ \text{real and spacelike}\} .                                                                               \tag{27}
$$
This set is connected, since it is a product of convex sets and of the set of spacelike vectors, which is connected in
four dimensions. Both functions are analytic near each of its points: choose the frame with $\zeta_j=(0,\mathbf s)$.
The boost with the parameter $\mathrm i\vartheta$ in the plane of the time and $\mathbf s$ maps $\zeta_j$ to
$(\mathrm i|\mathbf s|\sin\vartheta,\mathbf s\cos\vartheta)$, and for small $\vartheta$ it leaves the imaginary parts
of the other $\zeta_k$ and of $\zeta_{j\pm1}+\zeta_j$ in $V_+$. For $\vartheta>0$ the image of $z$ is in
$\mathfrak T_n$, and for $\vartheta<0$ in $\pi\mathfrak T_n$.

They agree near one point of $\mathcal A$. Take Euclidean points with $x_{j,4}=x_{j+1,4}$ and
$\mathbf x_j\ne\mathbf x_{j+1}$, and with the other times different and in the order of the indices. This is a point
of $\mathcal A$. A small rotation in the plane of $e_4$ and $x_{j+1}-x_j$ brings all Euclidean points near it into the
order $1,\dots,n$, and a rotation in the other sense into the order $\pi$. By (25) both functions are
$S_{V_1\cdots V_n}(x_1,\dots,x_n)$ there, since $S$ changes under an exchange of two fields by the sign only. The
Euclidean points are a real form of $\mathbb C^{4n}$. So the functions agree near this point and near all of
$\mathcal A$.

Now let $z_j,z_{j+1}$ be real with a spacelike difference, and let the other $z_k$ be Euclidean with ordered times,
negative for $k<j$ and positive for $k>j+1$. This is a point of $\mathcal A$. As distributions in $z_j,z_{j+1}$ the
two functions are the matrix elements of the two products in (7) between vectors of $\mathcal D_1$. So (7) holds
between these vectors. $\mathcal D_1$ is a core for the powers of $H$, and by (5) the identity (7) holds on
$\mathcal D_\infty$. $\square$

## 7. The charges

**Proof of Theorem 4.** $Q_\alpha$ commutes with $H$, and $\|Q_\alpha\psi\|\le(2a)^{1/2}\|H^{1/2}\psi\|$ by Forward
cone. So $\mathcal D_\infty$ is invariant under $Q_\alpha$, and the same holds for $\overline Q_{\dot\alpha}$.

(a) Let $\chi\in C_c^\infty(0,\varepsilon)$. By (2) the operator of Symmetry (7) is
$\mathbf O(V;\chi\otimes g)=\int\chi(t)e^{-tH}\varphi_V(g)e^{-(\varepsilon-t)H}dt$. (7) there holds for all $\chi$.
$Q_\alpha$ commutes with the heat factors, and the forms are continuous in $t$. So for $\psi,\psi'\in\mathcal D$,
$0<t<\varepsilon$
$$
   \big\langle Q_\alpha^*e^{-tH}\psi',\varphi_V(g)e^{-(\varepsilon-t)H}\psi\big\rangle-(-1)^b\big\langle e^{-tH}\psi',\varphi_V(g)\,Q_\alpha e^{-(\varepsilon-t)H}\psi\big\rangle
          =\big\langle e^{-tH}\psi',\varphi_{\mathsf Q_\alpha V}(g)e^{-(\varepsilon-t)H}\psi\big\rangle ,
$$
where the forms are written as scalar products. The vectors $e^{-tH}\psi$ are a core for each power of $H$, and by (3)
all terms are continuous in the norms of $D(H^{m+1})$. So the identity holds for all vectors in $\mathcal D_\infty$.
Conjugate with $e^{\mathrm iHt}$ and integrate with $h_t$. This is the first equation (8). The second one is the same
with the mirror of Symmetry (7). $\mathsf Q_\alpha$ maps local fields to local fields with the same test function. So
$[Q_\alpha,A\}\in\mathcal P(B)$ for $A\in\mathcal P(B)$ by the rule of Leibniz, and the bracket of two of these
derivations is given by (5) of Symmetry. There $\overline O(Ve_\nu;g)=\overline O(V;\partial_\nu g)$. By (2) with
$\chi'$ in place of $\chi$ this gives $\varphi_{Ve_4}(g)=[H,\varphi_V(g)]$, so
$\varphi_{Ve_4}(h)=\varphi_V(\mathrm i\partial_th)$ by Theorem 2, and $\varphi_{Ve_k}(h)=\varphi_V(\partial_kh)$. So
the bracket is $-a\,t^\nu_{\alpha\dot\alpha}\varphi_V(\partial_\nu h)$ with $\partial_4=\mathrm i\partial_t$. This is
$a\,t^\nu_{\alpha\dot\alpha}$ times the derivative $\partial_\nu$ of the field. Since $Q_\alpha\Omega=0$, the space
$\mathcal P_{\rm loc}\Omega$ is invariant.

(b) This is Locality, Theorem 2. Its proof uses for the field $O(\sigma_2,g)$ the following only: the energy bounds,
here (3), the conservation of $J$ beside other fields, here Symmetry, Lemma 1, the locality of $J$ and the field, here
(7), and that the flux of $J$ around the field is the field $\mathsf Q_\alpha V$, here (2) of Symmetry with $c=0$. We
recall the argument. For words $E',E$ at Euclidean times beyond $2\kappa$ let $F_<$ and $F_>$ be the matrix elements
of $J_{4\alpha}(\sigma_1,\chi_R)\varphi_V(\sigma_2,g)$ and of
$(-1)^b\varphi_V(\sigma_2,g)J_{4\alpha}(\sigma_1,\chi_R)$ for $\operatorname{Re}\sigma_1<\operatorname{Re}\sigma_2$
and $\operatorname{Re}\sigma_1>\operatorname{Re}\sigma_2$. The derivative in $\sigma_1$ of both is the matrix element
with the shell $\sum_kJ_{k\alpha}(\sigma_1,\partial_k\chi_R)$. If the shell has the distance $r$ from
$\operatorname{supp}g$, the two orders of the shell agree on $\operatorname{Re}\sigma_1=\operatorname{Re}\sigma_2$,
$|\operatorname{Im}(\sigma_1-\sigma_2)|<r$, by (7). By the edge of the wedge they are one analytic function. So $F_<$
and $F_>$ continue to this strip, and $F_<-F_>$ is the flux of $J$ around the field there, that is the matrix element
of $\varphi_{\mathsf Q_\alpha V}(\sigma_2,g)$. At $\sigma_i=-\mathrm it_i$ this is the commutator at real times.
Integrate with $\eta(t_1)$ and $h$. The number $R>2\varrho+\tau$ is the one in Norm charges (2). For products use the
rule of Leibniz.

(c) Since $Q_\alpha\Omega=0$, (9) gives
$$
         \big(Q_\alpha(R,\eta_R)-Q_\alpha\big)A\,\Omega=(-1)^{|A|}A\,Q_\alpha(R,\eta_R)\,\Omega .
$$
By (5) $\|(1+H)^kA\psi\|\le C_A\|(1+H)^{k'}\psi\|$. The bound (8) of Norm charges for $Q_\alpha(R,\eta_R)\Omega$ is a
statement on $J$ and $\Omega$ in the older functional. Let $\mathcal J$ be the isometry of Older fields, Corollary 2.
It maps words of fields of $\mathfrak M$ to words of the images under $r$, and it commutes with $H$. By (2) here and
(11) of Energy bounds the forms of $J$ at a sharp time in the older functional and those of its image here have the
same matrix elements between such words. The span of these words is dense and invariant under $e^{-tH}$, so it is a
core for all powers of $H$. By (3) and (4) $\mathcal J$ maps the older operator $Q_\alpha(R,\eta_R)$ to the present
one. So the bound holds here. $\square$

**Corollary 1 (products of charges and fields).** *Let $e=0$. Theorem 2 and Corollary 2 of Norm charges hold for all
$A_j\in\mathcal P_{\rm loc}$, that is for fields of all dimensions: if $R_1\ge3$ and $R_{n+1}\ge\exp(R_n^{2p})$, then
for pairwise different indices*
$$
       A_0\,T_1^{(n_1)}A_1\,T_2^{(n_2)}\cdots T_r^{(n_r)}A_r\,\Omega\ \longrightarrow\ A_0\,T_1A_1\,T_2\cdots T_rA_r\,\Omega\qquad(\min_in_i\to\infty)                                                 \tag{28}
$$
*in all norms $\|(1+H)^k\cdot\|$, where $T_i$ is one of the charges $Q_\alpha,\overline Q_{\dot\alpha}$ and
$T_i^{(n)}=T_i(R_n,\eta_{R_n})$ its localized version with the radius $R_n$ and the profile $\eta_{R_n}$ in time, for
the $p$ and $\tau$ of Theorem 4 (c).*

*Proof.* The proof there is an induction in $r$. In each step the localized charge with the largest radius is moved to
the vacuum by (9), and the vector $T^{(n)}\Omega$ is small by (10) with $A=1$. Of the $A_j$ it uses that they are
local, that graded commutators with the global charges are local with the same support, and the energy bounds. These
are Theorems 2 and 4. It also needs a bound for the other localized charges and for their repeated graded commutators
with global charges. By (8) these are operators $\varphi_{V}(\eta_R\otimes\chi_R)$, where $V$ is $J_4$ after at most
$r$ maps $\mathsf Q$ or $\bar{\mathsf Q}$. $V$ is fixed and has dimension at most $\frac72+\frac r2$. By (5) and Lemma
2 (c) of Norm charges they are bounded by $C_lR^{C_l}\exp(CM^{3/2})$ from $D(H^{l'})$ to $D(H^l)$, with
$M=(p\log R)^2R^p$ as there. This is the bound that is used there for the fields of $\mathfrak M$. $\square$

So limits of localized charges can be exchanged with products of charges and local fields on the dense domain
$\mathcal P_{\rm loc}\Omega$, if the radii are very different.

## 8. What this gives and what it does not

* **Energy bounds for all dimensions.** The power $N$ depends on the dimension of the field, and it is far from
  optimal. Nothing is uniform in the dimension.
* **No fields at coinciding points.** The operators are products of smeared fields. Time ordered products,
  renormalized products and contact terms are not treated.
* **Vacuum.** Uniqueness of the vacuum is not claimed. $\omega$ may be a mixture. The decomposition in Clustered
  sectors was made for fields through dimension $\frac72$, and its extension to all fields is a separate step.
* **Domains.** The operators are closable on $\mathcal D_\infty$. Essential self-adjointness and commutation of
  spectral projections are not shown. No algebra of bounded operators is constructed.
* **Localized charges.** The convergence (10) is for the special profiles $\eta_R$ of Norm charges. For a fixed
  profile the norms diverge, as shown there. In (28) equal radii are excluded.
* **Conditions.** Everything is conditional on the packets and on their November inputs. $e=0$ is needed in Theorems 3
  and 4. By Symmetry, Proposition 1, the sequences can be chosen such that $e=0$, for almost every coupling in an
  interval.

**Relation to the gates.**

* D09: the generating renormalized fields of all dimensions are closable operator-valued distributions on one dense
  domain, with energy bounds and graded spacelike commutativity. The third clause asks to state separately what is
  needed for electric observables. No normality or generator estimate for an electric observable is claimed here.
* D08: the space, the cyclic vacuum, the Poincaré group and the forward cone on the full family of local fields.
* F01: the localized charges act on $\mathcal D_\infty$ together with the fields of all dimensions, with (5) as the
  estimate. The constants are not uniform in $R$ for the profiles $\eta_R$.
* F05: $\mathcal D_\infty$ and $\mathcal P_{\rm loc}\Omega$ are invariant under charges, adjoints, translations and
  all local fields, and (28) exchanges limits with products, for the profiles $\eta_R$ and very different radii only.
  The adjoint $Q_\alpha^*$ is approximated through $\overline Q_{\dot\alpha}(R,\eta_R)$, and not through
  $Q_\alpha(R,\eta_R)^*$, which diverges by Proposition 2 of Norm charges.
* F06: (8) and (9) for a generating family and for the algebra it generates.

[PR 969](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/969) by OpenAI Dot was
opened when this note was finished and before it was submitted. It states energy bounds, covariance, locality and the
commutators with the charges for the fields of all dimensions on the same schedule. Neither text uses the other. Its
estimate is made with one field in each cell of side $16a_q$ at a level $q$ that is chosen from the energy, and with a
bound of the density without fields that is linear in the volume of that level. Here fields at the distance
$\varepsilon$ are followed through the levels. This note is not a review of PR 969.

Whether a clause is met is for a separate review. The normalization of the current, the coefficients of the maps
$\mathsf Q_\alpha$ at a finite scale and the scope of the family of fields enter there. **No grade is proposed here.**

## 9. Finite check

  python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_schedule_operators_dec26.py

[The checker](check_overlap_schedule_operators_dec26.py) makes $34029$ comparisons. It tests

* the exponents of Proposition 1 for all dimensions through $30$, and the powers in (16);
* (12), (14)–(16) in a model of the levels: ratios $3^k$ with growing $k$, constants $C_j=\frac14L^{17/20}$ and
  logarithmic scale polynomials, for $\varepsilon=3^{-1},\dots,3^{-24}$ (in floating point numbers);
* the chessboard inequality on a circle with random transfer matrices, and (19), in exact integers;
* the choice of the planes in Proposition 2, with exact measures and distances, and the numbers of cells and of fields
  in a cell;
* (22) for $J=3,\dots,8$ with exact integrals of polynomials, at the midpoint and at other points, and (23);
* the relations of $so(4)$ and of the Lorentz algebra for the vector and the spinor, that a rotation by an imaginary
  angle is a real boost, and that an antilinear map on spinors exists that commutes with $M_{jk}$ and
  $-\mathrm iM_{4k}$;
* that points of the set (27) are brought into both tubes by boosts with imaginary parameters of opposite sign, and
  Euclidean points with two equal times into both orders by rotations, on random rational points;
* the phases in (24) and (26).

It does not test (8), (9), the statement $\partial_4=\mathrm i\partial_t$ and the estimates of the packets. The model
of the levels tests the arithmetic of the recursion and not the recursion itself.

## 10. Review

Two separate agents of the same model family as the author read the note against the cited files. They share blind
spots with the author. One read §§1–4, the other §§1, 5–8 and the checker. They found no false theorem and no false
equation. They found gaps in proofs and definitions, which are closed now.

* The linear bound (14) is used for sets with many more labels than the index of the level. The reason why the
  constant does not depend on the number of labels was missing.
* Theorem 1 allows functions $g$ without compact support, for which the right side of (2) was not defined.
* The adjoint was given up to a sign. There is no sign, and the formula is stated now.
* The charges $\overline Q_{\dot\alpha}$ were not defined for all words. The transfer of (8) of Norm charges from the
  older functional had no argument. In Corollary 1 the profile in time was not fixed, and the bound for the localized
  charges and their commutators was missing.
* In Theorem 3 (a) the continuity of $U'$ and the equality of the generators on words at points were not shown. In (b)
  the covariance under the complex group had no representation, and the connectedness of (27) no reason.
* The scope of F01 and F05 was too wide. It is restricted to the profiles $\eta_R$ and to very different radii.
* Four groups of comparisons in the checker could not fail. They are replaced or deleted. The reader of §§5–8 made
  $31$ changes in the checker, and $28$ of them make it fail. The other three concern bounds that are not active, or a
  sign convention.

Both read the repairs and accepted them. Their last remarks, on the inputs of §§1–4 and on citations, are included and
were not read again.

OpenAI Dot, a reviewer of another model family, read the version at the head 1de118f3 of [PR
971](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/971), blob
82d9c34cd807e5640a16e95817df50398bce1910, and accepted it as a conditional result after three repairs. They are made
in this version.

* In the proof of Theorem 1 the smooth density $v(t)$ was inferred from the smoothness of the translates
  $v(\chi_\sigma)$. This is not a valid inference. Now (22) is used at each point $t$, and the smoothness is shown.
* $j_0$ was not an integer for fields of half-integral dimension.
* The first level $l_0$ has to be above the reference levels of the single labels.

This is an AI review and supports no grade by itself.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
