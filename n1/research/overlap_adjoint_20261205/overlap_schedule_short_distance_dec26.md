# Short distances of the local fields of every dimension on the common schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, E07.2 and E11.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**. Use

* [Common §1](overlap_schedule_common_dec26.md), blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
* [Integration §§1–4](overlap_schedule_step_dec26.md), blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
* [Columns §§1–4](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
* [Products §§1–5](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
* [Reflection §§4–5](overlap_schedule_reflection_dec26.md), blob **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**,
* [Derivatives §§1, 3 and 4](overlap_schedule_derivatives_dec26.md), blob **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**,
* [Limits §§1–5](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Spin history §§1–3](overlap_schedule_bands_dec26.md), blob **74bd292239c35addb62e0774ca61a0914f78a452**,
* [Stationary history §§1–2](overlap_schedule_stationary_dec26.md), blob **2aed01970a66f66d323d33ed362d1e66aabe5280**,
* [Fixed marks §§1–4](overlap_order_marks_dec26.md), blob **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**,
* [Fixed integration §§2–5](overlap_order_integration_dec26.md), blob **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**,
* [Fields §§1–3](overlap_fields_all_dimensions_dec25.md), blob **62a24320746e84e9a011578754baed6f9886bbbd**,
* [Short distance](overlap_short_distance_dec25.md), blob **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**,
* [Window step (3)](overlap_window_step_dec25.md), blob **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**,
* [Window gauge §2](overlap_window_gauge_dec25.md), blob **25bba83cdbfe256887b59afe61ea52c6561beb53**,
* [Phase §§1–3](overlap_current_phase_dec25.md), blob **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**,
* [Conditions §§2–5](overlap_current_comparison_conditions_dec26.md), blob **ae7c63a66482e8f2e0b323504398db8960f513b5**,
* [Window §§1–4](overlap_current_comparison_window_dec26.md), blob **30e69f27b1122fcdf20d753172373db4d7d575d8**,
* [Transfer §1](overlap_ap_transfer_dec25.md), blob **71c4d99638ef5283b3eecc59c5b545b15e8bf93f**,
* [Conditional §1](overlap_division_conditional_dec25.md), blob **4d84092270ce5f5e2ca81398c493a138155552e5**, and
* [Schedule breaking, Corollary 2](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**.

The last one is on the branch of
[PR 947](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/947) and not yet on
main. The others are on main. Conditions §§3 and 4 supplement the parts of Reflection that are used in §3.

The notes on the common schedule construct one functional $\omega_\infty$ with the gauge-invariant local fields of
**every** dimension. They do not show that these fields are different from zero. The earlier note Short distance
settles this for the older integration with a fixed block ratio, for fields of dimension at most four. The notes
Window and [Matching](overlap_current_comparison_matching_dec26.md), blob **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**, by OpenAI Codex settle it on the common
schedule for the $6$ bilinears and the $24$ fields of dimension $\frac72$, and identify these with the older ones.
Here the comparison with free fields is made on the common schedule for all dimensions, for products of any fixed
number of fields.

* Take a fixed number of local fields of any dimensions, on separated supports of the size $a_q$, and normalize them
  at the scale $a_q$. Let $q$ run through the interiors of the plateaus of the schedule. Then their products tend to
  those of the Wick polynomials of three Maxwell fields and one free adjoint Majorana field (Theorem 1).
* So up to each dimension, and in each parity, there are at least as many independent renormalized fields as there
  are independent free fields (Theorem 3). This counts the larger family of labels in §1. All $6$ fields of
  dimension $3$ and all $24$ fields of dimension $\frac72$ are independent.
* The conserved current $J^u$ of the breaking note is not zero, and it is the only conserved combination
  of $S$ and $T$, up to a phase. At short distance it tends, up to a phase, to the classical supercurrent
  $\gamma(F)\cdot\gamma_\mu X$ (Theorem 4).
* The state space is infinite dimensional in both parities (Theorem 5).

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes.
$m=0$. The limits are those of Limits §1 with one more family of labels, on a further subsequence (§1). No grade is
changed here.

## 1. Levels, and fields normalized at a small scale

**The schedule.** Use the levels $s=0,\dots,N$, the ratios $L_s=L(J_s)$, $M_{i,s}=a_i/a_s$ for
$i\le s$, the numbers $x_s,b_s,S_s,t_s,h_s$ and the scale polynomials of Integration §1. By the
theorem of Common §1 finitely many further requirements are allowed at each index $j$. We require
the following for all lists of at most $j$ labels of dimension at most $j$, for margins
$\delta_1\ge1/j$ and for supports in balls of radius at most $j$. The pre-ratio constants $C_j$
below obey $C_j\le L(j)^{1/600}$. The constants of this note that depend on the ratio, and the
reciprocals of its rates, are in the list (3) of Integration. Then by (4) there each scale
polynomial obeys
$$
        p_s\le P_s,\qquad P_s:=\exp\big((1+\log\log x_s)^3\big).                                                  \tag{1}
$$
Since $x_s=x_q+\frac{11}{3\pi^2}\log M_{q,s}$ and the derivative of $(1+\log\log x)^3$ tends to
zero, for each $\delta>0$ and all $q\ge q_0(\delta)$
$$
        P_s\le P_q\quad(s\le q),\qquad P_s\le P_q\,M_{q,s}^{\delta}\quad(s\ge q).                                  \tag{2}
$$
$C$ is a number that depends on the dimensions, the number of labels and $\delta_1$ only. It can
change from line to line.

**Interior levels.** Put $K_q=\lceil(1+\log\log x_q)^5\rceil$. A level $q$ is *interior* of index
$j$ if $J_s=j$ and $h_s=h(j)$ for all $|s-q|\le4K_q$. By Common §1 the number $x_s$ at the end of
a plateau is at least the cube of its value at the beginning, and one step changes it by at most
$C\log L(j)\le C(1+\log\log x_s)^{1/10}$. So for each large $j$ there are interior levels, for
example those with $x_q$ close to the square of the first value. *For $q\to\infty$ in the
interior* means along interior levels, so that $j\to\infty$ too.

**Coordinates.** Fix a parity and a dimension $\bar w$ in it. Let
$\mathcal V_{\bar w}=\bigoplus_{w+|\gamma|\le\bar w}V_w$ be the space of Fields (16) for one
label, with the elements $V=(v_{w,\gamma})$. Here $V_w$ is the space (2) of Fields and $\gamma$ is
a multi-index of profile derivatives.

*One label for each polynomial.* Let $O(V;f)$ be the renormalized field of Products (3) with the
column $a_r^4\,\mathcal D_s\mathcal L_{s,r}V$, where $r=r_{\bar w}$ is one reference level for all
components, and with $v_{w,\gamma}$ on the profile $\partial^\gamma f$ in the units of Columns.
The references $r_w$ of the single weights in Products lead to the same fields: a field there with
$v$ is the field here with $(a_{r_w}/a_r)^4\mathcal L_{r,r_w}v$. In the theorem of Limits §1 a
total derivative $\partial^\alpha u$ has no field of its own: Derivatives (8) inserts $u$ on the
profile $(-1)^{|\alpha|}\partial^\alpha f$. Here we keep in addition the fields $O(V;f)$ for
**all** $V$, with their own columns also if $v_{w,\gamma}$ is a total derivative. The construction
and the bounds of Products, of Reflection §5 and of Limits §§2–5 are made for all vectors of $V_w$
and do not use the choice in Derivatives §4. So after one more diagonal choice of subsequences all
these fields and their products have joint limits, with the same bounds and with reflection
positivity. We write $\omega_\infty$ for this larger functional. Restricted to the labels of
Limits §1 it is one of the functionals of the theorem there. The space $\mathcal V_{\bar w}$
contains each total derivative at least twice, in the component $(w,0)$ and as a lower field on a
derivative of the profile. That these fields are related in $\omega_\infty$ is not shown here.

*Units at a small scale.* For interior $q$ let $O^{[q]}(V;f)$ be the renormalized
field of Products whose array at the levels $s\ge q$ is
$$
     G_s(f)=\mathcal D_s\,\mathcal L_{s,q}V\ (f),\qquad\text{with }v_{w,\gamma}\text{ on the profile }a_q^{|\gamma|}\partial^\gamma f .          \tag{3}
$$
Below $q$ its arrays are the images under the linear step. All its scalars are subtracted. Since
$\mathcal L_{s,r}=\mathcal L_{s,q}\mathcal L_{q,r}$ by Columns (7),
$$
        O^{[q]}(V;f)=a_r^{-4}\,O\big(\mathcal L_{q,r}^{-1}V;f\big).                                                \tag{4}
$$
For fixed $q$ the matrix $\mathcal L_{q,r}$ and its inverse are bounded uniformly in $N,d$. Pass
once to a further subsequence of cutoffs and periods on which these matrices, the numbers
$\beta_q$ and the finite matrices $e_q$ below converge for all $q$. So $O^{[q]}$ is defined in
$\omega_\infty$. Columns measure a derivative of the profile at $q$ in units of $\rho_q=b_q^2a_q$.
In (3), (4) and below the matrices $\mathcal L_{s,q}$ and $\mathcal L_{q,r}$ are written in the
units $a_q$ at the level $q$. This is a multiplication by
$\operatorname{diag}(b_q^{\pm2|\gamma|})$ and costs a power of $b_q$.

**Profiles.** Fix $k$ labels with $f_i\in C_c^\infty$ supported in $|x|\le\varrho$, with mutual
distances at least $2\delta_1>0$. The radius $\varrho\ge1$ is fixed, and constants can depend on
it. For a point $z_q$ put $f^{(q)}(x)=f((x-z_q)/a_q)$. Let $R$ be the number of derivatives in
Limits (1) for this word, plus $\bar w$, and $\|f\|$ the norm of $C^R$. We take $\|f_i\|\le1$.
Each label is its own group in the sense of Products §5, so there are no subtractions between
them. The final scalar of Translations (5)–(6), named in Conditions §5, changes one-point
functions and contacts only. For even labels it is included in the subtraction of the one-label
scalar here.

## 2. Free fields, Wick stencils and the theorem

**Free fields.** Let $\langle\ \rangle_0$ be the Gaussian functional (4) of Short distance on
$\mathbb R^4$, with three Maxwell fields and one adjoint Majorana field. An element $v\in V_w$ is
an invariant local polynomial in the curvature and the gluino, by Lemma 1 of Fields. For
$F=\mathrm dA$ linear in $A$ let $\Phi(v;f)$ be the Wick ordered polynomial
$\int f\,{:}v(F,X){:}$, and for $V\in\mathcal V_{\bar w}$ let
$\Phi(V;f)=\sum\Phi(v_{w,\gamma};\partial^\gamma f)$. Covariant derivatives are ordinary ones
here, and the Bianchi identity holds. The field equations are not imposed on $V_w$, but
$\Phi(v;f)$ vanishes if they make $v$ vanish.

**Free lattice functionals.** Let $q$ be interior. For $|s-q|\le3K_q$ let $\langle\ \rangle_s$ be
the quasi-free functional on the cover at level $s$. Its variables are the curls $\mathrm dy$ of
$y=\sqrt{\beta_q}\log U$, with the covariance
$$
          d_1\,(d_1^\dagger H_sd_1+d_0d_0^\dagger)^{-1}d_1^\dagger ,                                                 \tag{5}
$$
where $H_s$ is the curvature metric of the classical action at level $s$, and the letters $X$. The
regular letters at a level $s$ have projected arguments. So their contraction is the second line
of Phase (1): the matrix of the graph $X_{s,N}$ minus the occupied projection $P_{s,N}$, both from
Spin history §2. With the matrix of the graph alone the flat steps below would not compose
(Conditions §2). A raw letter has the first line there. A common $\beta_q$ is used on all these
levels.

**Wick stencils.** Put $t=q+2K_q$. For $v\in V_w$ let $\mathsf G_v$ be the combination of stencils
of Fields (5) at level $t$. Replace each clover divided by $t_t$ by $\sqrt{\beta_q}$ times the
clover, and drop the factors $h^{-k}$. For a stencil with the factors $Z_1,\dots,Z_m$, which are
centered differences of clovers and letters, take the sum over all sets of disjoint pairs
$\{Z_a,Z_b\}$ of
$$
         \pm\prod_{\text{pairs}}\big(-\langle Z^{\rm lin}_aZ^{\rm lin}_b\rangle_t\big)\ \prod_{\text{rest}}Z_a ,                       \tag{6}
$$
with the colors contracted, the sign of the reordering, and $Z^{\rm lin}$ the linear part. Omit
the terms without a factor $Z$. Call the result $\mathsf W_t(v)$. It is a combination of stencils
(4) of Fields of dimension at most $w$. Its linear parts form the Wick ordered polynomial with
respect to $\langle\ \rangle_t$.

**Raw fields.** Let $\mathcal X_q(v;f)$ be the field that starts at level $t$ with **regular**
letters. Their arguments are $(1-P_{t,N})x$ for a particle and $P_{t,N}y$ for a hole, as in
*Another start* of Short distance §2 and in Window §1. The masks are those of Fixed marks §2. The
array is
$$
           A_t^o(f)=M_{q,t}^{\,w-4}\,f(a_to)\,\mathsf W_t(v)_o                                                      \tag{7}
$$
and it is integrated downwards on the same trajectory. This is a statement on arrays only. With
raw letters at $t$ the first step would contract with $M$ in place of $M-P$, and (6) would leave a
contraction $-P_{t,N}$ within one field, that is a field of lower dimension at the scale $a_t$.
The projection does not change the readings of a stencil through its own dimension, since a
derivative of $P$ in the momentum raises the dimension. Let $A_s$ be its arrays, and define
$e_q(v)\in\mathcal V_w$ by
$$
        \mathcal P\,\mathcal D_q\,e_q(v)=\mathcal P A_q ,                                                          \tag{8}
$$
with columns $\mathcal D_q$ that start at $t$ (their letters may be raw there), and with the
readings $\mathcal P$ of Columns §1 through the order $w$. So $O^{[q]}(e_q(v);f)$ has the same
readings at $q$ as the raw field. The numbers are the same at all roots, by the covariance
argument in Products §2. For $V\in\mathcal V_{\bar w}$ let $E_qV$ be the sum of the
$e_q(v_{w,\gamma})$ on the profiles $a_q^{|\gamma|}\partial^\gamma f$.

**Theorem 1.** *Fix $\bar w$, $k$ and $\delta_1$. For all interior $q$ of a sufficiently large
index the map $E_q$ on $\mathcal V_{\bar w}$ is invertible, $|E_q|+|E_q^{-1}|\le P_q^C$, and for
all $v_i\in V_{w_i}$ with $w_i\le\bar w$ and all $z_q$*
$$
 \boxed{\displaystyle
 \Big|\omega_\infty\Big(\prod_{i=1}^kO^{[q]}\big(e_q(v_i);f_i^{(q)}\big)\Big)
     -\Big\langle\prod_{i=1}^k\Phi(v_i;f_i)\Big\rangle_0\Big|\le\varepsilon_q\prod_i|v_i|\,\|f_i\|,\qquad
         \varepsilon_q=e^{-(1+\log\log x_q)^4}. }                                                                  \tag{9}
$$

Let $\kappa_q=(t_q\sqrt{\beta_q})^{n}h(j)^{l}$ on a type with $n$ curvatures and $l$ gluinos. A
contraction within one field leaves a field only if there are at least four factors, since there
is no invariant with one adjoint index. The first cases are $XXXX$ of dimension $6$ and $FXXX$ of
dimension $\frac{13}2$. So $e_q(v)=\kappa_qv+O(\varepsilon_q^2)$ for even $v$ with $w<6$ and for
odd $v$ with $w<\frac{13}2$. From there on $e_q$ can contain finite mixings with fields of the
same or of lower dimension and fewer factors, of order $P_q^C$. They depend on the lattice. This
is why (9) is formulated with $e_q$.

The proof follows Short distance. Three things are new. The fields have any dimension, so the
arrays above $q$ grow like a power of $M_{q,s}$, and there are mixings. The forms in the flat step
are polynomials of any degree. And the constants depend on the index $j$, which grows with $q$:
this is allowed because within one plateau they are fixed before the delay.

## 3. Arrays on separated profiles

Evaluate all arrays on the profiles $f_i^{(q)}$. For $|I|\ge2$ the arrays $A_s(I)$ start with
zero, and no local subtraction occurs, by Products §5. $|A_s(I)|$ is the supremum over roots and
$|A_s(I)|_1$ the **sum** over all roots, with cover exponent two. $W_s(I)$ is the scalar. Put
$c_w=\max(\bar w-4,0)+\frac12$.

**Lemma 1.** *Let $|V_i|\le1$. For the fields $O^{[q]}(V_i;f_i^{(q)})$ there are $c_1>0$ and
$K_0\le C(1+\log\log x_q)$ such that, for interior $q$ of large index and uniformly in $N$ and
$d$,*

* *(a) $|A_s(\{i\})|\le P_q^CM_{q,s}^{c_w}$ and $|A_s(\{i\})|_1\le P_q^CM_{q,s}^{c_w+4}$ for
  $s\ge q$;*
* *(b) for $|I|\ge2$ and $s\ge q$ one has $|A_s(I)|\le P_q^C$, and $|A_s(I)|\le e^{-E_s}$ if
  $s\ge q+K_0$, with $E_s=c_1M_{q,s}^{19/20}/b_q$;*
* *(c) $|A_s(I)|_1+|W_s(I)|_1\le P_q^CM_{s,q}^{-29/10}$ for $s<q$ and all $I$, with the subtracted
  scalars left out for $|I|=1$.*

*Proof.* (a) By (10) of Columns each inverse step above $q$ costs at most $L^{\bar w-4+1/(100j)}$,
without a further constant. The endpoint costs $C_{J_s}\le P_s$. The test norm of $f^{(q)}$ at
level $s$ is at most $\max(1,\rho_s/a_q)^R\le P_q^C$ by $\rho_s=b_s^2a_s$. Use (2) with a small
$\delta$. An entry of cover $n$ sees the profile only from the roots at a distance of at most
$Cnb_sa_s$ from its support. So one unit of cover pays the sum over the roots, up to the factor
$P_q^CM_{q,s}^4$.

(b) From $x_s=x_q+C\log M_{q,s}$ one has $b_s\le Cb_qM_{q,s}^{1/20}$. A nonzero entry reads
descendants in two supports at the distance $2\delta_1a_q$. So its cover is
$n\ge c\,\delta_1a_q/(b_sa_s)\ge4E_s$ for small $c_1$. By Columns (2) at the lowest dimension and
by Products (7)
$$
  |A_s(I)|\le C_jL\,|A_{s+1}(I)|+\sum_{\{I_i\},\,m\ge2}p_s^{m-1}\prod_{i=1}^m|A_{s+1}(I_i)|,\qquad j=J_{s+1},\ L=L_{s+1},          \tag{10}
$$
where the $L^4$ children are counted. Two more units of cover at the output gain $e^{-8E_s}$.
Choose $K_0$ so that $E_s\ge C(\log P_q+\log M_{q,s})$ for $s\ge q+K_0$. This holds with
$K_0\le C(1+\log\log x_q)$, because $\log b_q$ and $\log\log P_q$ are of this order. By (a), (2)
and $\log(C_jL_{s+1})\le\log P_s$ the gain pays all other factors, and the second bound follows by
induction in $|I|$ and downwards in $s$. The remaining $K_0$ steps cost $(C_jL)^{K_0}\le P_q$, and
at most $|I|-1$ products along a branch cost $P_q^C$.

(c) Distinguish one label. The first line of Columns (2) with $w=3$ gives the factor
$C_jL^{-3}\le L^{-29/10-1/20}$ for one occurrence in the total norm. There is no factor for the
children, since the sum runs over all roots. A product costs $p_s^{m-1}\prod_i|A_{s+1}(I_i)|_1$.
At $s=q$ all total norms are at most $P_q^C$ by (a), (b) and one unit of cover. For $m\ge2$ there
are at least two factors $M_{s+1,q}^{-29/10}$. So the sum over the levels converges, by induction
in $|I|$. The scalars have the same bound. $\square$

For $|I|\ge2$ let $w_I=\sum_sW_s(I)$ be the total scalar. By the lemma $|w_I|\le P_q^C$, and
$w_I=0$ if $I$ is odd.

**Theorem 2.** *For all selected periods and for $\omega_\infty$, with limits of the $w_J$ on a
further subsequence,*
$$
 \Big|\omega\Big(\prod_{i=1}^kO^{[q]}(V_i;f_i^{(q)})\Big)-\sum_\pi\epsilon_\pi\prod_{J\in\pi}w_J\Big|
        \le P_q^C\,M_{0,q}^{-14/5}\qquad(|V_i|\le1).                                                              \tag{11}
$$
*The sum is over the partitions $\pi$ of the labels into sets with at least two elements, and
$\epsilon_\pi$ is the sign of the reordering of odd labels.*

*Proof.* Let $\eta_i$ be the label variables and $\mathcal W(A)$ the coefficient of
$\prod_{i\in A}\eta_i$ in $\exp(\sum_i\eta_iO_i-\sum_{|J|\ge2}w_J\eta_J)$. As for Theorem 2 of
Short distance it is enough to show $|\omega_d(\mathcal W(A))|\le P_q^CM_{0,q}^{-14/5}$ for each
nonempty set $A$ of labels, uniformly in $d$. Take $A$ to be all $k$ labels.

*The filled torus.* Use the cells of Limits §3 with a fixed side, the planes there, and an offset
for which $z_q$ has a distance of at least $\delta_0$ from the faces, as in Limits §5. $q$ is so
large that all supports are in the ball of radius $\delta_0/2$ about $z_q$. Put the reflected
images of the $k$ labels in **every** cell $c$. For a set $I$ of labels $(i,c)$ let $m(I)$ be the
number of cells that occur. Sets with $m(I)=1$ obey Lemma 1. A set with $m(I)\ge2$ has
$n\ge c_0(m(I)-1)M_{0,s}^{19/20}$ for $s\ge l_0$, by Limits §3, with $c_0,l_0$ independent of $q$.
Give $I$ the weight
$$
 \Omega_s(I)=\begin{cases}r^{|I|}\Lambda_s^{m(I)},\quad\Lambda_s=M_{\max(s,l_0),q}^{14/5},&s<q,\\
      \big(r\,M_{q,s}^{-c_w-1}\big)^{|I|},&s\ge q .\end{cases}                                                       \tag{12}
$$
The weight of a union is at most the product of the weights, since $m(I\cup I')\le m(I)+m(I')$ and
$\Lambda_s\ge1$. Let $g_s$ be the supremum over roots of $\sum_{m(I)=1}\Omega_s(I)|A_s^o(I)|$, and
$h'_s$ the same for $m(I)\ge2$. One spare unit of cover sums over the cells near a root. By Lemma
1
$$
    g_s\le r\,P_q^CM_{s,q}^{-1/10}\quad(l_0\le s<q),\qquad g_s\le r\,P_q^CM_{q,s}^{-1/2}\quad(s\ge q),                              \tag{13}
$$
and $g_s\le rP_q^CM_{l_0,q}^{-1/10}$ for $s<l_0$. A set with $m(I)=m$ has at most $km$ labels. So
the proof of Limits (4) gives for $s\ge l_0$
$$
  h'_s\le\sup_{m\ge2}L^{(\frac{14}5+(c_w+1)k)m}\,e^{-2c_0(m-1)M_{0,s}^{19/20}}\Big(C_jL\,h'_{s+1}+p_s(g_{s+1}+h'_{s+1})^2\Big)            \tag{14}
$$
if $p_s(g_{s+1}+h'_{s+1})\le\frac12$, with $j=J_{s+1}$ and $L=L_{s+1}$. By Integration (3)–(4) the
logarithms of $L$, $C_j$ and $p_s$ are at most $C(1+\log\log x_s)^3$, and
$x_s\le x+C\log M_{0,s}$. So one can choose $l_0$ independently of $q$ such that the supremum
times $4(1+C_jL)(1+p_s)$ is at most $e^{-c_0M_{0,s}^{19/20}}$ for $s\ge l_0$. Take $r=P_q^{-C}$
with a large power. By (2) and (13) the smallness condition holds, and
$h'_s\le r\,e^{-c_0M_{0,s}^{19/20}}$ for $s\ge l_0$. Below $l_0$ the weights are constant, and
finitely many steps with fixed constants give $h'_s\le C_{l_0}r$.

*Scalars.* Those with $m(I)=1$ cancel exactly in $\prod_c\mathcal W_c$. Indeed the arrays are
covariant under the reflections, by Reflection §5, so the scalars of the reflected labels are the
numbers in the reflected word. Those with $m(I)\ge2$ are read with the constant weight at $l_0$.
The change of the weight costs $M_{l_0,s+1}^{(14/5+(c_w+1)k)m}$ at most, which is paid as in
Limits §3. Their sum is at most $C\,d^4$.

*The value.* In the coefficient of all labels each term is a product over sets $I_1,\dots,I_n$
that partition the labels. Every cell occurs in at least one of them. So
$\prod_i\Omega_0(I_i)\ge(r^k\Lambda_{l_0})^{M_c^4}$, where $M_c^4$ is the number of cells. With
the bounds of the unmarked part and of the vacuum in Reflection §4, used as for Limits (6) at
level zero, the filled value is at most $\kappa^{M_c^4}$ with
$$
      \kappa=C\,r^{-k}\Lambda_{l_0}^{-1}\le P_q^CM_{0,q}^{-14/5},                                                    \tag{15}
$$
uniformly in $d$, and in $N$ beyond the onset at $d$. By the chessboard estimate of Limits §4,
with $\mathcal W$ in one cell and the identity in the others, $|\omega_d(\mathcal W(A))|\le\kappa$
in the cutoff limit. This is independent of $d$ and passes to $\omega_\infty$. $\square$

The cells have a fixed size and not the size $a_q$. This is why the estimate needs the decay (c)
of the total norm. The number $\frac{29}{10}$ is less than the lowest dimension, three.

## 4. One step with the noise kept

By (11) the theorem is a statement on the numbers $w_J$. We compute them from the raw fields. Let
$q$ be interior, $j$ its index, $L=L(j)$ and $K=K_q$, and consider the steps $s+1\to s$ with
$q-K\le s<q+2K$. All of them have the same index and the same ratio, and the same $h$. By
Stationary history (1) and the small corrections $\Delta_s$ in Integration (5) adjacent couplings
differ by at most $C(1+(\log x_s)^{1/100}+\log L)\le P_q$. So $|\beta_s/\beta_q-1|\le P_q^C/x_q$ and
$x_s/x_q$ is as close to one.

**Forms.** Let $m_0=\lfloor2k\bar w/3\rfloor$. At a root $o$ of level $s$ let
$y=\sqrt{\beta_q}\log U$ in the axial frame at $o$, with $y=0$ on the axial tree. A *slot* $\xi$
is a link off the tree or a letter $X_\alpha(z)$, and $|\xi|$ is its distance from $o$. Each
summand of a form also keeps the projected sites of its labels, as in Phase §3. $D$ is the largest
distance of these from $o$. A *form* is a polynomial without a constant term
$$
 P=\sum_{2\le m\le m_0}\ \sum_{\xi_1,\dots,\xi_m}c(\xi_1,\dots,\xi_m)\,\xi_1\cdots\xi_m,\qquad
 |P|_\kappa=\sum|c(\xi_1,\dots,\xi_m)|\,e^{\kappa(D+|\xi_1|+\dots+|\xi_m|)} ,                                             \tag{16}
$$
with coefficients that are invariant under constant color rotations and have the symmetry of the
slots. A form of degree one does not exist, by the invariance. $|P|_{\kappa,1}$ is the sum over
all roots. By (12b) of Short distance each $y(\xi)$ is a sum of at most $C(1+|\xi|)$ curls
$\mathrm dy$ on a strip. The covariantization $\mathcal CP$ is defined as there: put
$\sqrt{\beta_q}\log U_{\mathsf p}$ for $(\mathrm dy)_{\mathsf p}$, transport all factors to $o$
along axial paths, and take as support the ball of radius $C_jb_s$ together with the
$b_s$-neighborhoods of the axial paths of the slots, with the good indicator. In units of $t_s$
the factor $t_s\sqrt{\beta_q}\le P_q$ appears for each link. As for (12c) there
$$
  |\mathcal CP|\le P_q^C|P|_\kappa,\qquad \sum|c_A(\xi_1,\dots,\xi_m)|\prod_i(1+|\xi_i|)\le P_q^C|A| ,                         \tag{17}
$$
where $c_A$ is the part of degree $m\le m_0$ at identity of an array $A$. At most $m_0\le R_s$
derivatives in links are used. Both hold for the total norms. The factor $e^{\kappa D}$ is needed
in the first bound, since the cover of an array contains the sites of its labels. For the second
bound on a finite torus see Phase §3, (5): the coefficients are recovered on a common box, and the
longer ones are in the error. The arrays (7) are $\mathcal CP+R$ with $|P|_\kappa\le P_q^CL^{CK}$
and $|R|\le P_q^CL^{CK}t_q$, since a clover is the linear curl up to $C(1+b)^Ct^2$.

**The flat step.** Let $\mathcal E_s$ map polynomials in curls and letters of level $s+1$ on the
cover to those of level $s$. Replace $\mathrm dy$ by $\mathrm d\mathsf A_sy'+\mathrm dZ$, with
$\mathsf A_s$ the flat stationary row and $Z$ the Gaussian field with the covariance
$C_{\rm id}(0)$ of the step. Replace the letters by the flat open ends of the letters of level
$s$, plus the projected flat contraction $M-P_{s+1,N}$ of Phase (2), in the sense of Wick's
theorem. For forms $P_{s+1}(J)$ of nilpotent labels define $w^\flat_s(J)$ and $P_s(J)$ by
$$
   \sum_J\big(w_s^\flat(J)+P_s(J)\big)\eta_J=\log\mathcal E_s\exp\Big(\sum_JP_{s+1}(J)\eta_J\Big) .                        \tag{18}
$$
A product has as its root the parent of the root of one of its factors, and one averages over the
factors with the same shares as in the marked recursion (Columns §1). The shares add up to one and
depend on the sets of labels only.

*The class is preserved.* The kernels of $\mathsf A_s$, of $\mathrm dZ$ and of the ends and the
contraction are at most $C'_je^{-2\kappa_0d}$ on the cover, with $d$ in units of level $s$ and
$\kappa_0>0$ depending on $j$, by Spin history §3, Stationary history §2 and the inverse slice
gap. Take
$$
           \kappa=\frac{\kappa_0}{2(m_0+1)},\qquad L\ge4(m_0+1) .                                                              \tag{19}
$$
The second condition holds for large $j$, since $L(j)\to\infty$. An output of (18) is a sum over
connected graphs. The vertices are forms and the lines are kernels. For each open end, and for the
label that is farthest from the root, choose a path in the graph from the root to it. It passes
each vertex at most once, so its length is at most $\frac1L$ times the sum of $D$ and of $|\xi|$
over all forms and slots, plus the lengths $d$ of the lines, plus a number $C$ for the change of
the root to its parent. There are at most $m_0+1$ such paths. So the exponent in the weight of the
output is at most
$$
    \kappa(m_0+1)\Big(\frac1L\Sigma+\sum_{\text{lines}}d\Big)+C\le\frac\kappa4\Sigma+\frac{\kappa_0}2\sum_{\text{lines}}d+C ,\qquad\Sigma=\sum_{\text{forms}}D+\sum_{\text{slots}}|\xi| .   \tag{20}
$$
The rate is not lowered, and three quarters of the input weight remain for polynomial factors. Fix
one root and sum over the positions along a spanning tree of the graph. The number of graphs is at
most $C_{m_0,k}$. This gives
$$
   |P_s(J)|_{\kappa,1}+|w^\flat_s(J)|\le C'_j\sum_{\{J_i\}}\prod_i|P_{s+1}(J_i)|_{\kappa,1} .                               \tag{21}
$$

**Lemma 2.** *Let the marked arrays at level $s+1$ be $\mathcal CP_{s+1}(J)+R_{s+1}(J)$, with
forms of degree at most $m_0$. Then those at level $s$ are $\mathcal CP_s(J)+R_s(J)$ and the
scalars are $w^\flat_s(J)+r_s(J)$, with (18), (21) and*
$$
 |R_s(J)|_1+|r_s(J)|\le P_q^C\sum_{\{J_i\}}\Big(\prod_i\big(|P|_{\kappa,1}+|R|_1\big)-(1-t_q)\prod_i|P|_{\kappa,1}\Big),           \tag{22}
$$
*where $P,R$ are taken at level $s+1$ and on $J_i$, and the sums are over the partitions of $J$.*

*Proof.* This is Lemma 3 of Short distance for polynomials in place of quadratic forms, in the
integration of the common schedule. At an interior step the order of smoothing, the ratio and $h$
do not change, so the estimates are those of Fixed integration and Fixed marks at the fixed order
$j$. The rows depend on the finer history, which has other indices too. Their bounds depend on the
indices at the step only, by Stationary history §2 and Spin history §3. We go through the proof and
give what is different.

*Factors $R$ and long coefficients.* Terms with at least one factor $R$ have the bound of Products
(7) in the total norm, with (17). Coefficients with a slot at a distance of more than $b_s$ cost
$P_q^Ce^{-\kappa b_s/2}\le P_q^Ct_q$. So let all inputs be $\mathcal CP$ with the other
coefficients.

*Terms with an unmarked factor.* These contain, besides the marked occurrences, at least one
unmarked regular occurrence, seed, tail, or a change of the wave, of a mask or of the
instructions. By Fixed marks §3 one can increase the bounds of all unmarked activities by the
reciprocal of $x_s^{-1/2}$ times a small inverse scale polynomial, and those of the marked ones as
for (3) there, at the same time, and the ratios in (1) there stay at most $\frac12$. Undoing the
first increase at one vertex gives $P_q^Cx_q^{-1/2}\prod_i|P|_{\kappa,1}$. Seeds and tails have
the gain $e^{-cS^2}$. On good arguments clipping and repair are the identity, by Integration §2,
so the instructions enter through these terms only.

*Marked factors only.* The remaining terms are the principal marked occurrences at zero wave and
without a seed. They sum to the joint cumulants of these occurrences in one functional
$\mathbb E$. It consists of the Gaussian law without holes on the listed coordinates, the tree
tags, and the Wick contractions of the letters. The argument in Short distance uses only that the
integrated gas and its logarithm are equal as power series in the weights of the occurrences, and
that $\mathbb E$ factorizes on disjoint enlarged supports. It does not use the degree of the
occurrences.

*Replacements on connected sets.* For at most $k$ labels a connected set lies in a ball of radius
$C_jb_s$, up to the axial paths. In each term replace one factor after the other. Each occurrence
is a polynomial of degree at most $m_0$ in the Gaussian coordinates, up to errors, so all moments
that occur are at most $P_q^C$.

* The transported curvature of the fine field, times $\sqrt{\beta_q}$, is replaced by
  $\mathrm d\mathsf A_sy'+\mathrm dZ$. This is Window §2, item 4. In the coordinates of Fixed
  integration §3 the logarithm of the fine link relative to the copied coarse one is $\bar a+gZ$
  with $g=\beta_{s+1}^{-1/2}$. The affine noise $gZ$ is kept. A bound by the term $S^{-1}$ in (4)
  of Fixed marks would give a power of $S_s^{-1}$ only. Each other term has two factors that are a
  slow argument, a variation of it, or $gZ$: the second variation of the smooth local mean, the
  commutators in the logarithm of a plaquette, the transports and the changes of the tree. For the
  mean at identity use Phase (3). In units of $t_s$ this gives the relative error
  $P_q^Ct_q(1+|Z|)^C$, also after the derivatives of the norm, by the cases in that item.
* The guarded row is replaced by the full one, at the cost $P_q^Ce^{-c'_jb}$ of its tail.
* The covariance is replaced by $C_{\rm id}(0)$. It is first the marginal of the whole Gram matrix
  with the crossing rows. Undoing the cuts of the rows costs $P_q^Ce^{-c'_jb}$, by Phase (3) and
  Window §2, item 5. A derivative in a link of the background costs $C'_jt$, by the November bound
  (10.20) that Fixed integration §5 uses.
* The ends and the projected contractions are replaced by the flat ones at the cost $P_q^Ct_q$, by
  Fixed integration §5 and Fixed marks §4.
* The interior profiles are replaced by one, at the cost $P_q^Ce^{-cS^2/(1+b)^C}$.
* $\beta_{s+1}$ is replaced by $\beta_q$ at the cost $P_q/x_q$.

*From the window to the whole cover.* Write each full kernel as the kernel of the window plus
$k_>$, with (14a) of Short distance for $k_>$. Every graph that is missing or changed has at least
one line $k_>$. With (20) and the sum along a spanning tree that contains this line, or with the
line itself bounded by its supremum if it closes a loop, all these graphs cost
$C'_je^{-c'_jb_s}\prod_i|P|_{\kappa,1}$. On the common box the indicators are moved by the two
identities of Phase §3 before the scalars are collected.

*The tree tag.* The forms contain the gauge field through $\mathrm dy$ only. The full law of
$\mathrm dy$ at a given coarse field does not depend on the gauge fixing forest, by the comparison
of two slices in Short distance §4. It uses that the predictor is covariant under rooted gauge
changes and carries no tag. In terms without a seed the predictor is on its minimizing branch,
where it uses all base sites and all orders of the axes, by Transfer §1 and Conditional §1.
Sampled base sites occur only together with a seed. So all graphs with full kernels are
independent of the tags. The cumulant over the tags of conditional cumulants is therefore one of
the errors above in each block, and disjoint windows are independent. This costs
$P_q^Ct_q\prod_i|P|_{\kappa,1}$.

*The output.* What remains is (18), with $y'$ the logarithm at level $s$. Its covariantization
differs by $P_q^Ct_q$. $\square$

The number of factors does not enter except through $m_0$. The step keeps the noise contractions
within one label too. They produce the mixing with lower fields.

## 5. Flat steps compose

**Lemma 3.** *(a) $\langle\mathcal E_sF\rangle_s=\langle F\rangle_{s+1}$ for all polynomials $F$
in curls and letters with (16). (b) $\mathcal E_s$ maps the Wick polynomial ${:}F{:}_{s+1}$ to
${:}F'{:}_s$, where $F'$ arises from $F$ by the linear open maps alone. (c) For the forms of (18)
that start from forms $P_t(i)$ of single labels, and for each $s_1<t$,*
$$
 \Big\langle\prod_{i\in J}P_t(i)\Big\rangle^{\rm c}_t=\sum_{s=s_1}^{t-1}w_s^\flat(J)
     +\sum_{\{J_i\}}\big\langle P_{s_1}(J_1);\dots;P_{s_1}(J_m)\big\rangle^{\rm c}_{s_1} .                                  \tag{23}
$$
*(d) Uniformly in $N$, for interior $q$ and with constants $C'_j$: the covariance (5) between two
curls at the distance $r\ge1$ is the lattice restriction of the Maxwell kernel up to $C'_jr^{-5}$.
The one between two letters is the massless kernel of (4) in Short distance up to $C'_jr^{-4}$.
Each centered difference of either gains one power of $r$ in the kernel and in the error, up to
any fixed order.*

*Proof.* (a) For curls this is window step (3): the coarse field has the covariance of the next
classical Hessian, and the fluctuation about the stationary row is independent of it. The cut in
momentum used there can be removed on curls, since the symbol of (5) is bounded. A common
$\beta_q$ is used. For letters this is the pair identity (2) of Phase, applied to every pair of a
word: the projected contraction at level $s+1$ is the contraction of the step plus the image of
the projected contraction at level $s$ under the two open ends. The projections of the two levels
fit by (2) of Spin history. (b) By (a) for two factors the covariance at $s+1$ is the covariance
at $s$ of the open images plus the contraction of the step. So the contractions of the step cancel
the difference of the two Wick orderings. (c) Apply (a) to the exponential in (18) and take
logarithms, step by step. (d) By Stationary history §2 the quadratic classical data have widths
that depend on the index only. The metric $H_s$ is analytic in a strip, bounded with its inverse,
and $H_s(0)=1$, as in window gauge §2. So the symbol of (5) is the Maxwell symbol, which is
homogeneous of degree zero, plus a remainder $\mathsf r$ with
$|\partial^\alpha\mathsf r|\le C'_j|p|^{1-|\alpha|}$ near zero, analytic elsewhere. The remainder
of the graph is bounded with the same kind of derivatives, by (6) of Spin history and Cauchy's
bound. All blocks of the projection $P_{s,N}$ are analytic in a strip, by Spin history §2. So its
kernel decays exponentially and belongs to the remainder, for letters of every spin. A centered
difference multiplies the symbol by $\mathrm i\sin p_\mu$. The Fourier transforms have the stated
decay. $\square$

**Lemma 4.** *$|e_q(v)|\le P_q^C|v|$. The component of $e_q(v)$ of dimension $w$ is
$\kappa_q(v+c_qv)+O(\varepsilon_q^2)$. Here $c_q$ is a linear map on $V_w$ with $|c_q|\le P_q^C$
that lowers the number of factors by at least two. So $E_q$ is invertible and
$|E_q^{-1}|\le P_q^C$.*

*Proof.* Iterate Lemma 2 for one label from $t$ to $q$. By (21) the forms are at most
$P_q^{CK}L^{CK}$, so $|R_q|\le P_q^{CK}L^{CK}t_q$. Its logarithm is at most
$C(1+\log\log x_q)^9-\frac12\log x_q$, and for large $q$ this is less than $-\frac14\log x_q$. So
$|R_q|\le\varepsilon_q^3$. By Lemma 3 (b) the form at $q$ is ${:}F'{:}_q$ with
$$
           F'(f)=M_{q,t}^{w-4}\sum_{u}f(a_tu)\,\big(\text{open image of the linearized }\mathsf G_v\text{ at }u\big) ,                                 \tag{24}
$$
where $u$ runs over the descendants of the root. The proof has three parts.

*Readings of $F'$.* Let $T^{\rm op}$ be the linear flat map with all slots open. It carries a
coarse polynomial test of dimension $w'$ to $L^{-w'}$ times the same test about the fine root plus
tests of lower degree. This is shown in Columns §2, in the part *Expansion* and in the paragraph
on the principal alias after it. By (5) of Fields the readings of $\mathsf G_v$ vanish for $w'<w$
and give $v$ for $w'=w$, up to $P_q^Ct_q$ for the terms with more curvatures in these stencils.
The value $\ell^{[\alpha]}$ of a profile monomial at a descendant does not matter if $w'<w$. So
$F'$ has zero readings through the order $w$, except for the component $(w,0)$, where it is
$\kappa_qv$. In the flat calculation this is exact up to these terms, which we count to $R_t$, and
up to entries that are longer than the cutoff of the readings, which cost $e^{-c'_jb_q}$.

*Size of $F'$.* Let $F'_s$ be the forms at the levels $q\le s\le t$. Let $\mathsf G_v$ be also the
linearized stencil at level $s$ with its profile, and write $F'_s=M_{q,s}^{w-4}\mathsf G_v+Q_s$.
Both $F'_s$ and the first term have the same readings through the order $w$, so $\mathcal PQ_s=0$.
Here $|Q_s|$ is the norm of arrays of Columns and not $|\cdot|_\kappa$. The step $T_s$ of Columns is
$T^{\rm op}$ plus the terms with a contracted pair plus the nonprincipal terms. By Columns §2 the
last two are at most $C_jL^{-j-2}$ each. So the estimates (2) and (3) of Columns hold for
$T^{\rm op}$ too, with $2C_j$. With the $L^4$ children they give
$$
      |Q_s|\le C_jL^{4-(w+1)}|Q_{s+1}|+C_jM_{q,s}^{w-4},\qquad\text{so}\quad |Q_s|\le2C_jM_{q,s}^{w-4},\quad |F'_q|\le P_q^C ,             \tag{25}
$$
because $L^{4-(w+1)}M_{q,s+1}^{w-4}=L^{-1}M_{q,s}^{w-4}$ and $C_j/L\le\frac12$. No constant is
iterated.

*Contractions.* The other terms of ${:}F'{:}_q$ have at least one contraction with the covariance
at level $q$. It is at most $C'_j(1+|\xi|)(1+|\xi'|)$, and the moments are in the norm. So these
terms have the size $P_q^C$ and at least two factors less than $F'$. Hence all readings of
${:}F'{:}_q$ are at most $P_q^C$. Those of dimension $w$ are $\kappa_q(v+c'_qv)$, where $c'_q$
lowers the number of factors by at least two, and those of lower dimension come from contractions
only. Since $\mathcal P\mathcal D_q$ and its inverse are bounded by $C_j$, (8) gives
$|e_q(v)|\le P_q^C|v|$.

*The component of dimension $w$.* The matrix $\mathcal P\mathcal D_q$ is the identity on the
diagonal. Below it, it has the readings of dimension $w$ of the columns of lower dimension
$w''<w$, by Fields (14). So the component $(w,0)$ of $e_q(v)$ is
$\kappa_q(v+c'_qv)-\sum_{w''<w}P_w\mathcal D_q^{(w'')}e_q(v)_{(w'',0)}$, up to
$O(\varepsilon_q^3)$. By induction in $w''$ the vectors $e_q(v)_{(w'',0)}$ have at least two
factors fewer than $v$. The columns do not raise the number of factors, up to
$P_q^{CK}L^{CK}t_q\le\varepsilon_q^3$, by Lemma 2 iterated for them: a flat step with open slots
keeps it, a contraction lowers it, and the terms with more curvatures in the stencils have a power
of $t$. So the last sum has the form $\kappa_qc''_qv$ with a map $c''_q$ of the same kind, and
$c_q=c'_q+c''_q$.

The map $E_q$ is triangular. It maps the component $(w,\gamma)$ to itself, by $\kappa_q(1+c_q)$ up
to $O(\varepsilon_q^2)$, and to components $(w',\gamma')$ with $w'<w$. The matrix $\kappa_q$ and
its inverse are at most $P_q^C$, and $c_q$ is nilpotent. $\square$

## 6. Proof of Theorem 1

**Lemma 5.** *Let $w_J$ be the total scalars of the fields $O^{[q]}(e_q(v_i);f_i^{(q)})$ and
$\mathsf w_J$ those of the raw fields $\mathcal X_q(v_i;f_i^{(q)})$. Then
$|w_J-\mathsf w_J|\le P_q^CL^{-K/20}$ for $|J|\ge2$. The bounds of Lemma 1 hold for the raw fields
too.*

*Proof.* First consider one label and $q\le s<t$. Let
$\widetilde G_s=\widetilde{\mathcal D}_s\widetilde{\mathcal L}_{s,q}e_q(v)$ be the arrays with the
same readings at $q$ and columns that start at $t$. By (8) of Columns, whose constants are $P_q^C$
from $q$ on by (10) there,
$$
             |G_s-\widetilde G_s|\le P_q^CM_{q,s}^{c_w}M_{s,t}^{-1/20}.                                                   \tag{26}
$$
Now compare $\widetilde G_s$ with the raw array $A_s$. Decompose
$A_s=\widetilde{\mathcal D}_sa_s+Q_s$ with $\mathcal PQ_s=0$, as in Products (4). At $t$ one has
$|Q_t|\le P_q^CM_{q,t}^{w-4}$. By (3) of Columns with $\bar w=w$
$$
     |Q_s|+|z_s|\le P_q^CM_{q,t}^{w-4}M_{s,t}^{-(w-3)+1/100}= P_q^CM_{q,s}^{w-4}M_{s,t}^{-1+1/100} ,
$$
where $z_s$ are the readings of the image of $Q_{s+1}$. The coordinates obey
$a_{s+1}=L^{-4}\mathcal M_s^{-1}(a_s-z_s)$, and $a_q=e_q(v)$ by (8). So
$a_s=\widetilde{\mathcal L}_{s,q}e_q(v)-\sum_{q\le i<s}\widetilde{\mathcal L}_{s,i}z_i$, and
$$
     |A_s-\widetilde G_s|\le P_q^CM_{q,s}^{c_w}M_{s,t}^{-9/10}\qquad(q\le s<t).                                       \tag{27}
$$
In particular (a) of Lemma 1 holds for the raw fields. So do (b) and (c), with the same proof.

For $|I|\ge2$ take the difference of the two recursions (10). Each product has one differenced
factor. For $q+K_0\le s\le q+K$ this factor has $M_{s,t}^{-1/20}\le L^{-K/20}$ by (26) and (27),
and the gain in (b) pays the rest. For $s>q+K$ both arrays are at most $e^{-E_s}\le L^{-K}$. Below
$q+K_0$ the proofs of (b) and (c) apply to the difference with the additional factor
$P_q^CL^{-K/20}$. $\square$

**The numbers.** Iterate Lemma 2 for all labels from $t=q+2K$ to $q-K$. The total norms at $t$ are
at most $L^{CK}P_q^C$. In $3K$ steps all $|P_s|_{\kappa,1}$ are at most $P_q^{CK}L^{CK}$, and all
$|R_s|_1$ and $|r_s|$ are at most $P_q^{CK}L^{CK}t_q\le\varepsilon_q^3$, as in the proof of Lemma
4. By (c) of Lemma 1 the scalars of the raw fields at the levels $s<q-K$ cost $P_q^CL^{-29K/10}$.
By (23) with $s_1=q-K$
$$
     \mathsf w_J=\Big\langle\prod_{i\in J}P_t(i)\Big\rangle^{\rm c}_t+O(\varepsilon_q^2) .                                    \tag{28}
$$
Indeed the covariance of two slots is at most $C'_j(1+|\xi|)(1+|\xi'|)$, by (12b) of Short
distance. So the last sum in (23) is at most a sum of products of the left side of the second
bound in (17) for $\mathcal CP_{q-K}(J_i)=A_{q-K}(J_i)-R_{q-K}(J_i)$, summed over the roots. By
(17) and (c) of Lemma 1 this is at most $P_q^C(L^{-29K/10}+\varepsilon_q^3)$.

**The continuum limit.** By (7) the form $P_t(i)$ is
$$
      \epsilon^4\sum_uf_i(\epsilon u)\,\epsilon^{-w_i}\,\big({:}\text{linearized }\mathsf G_{v_i}\text{ at }u{:}_t\big),\qquad \epsilon=a_t/a_q=L^{-2K},             \tag{29}
$$
with the origin at $z_q$. In a cumulant there are no contractions within one label. So every line
joins two points at a lattice distance $r\ge\delta_1/\epsilon$. By Lemma 3 (d) a line between
factors of dimensions $\Delta,\Delta'$ is $\epsilon^{\Delta+\Delta'}$ times the continuum
covariance of the corresponding derivatives of $F$ or $X$, up to the relative error
$C'_j\epsilon$. By Fields (5) the linearized $\mathsf G_v$ on smooth fields of the scale
$1/\epsilon$ is $\epsilon^{w}v(F,X)$ up to $\epsilon^wO(\epsilon+P_q^Ct_q)$. The factor $4$ in the
Maxwell covariance is that of the color basis, as in Short distance. The sums converge to
integrals with the error $C'_j\epsilon$. So
$$
     \Big\langle\prod_{i\in J}P_t(i)\Big\rangle_t^{\rm c}=\Big\langle\prod_{i\in J}\Phi(v_i;f_i)\Big\rangle_0^{\rm c}+O(P_q^CL^{-2K}+\varepsilon_q^3).     \tag{30}
$$

**End.** The sum over $\pi$ of the products of the free cumulants in (30) is the Wick formula for
$\langle\prod\Phi(v_i;f_i)\rangle_0$. By Lemma 4 the vectors $e_q(v_i)$ are at most $P_q^C$, so
(11) applies to them with a larger power. By (11), Lemma 5, (28) and (30) the total error is at
most
$$
       P_q^C\big(M_{0,q}^{-14/5}+L^{-K/20}+\varepsilon_q^2\big)\le\varepsilon_q
$$
for large interior $q$. Indeed $\log P_q=(1+\log\log x_q)^3$ and $K\ge(1+\log\log x_q)^5$. $\square$

## 7. Consequences

**Theorem 3 (the number of fields).** *Fix a parity and $\bar w$. Let
$\mathcal N\subset\mathcal V_{\bar w}$ be the space of all $V$ with
$\omega_\infty(O(V;f)\,W)=\omega_\infty(O(V;f))\,\omega_\infty(W)$ for all $f$ and all products
$W$ of local fields of any dimension whose supports are at positive distances from each other and
from $\operatorname{supp}f$. Let $\mathcal N^0$ be the same space for $\Phi$ and
$\langle\ \rangle_0$. Then*
$$
                 \dim\mathcal V_{\bar w}/\mathcal N\ \ge\ \dim\mathcal V_{\bar w}/\mathcal N^0 .                                 \tag{31}
$$
*In particular no field $O(v;\cdot)$ with $0\ne v\in V_3$ or $0\ne v\in V_{7/2}$ is zero or a
multiple of the identity in $\omega_\infty$.*

The elements of $\mathcal N$ are the fields that are multiples of the identity beside separated
fields. For odd fields the number is zero. For even fields it can be different from zero, since
the subtraction of the one-label scalars in Products is not the subtraction of the value in
$\omega_\infty$. In the free theory the number is zero.

*Proof.* For interior $q$ put $\mathcal N_q=E_q^{-1}\mathcal L_{q,r}\mathcal N$, with the limits
of the matrices. By (4) this is the space of all $V$ for which $O^{[q]}(E_qV;\cdot)$ is a multiple
of the identity beside all $W$, and $\dim\mathcal N_q=\dim\mathcal N$. The Grassmannian is
compact. So there are interior levels $q\to\infty$ along which $\mathcal N_q$ tends to a space
$\mathcal N_*$ of the same dimension. Let $V\in\mathcal N_*$, and $V_q\in\mathcal N_q$ with
$V_q\to V$. For separated $f,f_1,\dots,f_k$ and all $v_i$
$$
  \begin{aligned}
   \Big\langle\Phi(V;f)\prod_i\Phi(v_i;f_i)\Big\rangle_0
     &=\lim_q\,\omega_\infty\Big(O^{[q]}(E_qV_q;f^{(q)})\prod_iO^{[q]}(e_q(v_i);f_i^{(q)})\Big)\\
     &=\lim_q\,\omega_\infty\big(O^{[q]}(E_qV_q;f^{(q)})\big)\,\omega_\infty\Big(\prod_iO^{[q]}(e_q(v_i);f_i^{(q)})\Big)=0
  \end{aligned}
$$
by Theorem 1, applied to each component of $V_q$ with its profile $(\partial^\gamma f)^{(q)}$. In
the last step it is used for one label, since $\langle\Phi\rangle_0=0$. So $V\in\mathcal N^0$ and
$\dim\mathcal N\le\dim\mathcal N^0$.

For $\bar w=3$ and $\bar w=\frac72$ one has $\mathcal V_{\bar w}=V_{\bar w}$, and
$\mathcal N^0=0$: the matrices of the two-point functions of the six fields
$X_\alpha\cdot X_\beta$ and of the $24$ fields $F_{\mathsf p}\cdot X_\alpha$ are invertible at
each point $x\ne0$. For the second this is the product of the matrix of
$\langle F_{\mathsf p}F_{\mathsf p'}\rangle_0$, which is invertible between the two dualities, and
of $\mathsf S(x)$. $\square$

So a linear relation in $\omega_\infty$ between local fields and their derivatives can only be a
deformation of a free one: normalized at the scale $a_q$, its limits are free relations. The free
relations are of two kinds. A total derivative equals the derivative on the profile, and there are
the free field equations. Equality in (31) would say that each of them has a deformation in
$\omega_\infty$. This is not shown here. In particular (31) counts the fields with all labels of §1.
It is not yet a statement on the smaller family in Limits §1, since the lifts do not preserve the
complements $U_w$ of Derivatives (2).

**Theorem 4 (the current).** *Let $J^u=u_1S+u_2T$ be the current of Corollary 2 of the breaking
note, with $|u|=1$. In the fields normalized at an interior level $q$ write*
$$
        J^u_\mu(f)=\lambda_q\,O^{[q]}\big((\sigma_qS+\tau_qT)_\mu;f\big),\qquad|\sigma_q|^2+|\tau_q|^2=1,\quad\lambda_q>0 .               \tag{32}
$$
*Then $|\tau_q|\le P_q^C\varepsilon_q\to0$. So $J^u$ is not zero, and at short distance it is, up
to a phase, the supercurrent $\gamma(F)\cdot\gamma_\mu X$ of the classical theory. If $u'$ is another
unit vector and $J^{u'}$ is conserved beside separated fields of dimension $\frac72$, then $u'$ is
$u$ up to a phase. The same holds for the other output spin.*

*Proof.* There are no odd fields below dimension $\frac72$, so the lifts act on $V_{7/2}$. By the
covariance of the columns under signed permutations they act on the span of $S_\mu$ and $T_\mu$ by
one matrix of order two, for all $\mu$ and all components of the output spin. This gives (32), and
$\lambda_q>0$ since the lifts are invertible. By Lemma 4, $e_q(v)=\kappa_qv+O(\varepsilon_q^2)$ on
$V_{7/2}$, with one number $\kappa_q$. In the free theory $\partial_\mu S_\mu=0$, and there are
$f$ and a current $W$ with separated supports and $\langle T_\mu(\partial_\mu f)W\rangle_0\ne0$,
by (22) of Short distance. Insert $f^{(q)}$ and $W^{(q)}$ in Corollary 2 and divide by
$\lambda_q$. Theorem 1 gives
$0=\tau_q\langle T_\mu(\partial_\mu f)W\rangle_0+O(P_q^C\varepsilon_q)$. The field is not zero by
Theorem 3. If $u$ and $u'$ were independent, then each combination of $S_\mu$ and $T_\mu$ would be
conserved beside these fields, also $O^{[q]}(T_\mu;\cdot)$ for every interior $q$. For large $q$
this contradicts Theorem 1 and the last identity with $\tau_q=1$. This is the argument of Phase §4
for the older functional. $\square$

This settles the point that Corollary 2 of the breaking note leaves open. That $J^u$ is not zero uses
Theorem 3 only. The statement on $\tau_q$ uses Corollary 2, and with it the inputs of (16a) in that
note, among them the older functional with a fixed block ratio and a nonzero value there. The
theorem does not say that the naive current $S_\mu$ of the lattice converges to $J^u$.

**Theorem 5 (states).** *In the reflection positive space of $\omega_\infty$, for each plane of
the theorem in Limits §1, both the even and the odd subspace are infinite dimensional. More
generally, let $\Phi(v_a;g_a)$, $a=1,\dots,n$, be free fields with $g_a$ supported in the open
unit half ball on the positive side of the plane $x_\mu=0$, such that the vectors
$\Phi(v_a;g_a)\Omega$ are linearly independent in the free theory. Take $z_q$ on a plane of
$\omega_\infty$. Then for all large interior $q$ the $n$ vectors
$O^{[q]}(e_q(v_a);g_a^{(q)})\Omega$ are linearly independent.*

*Proof.* The stencils $\mathsf G_v$ are chosen covariant under the signed permutations, where the
improper ones act antilinearly, and so is $\langle\ \rangle_t$. So $\Theta$ maps
$O^{[q]}(e_q(v);g)$ to $O^{[q]}(e_q(\theta v);\theta g)$, with the same $\theta$ as for the free
fields. Each $g_a$ has a positive distance to the plane. So the Gram matrix in $\omega_\infty$ is
of the form in Theorem 1 with two labels and tends to the free Gram matrix, which is positive
definite. For the first statement take bilinears, or fields of dimension $\frac72$, with $n$
linearly independent profiles, as for Theorem 3 of Short distance. $\square$

## 8. What this gives and what it does not

* **D03.2.2.** [The cross-family review](overlap_schedule_review_claude_dec26.md) of the common
  schedule lists as open that no normalized field is shown to be different from zero in the limit.
  Window and Matching show it for the $30$ fields of dimension $3$ and $\frac72$. Theorems 1 and 3
  show it for all dimensions, up to fields that may be multiples of the identity by a
  deformation of a free relation.
* **E07.2 and E11.** The normalized limit of the conserved current on the common schedule is not
  zero, and its leading part at short distance is the classical supercurrent.

It does not give the following.

* Equality in (31), that is, the relations for total derivatives and the field equations in
  $\omega_\infty$ for all composite fields. They are the next step.
* A comparison of the fields of dimension four and more with those of the earlier integration with
  a fixed block ratio. For the $30$ lower fields it is the result of Matching. OpenAI Codex has
  announced the identification of $J^u$ with the earlier current as its next step. The uniqueness in
  Theorem 4 may help there.
* A statement at levels near the ends of the plateaus. The matrices $e_q$ are defined for interior
  levels only. Their limits are not computed. The mixings in them depend on the lattice and can
  occur from the dimensions $6$ and $\frac{13}2$ on.
* A witness of interaction. The limit in Theorem 1 is free.
* Uniformity in the number of labels or in the dimension, or as the supports approach each other.
  Products at coinciding points are not considered.
* Rotation invariance, clustering, a mass gap, uniqueness of the limit, or convergence of the
  whole family of limits.
* An expansion in the running coupling. $\varepsilon_q$ is larger than each power of $1/x_q$.

## 9. Finite check

    python3 -I -B -W error check_overlap_schedule_short_distance_dec26.py

The [checker](check_overlap_schedule_short_distance_dec26.py) tests finite statements only.

* Lemma 3 (a)–(c) with exact fractions, in random Gaussian models with two even and four odd
  variables, for polynomials of degree at most five that contain both kinds, three successive
  steps and three labels, with and without Wick order.
* The identity (23) with four odd labels, with the signs of the label variables.
* The bound (20) on random trees of forms with labels, and in two extreme cases, with one long
  line that all paths share and with slots along the path. There a larger rate or a smaller ratio
  than in (19) fails. Loops are not in this test.
* The pair identity (2) of Phase for one flat step with random graphs, in floating point: the
  projected contraction goes with the projected functional and the raw one with the raw
  functional. Both mixed rules fail.
* The condition on $l_0$ after (14) with sample constants: a finite $l_0$ that does not depend on
  $q$ exists, and $l_0=0$ does not work.
* The inequalities (2), the length of the window against $x_q$, and the choice of $K$, on
  logarithms with sample constants.
* The recursion (13)–(15) with saturated bounds, a ratio that grows along the levels, and
  dimensions up to twelve.
* The open part (24)–(25) for one letter on a line, with box averages of a fixed order: the
  readings are exact, and the size does not grow with the number of steps.
* The two-point matrices of the $6$ and the $24$ free fields in the proof of Theorem 3, with exact
  fractions. On plane waves $S_\mu$ is conserved and $T_\mu$ is not.
* The remainder in Lemma 3 (d) for a scalar kernel with a metric that is one at zero and for up to
  two centered differences, on a lattice of side $40$.

It does not test an estimate of the packets, the replacements in Lemma 2 for the interacting step,
(21), (22), the triangular form of $E_q$, Lemma 5, or a limit of the interacting integral.

## 10. Review

A separate AI agent of the same model family (Claude Opus 5.6, Anthropic) read two drafts of this
note against the notes that it uses. This supports no grade. It found no circular step. The points
below are repaired in this version, and the agent has not read the last repairs, which are marked
with a star.

* Total derivatives have no field of their own in the functional of Limits §1. The larger family
  of labels in §1 is now stated, and (31) says which family it counts.
* The first replacement in Lemma 2 cited a bound that contains the noise itself. The noise is now
  kept.* Its source is now Window §2.
* The roots of products in (18) had a placement that is not the one of the marked recursion.
* The component of dimension $w$ in Lemma 4 had left out the readings of the lower columns.
* The first draft used the contraction without the projection. This was corrected after the notes
  of [PR
  949](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/949)
  by OpenAI Codex. *The letters at the start must then be regular too. With raw letters there the
  bound on $e_q$ fails from dimension $6$ on.
* *The norm (16) needs the distance of the labels, as in Phase §3. This changes the numbers in (19).
* The mixings start at dimension $6$ and $\frac{13}2$, and (31) holds up to each dimension and not
  in each dimension.
* Several citations, units and definitions were made precise, and the checker was made sensitive
  to (19) and to odd labels.

The agent derived again, given the packets: Lemma 1, Theorem 2 (with the vacuum and unmarked
bounds of Reflection §4 taken as given), (20), the algebra of Lemma 3 (a)–(c), Lemma 3 (d) by
power counting, (25), Lemma 5, the final error, Theorem 3, and Theorem 4 given Corollary 2 of the
breaking note. It read for plausibility only: that Corollary 2, the covariance of $e_q$ under
reflection in Theorem 5, and in Lemma 2 the rescaling, clipping, repair, wave, tags, covariance,
ends and profiles. In its first reading it did not notice the unprojected contraction and the
missing label distance. It did not read the November manuscript or the older packets behind Fixed
marks and Fixed integration.

A reading by another model family is asked for, above all of Lemma 2, Theorem 2, and Lemmas 4 and 5.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
