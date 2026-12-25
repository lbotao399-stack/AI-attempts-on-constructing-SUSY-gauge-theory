# Separated products at short distance, and the leading part of the conserved current

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D11, E07.2, E09 and E11.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 25 December 2026 UTC.
Input main **a105290b**. Use
[the step note](overlap_composite_step_dec25.md),
blob **00e1f47fca40616f1b903db9a731aa1e24dd7e00**,
[the products note](overlap_composite_products_dec25.md),
blob **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**,
[the supercurrent note](overlap_supercurrent_separated_dec25.md),
blob **c7243f773b7215c5e43a3654569860108ad099b8**,
[the volume note](overlap_antiperiodic_volume_dec25.md),
blob **d0b834d5678f515f8feec873a7cf4d8c76e14f85**,
[components (1)–(4)](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**,
[local (1)–(3)](overlap_division_local_dec24.md),
blob **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**,
[linear (1)–(4)](overlap_division_linear_dec24.md),
blob **46cb5a1bb46922831f48fca12c52cc5c390f9c41**,
[connected (1)–(3)](overlap_division_connected_dec24.md),
blob **410a60374454c009fc491f795d845805283f7f17**,
[powers (1)–(2)](overlap_charged_powers_dec25.md),
blob **0becea78f48aaa7516c8513f9be4e1d338b00cfa**,
[matching (1)–(3)](overlap_division_matching_dec25.md),
blob **061511da4e56bdaf8803377ff2c4d9539ff4e5ce**,
[bands (2)–(5)](overlap_occupied_bands_dec24.md),
blob **f7332454fb005e30cec2a97a8cb97eaced2631b5**,
[ends (1)–(8)](overlap_occupied_ends_dec24.md),
blob **3c27ff60b3809220492baf75556549295d15ff1b**,
[insertions §§1–2](overlap_division_insertions_dec24.md),
blob **580320f6fd4bbbce6466c0472710532b7ed59b82**,
[inverse (1)–(2)](overlap_division_inverse_dec24.md),
blob **f12ef0115a40495304f9fa842698258455c299b8**,
[inherited §2](overlap_occupied_inherited_dec24.md),
blob **69098102f891afa35f8f070a4ebdbe44ab4218f6**,
[stationary §2](overlap_occupied_stationary_dec24.md),
blob **be6db9289afcec35ad04616a858153b785a437dd**,
[mixed §§2–3](overlap_occupied_mixed_dec24.md),
blob **0acf56e684731b3bb5b6cabfb00e02c4c1bd8326**,
[window step §1](overlap_window_step_dec25.md),
blob **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**,
[window gauge §§1–2](overlap_window_gauge_dec25.md),
blob **25bba83cdbfe256887b59afe61ea52c6561beb53**, and
[trajectory (4)–(5)](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**.

The packets construct a four-space functional $\omega_\infty$ with bilinears, currents and
fields of dimension four. They do not show that it is different from zero on connected
products. The supercurrent note finds a conserved combination of two currents, and does not
say which one it is, or that it is not zero. This note compares the functional at short
distance with free fields. Take a fixed number of the listed fields, smeared at the scale
$a_q$ on separated supports and normalized at that scale. Their products tend, as
$q\to\infty$, to those of three Maxwell fields and one free adjoint Majorana field. The
distance to the limit is estimated.

Two consequences do not need any further input. The state space is infinite dimensional in
both parities. And the conserved current, normalized at the scale
$a_q$, tends up to a phase to the supercurrent $\gamma(F)\cdot\gamma_\mu\lambda$ of the classical
theory. It has a nonzero contact on a bilinear.

The result is conditional on the packets cited and on their November inputs. Spin is
antiperiodic on all four axes, and the limits are taken on a subsequence. No grade is
changed here.

## 1. Fields normalized at a small scale

**Labels.** Fix $k$ labels $i$ of the three kinds of the products note, with dimension
$w_i=3,\frac72,4$, vectors $|v_i|\le1$ in $V_{w_i}$, and profiles $f_i\in C_c^5$ of norm at most
one, supported in $|x|\le1$. The supports have mutual distance at least $2\delta_1>0$. Let $n_F$
be the total number of curvatures and $n_\lambda$ the total number of letters in the stencils. For
a level $q$ and any point $z_q$ put
$$
        f^{(q)}(x)=f\big((x-z_q)/a_q\big),\qquad a_q=a_0L^{-q}.
$$

**The scale.** Let $x_s=x+s\ell$, $b_s=b(x_s)$, $S_s=S_{x_s}$ and $t_s=\tau(x_s)=x_s^{-1/2}S_s$ be
as in components §1. We write $p_q$ for a number $C(1+b_q+S_q)^C$. Its constants can increase
finitely often, and depend on $k$, $\delta_1$ and the constants $L,h,x$ of the packets, never on
$q$, the depth $N$ or the period $d$. So
$$
   \log p_q\le C(1+\log\log x_q)^2,\qquad t_q\le p_qx_q^{-1/2},\qquad
   b_s\le Cb_q(1+s-q)^2,\quad p_s\le C_\delta\,p_qL^{\delta(s-q)}\quad(s\ge q),  \tag{1}
$$
for each $\delta>0$, and $p_s\le p_q$ for $s<q$. For the last bound with $s\ge q$ use
$\log x_s\le\log x_q+\log(1+s-q)$ after a delay. Then $\log\log x_s$ exceeds $\log\log x_q$ by at
most $\log(1+\log(1+s-q)/\log x_q)$, and the difference of the squares is at most
$C+(\log(1+\log(1+s-q)))^2$.

**Definition.** Let $O_i^{[q]}(f)$ be the field whose array at level $q$ is $D_q^{(w),o}(f)v$,
with the columns of the step note. For $s>q$ its arrays are
$\mathcal D_s\mathcal L_{s,q}(0,v,0)(f)$, by (10)–(12) there, or the corresponding lift for
$w=3,\frac72$. For $s<q$ they are the images under $\mathcal T_s$. All its scalars are subtracted,
as in §3 of the products note. By (11) of the step note
$$
      O^{[q]}(v;f)=a_0^{-4}\,O\big(\mathcal L_{q,0}^{-1}(0,v,0);f\big),     \tag{2}
$$
where $O$ on the right is the renormalized field of the products note, together with bilinears
that have the profiles $f$ and $\rho_0\partial_\mu f$. For fixed $q$ the matrix
$\mathcal L_{q,0}^{-1}$ and its inverse are bounded uniformly in $N,d$. The same is true for the
actual coupling $\beta_q$ of trajectory (4). Pass **once** to a further subsequence of cutoffs and
periods on which they converge for all $q$. So $O^{[q]}$ is defined in the four-space functional
$\omega_\infty$. Put
$$
                 \widehat S_q=t_q\sqrt{\beta_q},\qquad
                      \sqrt{\tfrac12}\,S_q\le\widehat S_q\le\sqrt2\,S_q .      \tag{3}
$$

**The free fields.** Let $\langle\ \rangle_0$ be the Gaussian functional on $\mathbb R^4$ with
three Maxwell fields and one Majorana field in the adjoint color triplet:
$$
 \langle A^a_\mu(x)A^{a'}_\nu(y)\rangle_0=\frac{4\,\delta_{aa'}\delta_{\mu\nu}}{4\pi^2|x-y|^2},\qquad
 \langle X^a_\alpha(x)X^{a'}_\beta(y)\rangle_0=\delta_{aa'}\,\mathsf S_{\alpha\beta}(x-y).          \tag{4}
$$
Only the curvature $F=dA$ is used. The factor $4$ is the normalization of the color basis of
insertions §1. $\mathsf S$ is zero between equal chiralities. Between opposite ones it is the
kernel of the graph $-2\mathrm i\slashed p/p^2$ of bands (2)–(3), in the spin basis of the raw
slots. Let $\Phi_i(f)$ be the Wick ordered monomial
$\int f\,v_i\cdot(F\cdot X,\ X\cdot X,\ F\cdot F,\ X\cdot\partial X)$ of the kind of the label
$i$.

**Theorem 1.** *For each $u<1$ there is $C_u$ with*
$$
 \boxed{\displaystyle
 \Big|\widehat S_q^{\,n_F}h^{n_\lambda}\,\omega_\infty\Big(\prod_{i=1}^kO_i^{[q]}(f_i^{(q)})\Big)
     -\Big\langle\prod_{i=1}^k\Phi_i(f_i)\Big\rangle_0\Big|
        \le C_u\,e^{-(\log x_q)^u}\prod_i\|f_i\|_{C^5} }                      \tag{5}
$$
*for all $q$ and $z_q$. The constant depends on $k,\delta_1$ and the packets.*

Since $x_q=x+q\ell$ and $a_q=a_0L^{-q}$, the bound tends to zero slower than any power of the
running coupling. It is not a perturbative expansion.

The proof has four parts. Section 2 bounds the marked arrays from the scale $q$, in both
directions. Section 3 writes the product as a sum over partitions of the labels, with an error
uniform in the volume. Section 4 computes one step with the noise contractions kept, with an error
of order $t_q$. Section 5 sums the flat steps exactly.

## 2. Arrays on separated profiles

Evaluate all arrays on the profiles $f_i^{(q)}$. Since the supports are disjoint, the evaluated
arrays $A_s(I)$, $|I|\ge2$, satisfy the marked recursion with input zero at level $N$. No local
subtraction occurs, by item 2 of §4 of the products note. Let $|A_s(I)|$ be the supremum over
roots and $|A_s(I)|_1$ the **sum** over all roots, both with cover exponent two. Scalars $W_s(I)$
are included with their absolute sums. Fix $\delta=1/(20k)$.

**Lemma 1.** *There are $c_1>0$ and $K_0\le C(1+\log\log x_q)$ such that, uniformly in $N$ and
$d$,*

* *(a) $|A_s(\{i\})|\le p_qL^{\delta(s-q)}$ for $s\ge q$, and at most $CL^{4(s-q)}$ roots
  contribute;*
* *(b) for $|I|\ge2$ and $s\ge q$ one has $|A_s(I)|\le p_q$, and $|A_s(I)|\le e^{-E_s}$ if
  $s\ge q+K_0$, with $E_s=c_1L^{19(s-q)/20}/b_q$;*
* *(c) $|A_s(I)|_1+|W_s(I)|_1\le p_q\,L^{-\frac{29}{10}(q-s)}$ for $s<q$ and all $I$.*

*Proof.* (a) Replace $\rho_s=L^{-\nu s}$ of tests §1 by $\rho'_s=b_qa_qL^{-\nu(s-q)}$ for
$s\ge q$. By (1) the inequalities (1) of [tests](overlap_division_tests_dec24.md), blob
**91e6fc7d795a6984db065e1c4855a78dffcd575b**, hold with it, except the last one, which is not used
in the bounds of the columns. The proofs of tests, inverse and of Theorem 2 of the step note run
from level $N$ downwards. They use these inequalities, the ratio $L^{-\nu}$ and, in §3 of tests,
that $a_s/\rho_s\le CL^{-\nu}$. Here $a_s/\rho'_s=b_q^{-1}L^{-(1-\nu)(s-q)}$, and
$b_q\ge b_0\ge L$ after a delay in $x$, uniformly in $q$. The arrays do not depend on the choice
of $\rho$, since $P_3D^{(4)}(\ell_\mu)=0$ is homogeneous in $\ell_\mu$. So all bounds of the
columns and lifts hold. The norm (5) of the step note of $f^{(q)}$ is at most $b_q^5$. The lifts
cost $B_\delta L^{\delta(s-q)}$, and for $w=3,\frac72$ they decay.

(b) A nonzero entry has descendants in two supports at distance $2\delta_1a_q$. By tests §1 its
cover satisfies $1+n\ge c\,\delta_1a_q/(b_sa_s)\ge 4E_s$ if $c_1$ is small, by (1). The recursion
is
$$
  |A_s(I)|\le CL\,|A_{s+1}(I)|+\sum_{\{I_j\},\,m\ge2}p_s^{m-1}\prod_{j=1}^m|A_{s+1}(I_j)|,           \tag{6}
$$
by connected (2)–(3), as in (2) of the products note. If the output exponent is taken two units
larger, one gains $e^{-8E_s}$. Choose $K_0$ so that $E_s\ge C\log p_q+C(s-q)$ for $s\ge q+K_0$.
This holds with $K_0\le C(1+\log\log x_q)$ since $\log b_q$ and $\log\log p_q$ are of that order.
Then the second bound follows by induction in $|I|$ and downwards in $s$. The remaining $K_0$
steps cost $(CL)^{K_0}\le p_q$ and products with $p_s\le p_q$.

(c) Give the labels of $I$ and distinguish one of them. The count of local §2 with the
distinguished vertex bounds the total sum: the first line of linear (1) gives $C_AL^{-3}$ for one
occurrence, and a product costs $p_s^{m-1}|A(I_1)|_1\prod_{j\ge2}|A(I_j)|$, where a supremum is at
most the sum. There is no factor for the $L^4$ children, because the sum runs over all roots. At
$s=q$ all sums are at most $p_q$. With $C_AL^{-3}\le\frac12L^{-29/10}$
$$
   |A_s(I)|_1\le \tfrac12L^{-29/10}|A_{s+1}(I)|_1
          +\sum_{m\ge2}p_q\prod_j|A_{s+1}(I_j)|_1 ,
$$
and at least two factors $L^{-29(q-s-1)/10}$ in the last sum make the induction in $|I|$ and $s$
converge. The scalars have the same bound. $\square$

For $|I|\ge2$ let $w_I=\sum_{0\le s<N}W_s(I)$ be the total scalar. By the lemma $|w_I|\le p_q$. It
vanishes for odd $I$.

**Another start.** Let $q+4K_0\le t<N$. Start the same recursion at level $t$ with the regular
stencils (1) of the step note and of insertions §2 in place of the columns $D_t$, with tilded
columns and lifts below $t$, normalized by $\widetilde J_q=\widetilde D_q(f)v$. This is a
statement on arrays only. No measured word is born at $t$.

**Lemma 2.** *The bounds of Lemma 1 hold for the tilded arrays, and*
$|w_I-\widetilde w_I|\le p_qL^{-(t-q)/40}$ *for* $|I|\ge2$.

*Proof.* The stencils have the readings of the columns by Lemma 1 (c) of the step note. So the
induction for the columns starts there too. Put $\omega_s=L^{-(t-1-s)/20}$. By matching (1)–(3),
and by the proof of Theorem 2 of the products note for $w=4$, the one-label arrays differ by at
most $p_qL^{\delta(s-q)}\omega_s$. In (6) for the difference each product has one differenced
factor. For $q+K_0\le s\le q+(t-q)/2$ the forcing has this factor and the gain of (b). Above, both
arrays are at most $e^{-E_s}$, which is less than $L^{-(t-q)}$. Below $q+K_0$ the proofs of (b)
and (c) apply to the difference, with the additional factor
$p_q\,\omega_{q+K_0}\le p_qL^{-(t-q)/40}$. $\square$

## 3. Partitions, with an error uniform in the volume

**Theorem 2.** *For all selected periods $d\ge3$, and for $\omega_\infty$ with limits of the $w_J$
on a further subsequence,*
$$
 \boxed{\displaystyle
 \Big|\omega_d\Big(\prod_{i=1}^kO_i^{[q]}(f_i^{(q)})\Big)
     -\sum_{\pi}\epsilon_\pi\prod_{J\in\pi}w_J\Big|\le p_q\,a_q^{14/5}.}           \tag{7}
$$
*The sum is over partitions $\pi$ of the labels into sets with at least two elements, and
$\epsilon_\pi$ is the sign of the reordering of odd labels.*

*Proof.* Let $\eta_i$ be the label variables and $\mathcal W(A)$ the coefficient of
$\prod_{i\in A}\eta_i$ in $\exp(\sum_i\eta_iO_i-\sum_{|J|\ge2}w_J\eta_J)$. By multiplication with
$\exp(\sum w_J\eta_J)$ the product of the $O_i$ is
$\sum_A\pm\mathcal W(A)\sum_{\pi}\prod_{J\in\pi}w_J$, with $\pi$ a partition of the complement of
$A$. The term $A=\varnothing$ is the sum in (7). Since $|w_J|\le p_q$ it remains to show
$$
             |\omega_d(\mathcal W(A))|\le p_q\,a_q^{14/5}\qquad(A\neq\varnothing).            \tag{8}
$$
Take $A$ to be all $k$ labels, and $q\ge s_0$ with the number $s_0$ fixed below. For the finitely
many other $q$ use (16) of the products note.

*A filled torus.* Use cells of fixed side $\ell_0=3/2$ as in volume §1. Choose the faces at
distance at least $\ell_0/4$ from $z_q$. Put the reflected images of the $k$ labels, with their
small supports, in **every** cell $c$. For a set $I$ of labels $(i,c)$ let $m(I)$ be the number of
cells that occur. Sets with $m(I)=1$ obey Lemma 1. A set with $m(I)\ge2$ has cover
$n\ge c_0(m(I)-1)L^{19s/20}$ for $s\ge s_0$, by (13) of the products note, with $c_0,s_0$
independent of $q$. Give it the weight
$$
 \Omega_s(I)=\begin{cases}
      r^{|I|}\,\Lambda_s^{m(I)},\quad\Lambda_s=L^{\frac{14}5(q-\max(s,s_0))},&s<q,\\
      \big(rL^{-4\delta(s-q)}\big)^{|I|},&s\ge q .
      \end{cases}                                                            \tag{9}
$$
Since $m(I\cup I')\le m(I)+m(I')$ and $\Lambda_s\ge1$, the weight of a union is at most the
product of the weights. Let $g_s$ be the supremum over roots of the sum over all $I$ with $m(I)=1$
of $\Omega_s(I)|A_s^o(I)|$, and $h_s$ the same for $m(I)\ge2$. One spare unit of cover sums over
the cells near a root. By Lemma 1
$$
   g_s\le r\,p_qL^{-\frac1{10}(q-s)}\quad(s_0\le s<q),\qquad
   g_s\le r\,p_qL^{-3\delta(s-q)}\quad(s\ge q),                                  \tag{10}
$$
and $g_s\le rp_q$ for $s<s_0$. For $m(I)\ge2$ the recursion of Theorem 3 of the products note
gives, for $s\ge s_0$,
$$
  h_s\le\sup_{m\ge2}L^{(\frac{14}5+4\delta k)m}\,e^{-2c_0(m-1)L^{19s/20}}
      \Big(CL\,h_{s+1}+p_s(g_{s+1}+h_{s+1})^2\Big),                               \tag{11}
$$
if $p_s(g_{s+1}+h_{s+1})\le\frac12$. Increase $s_0$, independently of $q$, so that the supremum
times $CL$ is at most $\frac14e^{-c_0L^{19s/20}}$. Take $r=1/p_q$ with a large power. By (1) and
(10) the smallness condition holds at all levels, and $h_s\le r\,e^{-c_0L^{19s/20}}$ for
$s\ge s_0$. Below $s_0$ the weights are constant, and $s_0$ more steps with bounded constants give
$h_s\le r\,p_q$.

*Scalars.* The scalars with $m(I)=1$ cancel exactly in $\prod_c\mathcal W_c$, by the definition of
$\mathcal W$. Indeed $w_I$ depends on the labels in $I$ only. Those with $m(I)\ge2$ are read with
the weight $\Omega_0$. For $s\ge s_0$ the change of weight costs $L^{C(s-s_0)m(I)}$, which half of
the exponent in (11) pays. Their sum is at most $C\,d^4$.

*The density at level zero.* In the coefficient of all labels each term is a product over sets
$I_1,\dots,I_n$ that partition the labels, and each set is an array at level zero or a scalar with
$m(I_j)\ge2$. Every cell occurs in at least one of them. So
$\prod_j\Omega_0(I_j)\ge\big(r^k\Lambda_{s_0}\big)^{M_c^4}$, where $M_c^4$ is the number of cells.
With the count in (4)–(5) of volume the filled value is at most $\kappa^{M_c^4}$ with
$$
      \kappa=C\,r^{-k}\Lambda_{s_0}^{-1}\le p_q\,a_q^{14/5},                           \tag{12}
$$
uniformly in $d$ and in $N$ beyond the onset. The words $\mathcal W_c$ are finite sums of products
of marks, and the $w_J$ are covariant under the reflections by §6 of the products note. So the
chessboard estimate (6) of volume applies to them at each $d$ after the cutoff limit, and gives
(8). The bound is independent of $d$ and passes to $\omega_\infty$. $\square$

The cells have a fixed size, not the size $a_q$. This is why the estimate needs the decay (c) of
the total norm: a label at the scale $a_q$ reaches level zero with the weight $L^{-29q/10}$, up to
$p_q$. The number $\frac{29}{10}$ is less than the lowest dimension, three.

## 4. One step with the noise kept

By (7) the theorem is a statement on the numbers $w_J$. By Lemma 2 they can be computed from
regular stencils at a level $t$. We now need one step with an error that beats every power of
$S_q$. In powers §2 the noise is an error of order $S_q^{-1}$. Here it is the main term.

**Model forms.** Work on the cover. At a root $o$ of level $s$ put $u=t_s^{-1}\log U$ in the axial
frame at $o$. Then $u=0$ on the links of the axial tree, and the values $u(e)$ on the other links
are independent coordinates. A *slot* $\xi$ is such a link or a letter $X_\alpha(y)$, and $|\xi|$
is its distance from $o$. A *model form* is a quadratic form
$$
 P=\sum_{\xi,\xi'}c(\xi,\xi')\,\xi\cdot\xi',\qquad
 |P|_\kappa=\sum_{\xi,\xi'}|c(\xi,\xi')|\,e^{\kappa(|\xi|+|\xi'|)}<\infty ,                  \tag{12a}
$$
with coefficients of the symmetry of the slots. So $P$ determines them. They need not have bounded
support. The number $\kappa>0$ depends on $L$ only and is fixed below. Let $|P|_{\kappa,1}$ be the
sum over all roots. If $e$ has the direction $\mu$, move it to the tree by setting its coordinates
$\nu>\mu$ to zero in decreasing order. The sides of this strip are links of the tree, so
$$
   u(e)=\sum_{\mathsf p\in\operatorname{strip}(e)}\pm(\mathrm du)_\mathsf p ,\qquad
        \#\operatorname{strip}(e)\le C(1+|e|),                                               \tag{12b}
$$
with $\mathrm du$ the linear lattice curl. This is one fixed way to write a form in curls. Two
expressions in curls that differ by the linear Bianchi identity give the same coefficients in
(12a).

The *covariantization* $\mathcal CP$ is the array obtained from (12b) with
$t_s^{-1}\log U_\mathsf p$ in place of $(\mathrm du)_\mathsf p$. The *axial path* of a slot goes
from $o$ along the tree, first in the direction one and last in the direction four. The strip
(12b) lies next to it. All factors are transported to $o$ along axial paths. The support of the
term of $c(\xi,\xi')$ is the ball of radius $C_kb_s$ about $o$ together with the
$b_s$-neighborhoods of the two axial paths, and the term has the good indicator of this set. For
$|\xi|+|\xi'|\le b_s$ this is the ball. The cover is at most $C(1+(|\xi|+|\xi'|)/b_s)$, as for (4)
of [regions](overlap_occupied_regions_dec24.md), blob
**12b8fbc35cb90ba60fa0fa61975948fdc33c61af**. A full ball of a large radius would have a cover
that grows like the fourth power. A derivative costs a power of $1+b_s+|\xi|+|\xi'|$. So for large
$x$
$$
  |\mathcal CP|\le p_q|P|_\kappa ,\qquad
  \sum_{\xi,\xi'}(1+|\xi|)(1+|\xi'|)\,|c_A(\xi,\xi')|\le p_q|A| .                             \tag{12c}
$$
In the second bound $A$ is any array and $c_A$ is the quadratic part of its derivatives at
identity. A support of cover $n$ has at most $p_q(1+n)^4$ slots, and spare cover pays this number.
Both bounds hold for the total norms, and $c_{\mathcal CP}=c$. The stencils of §2 are
$\mathcal CP+R$ with $|P|_\kappa\le C$ and $|R|\le p_qt_q$: a clover is the linear curl up to
$C(1+b)^Ct^2$.

**The flat step.** Let $\mathcal E_s$ map polynomials in curls and letters of level $s+1$ on the
cover to those of level $s$ as follows. Replace $\mathrm du$ by
$\frac{t_s}{t_{s+1}}\mathrm d\mathsf A_su'+\widehat S^{-1}\mathrm dZ$, with $\mathsf A_s$ the
linear stationary lift, $Z$ the Gaussian field with covariance $C_{\rm id}(0)$ of window step (3),
and $\widehat S=t_{s+1}\sqrt{\beta_q}$. By (12b) this defines the substitution for the slots.
Replace the letters by the flat open ends of the letters of level $s$, plus the flat contraction
kernel in the sense of Wick's theorem. For arrays of model forms $P_{s+1}(J)$ of nilpotent labels
define $w_s^\flat(J)$ and $P_s(J)$ by
$$
   \sum_J\big(w_s^\flat(J)+P_s(J)\big)\eta_J
       =\log\mathcal E_s\exp\Big(\sum_JP_{s+1}(J)\eta_J\Big) .                             \tag{13}
$$
A connected contraction of quadratic forms is a chain with two open ends or a closed chain. So the
right side consists of scalars and quadratic forms. Put the root of a product at the parent of the
root of its factor with the smallest label, also in the marked recursion. A change of the root
inside a cover costs spare cover.

*The class is preserved.* The curl of the lift, the covariance of $\mathrm dZ$, the flat open ends
and the flat contraction have kernels on the whole cover. By stationary §3, mixed §2, ends (8) and
linear (2) they are at most $C_Le^{-2\kappa_0d}$, with $d$ the distance in units of level $s$ and
$\kappa_0>0$ depending on $L$. Take $\kappa\le\kappa_0/2$. Follow a chain from the root to one of
its open ends. A form that is passed contributes $(|\xi|+|\xi'|)/L$ to the distance in these
units, and the form of the root contributes $|\xi|/L$ on one side and $|\xi'|/L$ on the other. A
kernel contributes its length $d$. With the strips (12b) the weight of the output is at most
$$
   C_L\prod_j(1+|\xi_j|)^C(1+|\xi_j'|)^C\,e^{2\kappa(|\xi_j|+|\xi_j'|)/L}\;\prod e^{2\kappa d}
      \le C_L'\prod_je^{\kappa(|\xi_j|+|\xi_j'|)}\;\prod e^{\kappa_0d}.
$$
So the rate $\kappa$ is not lowered in the step. The sum over the positions along the chain, with
one root fixed, uses the row sums of $e^{-\kappa_0d}$ and the total norms of the other forms. With
at most $k$ labels there are at most $C_k$ chains. This gives
$$
   |P_s(J)|_{\kappa,1}+|w^\flat_s(J)|\le C_{L,k}\sum_{\{J_j\}}\prod_j|P_{s+1}(J_j)|_{\kappa,1}. \tag{13a}
$$


**Lemma 3.** *Let $q-K\le s<q+2K$ with $K\le\log x_q$. Let the marked arrays at level $s+1$ be
$\mathcal CP_{s+1}(J)+R_{s+1}(J)$. Then those at level $s$ are $\mathcal CP_s(J)+R_s(J)$ and the
scalars are $w_s^\flat(J)+r_s(J)$, with (13), (13a) and*
$$
 |R_s(J)|_1+|r_s(J)|\le\sum_{\{J_j\}}p_q\Big(\prod_j\big(|P|_{\kappa,1}+|R|_1\big)
          -(1-t_q)\prod_j|P|_{\kappa,1}\Big),                                                \tag{14}
$$
*where $P,R$ are taken at level $s+1$ and on $J_j$, and the sums are over partitions of $J$.*

*Proof.* The marked output is multilinear in the arrays of the sets $J_j$. Terms with at least one
factor $R$ have the rough bound of connected (2)–(3), in the total norm of Lemma 1 (c), with
$|\mathcal CP|_1\le p_q|P|_{\kappa,1}$. So let all marked inputs be $\mathcal CP$. The
coefficients with $|\xi|+|\xi'|>b_s$ cost $p_qe^{-\kappa b_s/2}\le p_qt_q$, since
$b_s\ge(\log x_s)^2$. So let the others be zero in the actual step.

*Terms with an unmarked factor.* Consider the terms of the gas of components §§3–5 that contain,
besides the marked occurrences, at least one unmarked regular occurrence, seed, tail, companion,
or a difference of the fitted wave and the zero wave. As for item 2 of components §1, whose proof
is in §5 there, rescale two families independently. Multiply the marked majorants by the factor of
connected §3, and **all** unmarked small majorants by $\epsilon_*/g$, with $g=x_{s+1}^{-1/2}$ and
$\epsilon_*=1/p_q$. Half of the convergence margin is left for each. Undoing the second factor at
one vertex gives the bound $p_q\,g\prod_j|P_{s+1}(J_j)|_{\kappa,1}$. Seeds and tails gain
$e^{-cS^2}$, and the wave costs $p_q|z|\le p_qg$ by local §2.

*Marked factors only.* The remaining terms have only principal marked occurrences at zero wave and
no seed. We claim that they sum to the joint cumulants of the principal occurrences in one
functional $\mathbb E$: the no-hole Gaussian law of $a=\bar a+\beta_{s+1}^{-1/2}Z$ with the
covariance $C$ on the listed coordinates, the tree tags, and the Wick kernels at zero wave, with
the interior profiles. For orders one and two this is (4) of components, which does not state
higher orders. For the general order set to zero the weights of all terms of the previous
paragraph, including the companions of marked occurrences. This is allowed, since by components §5
the integrated gas and its logarithm are equal as power series in these weights and the label
variables, with a margin of convergence. The integrated gas is then
$\mathbb E\prod_\gamma(1+\eta_\gamma T_\gamma)$ over the marked occurrences $T_\gamma$, with the
variables $\eta_\gamma$ of square zero. The $\eta_\gamma T_\gamma$ are even, and $\mathbb E$ takes
values in the commutative even part of the output algebra. The logarithm is
$\sum_\Gamma\eta_\Gamma\,\mathbb E^{\rm c}(T_\gamma)_{\gamma\in\Gamma}$, by the definition of
joint cumulants. If the enlarged supports in $\Gamma$ split into two disjoint groups, the Gaussian
law on the listed coordinates, the tags and the kernels factorize, and the cumulant vanishes. So
the sum is over connected sets, as in the gas.

*Replacements on connected sets.* For at most $k$ labels a connected set lies in a ball of radius
$C_kb_s$. So with one root fixed there are at most $p_q$ sets. In each such term make the
following replacements on the good ball.

* The transported curvature of the fine field, divided by $t_{s+1}$, by its linear part
  $\frac{t_s}{t_{s+1}}\mathrm d\bar{\mathsf A}u'+(t_{s+1}\sqrt{\beta_{s+1}})^{-1}\mathrm dZ$. By
  linear §4 and the chart commutator bound $C(1+b)^Ct^2$ there, the error is $p_qt_q(1+|Z|)^C$,
  also after up to six derivatives.
* The guarded lift $\bar{\mathsf A}$ by $\mathsf A_s$, at the cost of the tail $p_qe^{-c_Lb}$ of
  its rows.
* The covariance $C$ at the actual background by $C_{\rm id}(0)$. A derivative of $C$ in a link
  costs $C_Lt$, by the November bound (10.20), of which we use the form in inherited §2 and
  components §3. For two coordinates of occurrences whose enlarged supports meet, the change from
  the listed window to the full lattice costs $e^{-c_Lb}$, by the exponential decay of the
  covariance, which mixed §2 uses for $C_{\rm id}(0)$ and which is also a November input. So the
  error is $p_qt_q$ for each entry.
* The open and contracted letter kernels by the flat ones, at cost $p_qt_q$ by linear §3.
* The interior profiles by one, at cost $p_qe^{-cS^2}$, by the moments of a Gaussian polynomial.
* $\beta_{s+1}$ by $\beta_q$. By trajectory (4)–(5) adjacent couplings differ by a bounded amount.
  So the relative error is at most $CK/x_q\le p_qt_q$.

The error is $p_qt_q\prod_j|P|_{\kappa,1}$ in the total norm.

*From the window to the whole cover.* At a fixed tag we now have the sum of all chains with window
kernels. For the gauge field this is the full kernel if the enlarged supports of the two
occurrences meet, and zero if they are disjoint, by the factorization in components §2. For the
letters and the lift the kernels are cut at the length $c_Lb$. In (13) the kernels are those of
the whole cover. They also join forms whose enlarged supports are disjoint, and these chains do
not occur in the gas. Let $k_>$ be the full kernel minus the window kernel. Occurrences with slots
at a distance at most $cb_s$ have enlarged supports that meet. So for the gauge field $k_>$ is
zero there, and it is at most $C_Le^{-2\kappa_0d}$ otherwise, with $d\ge c_Lb_s$. The kernels of
the letters and the lift are cut in the total connected length of a term and not in the distance
of its ends. Their remainder is at most $C_Le^{-c_Lb_s}e^{-2\kappa_0d}$ at all distances, with a
smaller $\kappa_0$, by the tails in linear §3 and stationary §3. Hence
$$
   \sup_y\sum_{y'}|k_>(y,y')|\,e^{\kappa_0d(y,y')}\le C_Le^{-c_Lb_s},\qquad
        \sup_y\sum_{y'}|k(y,y')|\,e^{\kappa_0d(y,y')}\le C_L .                                 \tag{14a}
$$
Write each full kernel as the window kernel plus $k_>$ and expand. In every chain that is missing
or changed at least one kernel is $k_>$. The weight of the output is estimated as for (13a). Fix
one root and sum over the other roots and all slots along the chain with (14a). At most $C_k$
orders of the forms and choices of the kernels occur. So all new chains together, over all
positions of the forms, cost
$$
      C_{L,k}\,e^{-c_Lb_s}\prod_j|P_{s+1}(J_j)|_{\kappa,1}                                       \tag{14b}
$$
in the norm of (13a), uniformly in the period. The change from the torus to the cover costs the
same, since $n_s\ge N_0b_s$. The coefficients cut off above are restored at the same price.

*The tree tag.* We compare the full law at two tags. In terms without a seed the predictor is on
its minimizing branch. There it is the unique rooted minimizer, which uses all base sites and
coordinate orders and carries no tag, by [transfer §1](overlap_ap_transfer_dec25.md), blob
**71c4d99638ef5283b3eecc59c5b545b15e8bf93f**, and [conditional
§1](overlap_division_conditional_dec25.md), blob **4d84092270ce5f5e2ca81398c493a138155552e5**.
Sampled base sites occur only on the other branch, which needs a seed. So its linear part $Q_r$ at
identity is one linear map for all tags. It is covariant under rooted gauge changes,
$$
                 Q_r(u+\mathrm d_f\phi)=Q_ru+\mathrm d_c(\phi|_{\rm roots}),                        \tag{14c}
$$
which is the rooted gradient identity before (4) of window step. The tag is the gauge fixing
forest $T$, which spans each cell from its root. At a given coarse field $B$ the full law of the
fine field is the Gaussian on $\Sigma_T=\{u:\ u=0\text{ on }T\}$ with the density
$\exp\{-\frac12\langle u,K_fu\rangle-\frac\alpha2\|B-Q_ru\|^2\}$, by window step (2)–(3). Let $T'$
be another forest. For $u\in\Sigma_T$ there is exactly one $\phi$ that vanishes at all roots and
has $u+\mathrm d_f\phi\in\Sigma_{T'}$, and this is a linear bijection of the two slices. It has a
constant Jacobian. It preserves $\langle u,K_fu\rangle$, and it preserves $Q_ru$ by (14c). So it
carries the law on $\Sigma_T$ to the law on $\Sigma_{T'}$, and it does not change $\mathrm du$.
Therefore the mean $\mathrm d\mathsf A_sB$ and the covariance of $\mathrm dZ$ are the same for all
tags. By (12b) the forms contain the gauge field through $\mathrm du$ only, and the flat letter
kernels carry no tag. So the chains with full kernels do not depend on the tag. The argument is
that of stationary §2. It would fail for a predictor whose base sites depend on the tag. It is
made for the full law, and nothing is said on the marginal law in a window beyond the two previous
items.

*Cumulants over the tags.* The cumulant in $\mathbb E$ is the sum over partitions of $\Gamma$ of
the cumulants over the tags of the conditional cumulants of the blocks. One block gives the
chains, up to the errors above. With two or more blocks subtract from each conditional cumulant
its value with full kernels, which does not depend on the tag. What remains in each block is one
of the errors above. The tags in disjoint windows are independent, so with one root fixed at most
$p_q$ positions of the blocks contribute. This costs $p_qt_q\prod_j|P|_{\kappa,1}$, as in mixed
§3.

*The output.* What remains is (13) with $u'$ the axial logarithm at level $s$. Its
covariantization differs by $p_qt_q$, since a transport is $1+t\operatorname{ad}u'$ up to second
order. The error has a power of $1+|\xi|+|\xi'|$. It is paid by the weight in (12a), because $R_s$
is measured with the cover only. Changes of the indicators cost $p_qe^{-cS^2}$. All these numbers
are at most $p_qt_q$. The estimates multiply the original input bounds, with the derivatives and
moments of the output norm, as in linear §§3–4. $\square$

The rate $\kappa$ is the same at all levels, so the lemma can be iterated.

## 5. Flat steps compose

**Free states on the lattices.** Let $\langle\ \rangle_s$ be the quasi-free functional on curls
and letters of level $s$ on the cover: $t_s\,\mathrm du$ has the covariance
$$
         \beta_q^{-1}\,d_1\,(d_1^\dagger H_sd_1+d_0d_0^\dagger)^{-1}d_1^\dagger ,                  \tag{15}
$$
of window gauge (1), in the inner product $-\frac12\operatorname{Tr}$, with the curvature metric
$H_s$ of the classical action, and two letters contract with the graph of bands (3) at the width
$L^{N-s}$.

**Lemma 4.** *$\langle\mathcal E_sF\rangle_s=\langle F\rangle_{s+1}$ for all products $F$ of model
forms. Hence for arrays obtained from (13)*
$$
 \Big\langle\prod_{i\in J}P_t(i)\Big\rangle^{\rm c}_t=\sum_{s=s_1}^{t-1}w_s^\flat(J)
     +\sum_{\{J_j\}}\big\langle P_{s_1}(J_1);\dots;P_{s_1}(J_m)\big\rangle^{\rm c}_{s_1}.               \tag{16}
$$
*Here $P_t(i)$ are the stencils at level $t$, and $\langle\ \rangle^{\rm c}$ are joint cumulants.*

*Proof.* All sums below converge absolutely, by (12a), (12b) and the bounded propagators, so
finite polynomials suffice. For the curls this is window step (3): in the joint Gaussian (2)
there, the coarse field has the covariance of the next classical Hessian, and the fluctuation
about the stationary lift is independent of it. The cut in momentum used there can be removed on
curls, because (15) has a bounded symbol. A common $\beta_q$ is used at all levels. For the
letters the transfer leaves the plus bra unchanged on every ket, by [chain
(2)](overlap_occupied_chain_dec24.md), blob **c9c0d637e7553f0a75746d932f12cff6a0d4211e**. At flat
links this gives $X'=SXS^\dagger$, ends (1), for the graphs, and the rule of the two ends and the
contraction for words. Apply the identity to the exponential in (13) and take logarithms, step by
step. $\square$

**Readings.** On constant tests, linear slot tests and constant curls the flat step acts exactly
by $L^{-w}(t_s/t_{s+1})^{n}$, with $n$ the number of curvatures of the field. This is Lemma 2 of
the step note and powers §2. It does not mix $FF$, $X\nabla X$ and $XX$. So by Lemma 3 with one
label, for $q\le s<t\le q+2K$,
$$
 L^w\widetilde M_s=(t_s/t_{s+1})^{n}+O(p_q^{C(t-s)}t_q),\qquad
 \widetilde\beta_s,\ \widetilde\beta'_s=O(p_q^{C(t-s)}t_q),                                           \tag{17}
$$
and the stencils at level $t$ that give the reading $v$ at level $q$ have the coordinates
$$
    L^{(w-4)(t-q)}(t_t/t_q)^{n}\,v+O(p_q^{C(t-q)}t_q)                                      \tag{18}
$$
at the site $o$, times $f^{(q)}(a_to)$.

## 6. Proof of Theorem 1

Let $u<u_1<1$, $K=\lceil(\log x_q)^{u_1}\rceil$ and $t=q+2K$. Take $q$ so large that $K<q/2$ and
$K\ge2K_0$. By Lemma 2 the replacement of $w_J$ by $\widetilde w_J$ costs $p_qL^{-K/20}$. The
scalars of the steps $s<q-K$ cost $p_qL^{-29K/10}$ by Lemma 1 (c). In the $3K$ remaining steps use
Lemma 3. The total norms $|P_t|_{\kappa,1}$ are at most $L^{CK}$. So all
$|P_s|_{\kappa,1}\le p_q^{CK}$ and all $|R_s|_1,|r_s|\le p_q^{CK}t_q$. By (16) with $s_1=q-K$
$$
   \widetilde w_J=\Big\langle\prod_{i\in J}P_t(i)\Big\rangle^{\rm c}_t+O\big(p_q^{CK}t_q+p_qL^{-29K/10}\big).     \tag{19}
$$
Indeed the propagator of two slots is at most $C(1+|\xi|)(1+|\xi'|)$ by (12b). So the last sum in
(16) is at most a sum of products of the left side of the second bound (12c) for
$\mathcal CP_{q-K}(J_j)=\widetilde A_{q-K}-R_{q-K}$, summed over the roots. This is at most
$p_q(|\widetilde A_{q-K}|_1+|R_{q-K}|_1)$, and Lemma 1 (c) applies. The weight $\kappa$ is not
used here.

*The continuum limit.* By (18) the first term in (19) is a cumulant of free lattice fields. Put
$\varepsilon=a_t/a_q=L^{-2K}$ and $o=y/\varepsilon$. Multiply by
$\widehat S_q^{n_F}h^{n_\lambda}$. Up to $p_q^{CK}t_q$ the field $i$ is
$$
      \varepsilon^4\sum_{y}f_i(y)\ \varepsilon^{-w_i}\,(\text{unit stencil at }y/\varepsilon),                   \tag{20}
$$
where the unit curl has the covariance (15) with $\beta_q=1$. Every propagator joins two points of
different supports, at lattice distance $R\ge\delta_1/\varepsilon$, since single labels are Wick
ordered and cumulants join them.

The metric $H_s$ is analytic in a strip, bounded with its inverse, and $H_s(0)=1$, uniformly in
$s$ and $N$, by window gauge §2. So the symbol of (15) is the Maxwell symbol, homogeneous of
degree zero, plus a remainder $\mathsf r$ with $|\partial^\alpha\mathsf r|\le C|k|^{1-|\alpha|}$
near zero, analytic away from it. The kernel of the latter is at most $CR^{-5}$, and the Maxwell
kernel is homogeneous of degree $-4$. By bands (2) and (5) the graph vector is $2p/|p|^2$ plus a
remainder of order zero with the same kind of bounds. Its kernel is at most $CR^{-4}$, against
degree $-3$. A difference in the stencil gains one power in each. In the inner product
$-\frac12\operatorname{Tr}$ the color basis of insertions §1 has square length $\frac14$, which
gives the $4$ in (4). So each propagator at the distance $r=\varepsilon R$ is $\varepsilon^{\dim}$
times the continuum one, up to $O(\varepsilon)\,\varepsilon^{\dim}r^{-\dim}$ with $r\ge\delta_1$.
The profiles are Lipschitz, and the sums (20) converge to integrals with error $O(\varepsilon)$.

*End.* So $\widehat S_q^{n_F}h^{n_\lambda}\prod w_J$ tends to the products of the free cumulants,
and the sum over $\pi$ in (7) is the Wick formula for $\langle\prod\Phi_i(f_i)\rangle_0$. All
errors are at most
$$
    p_q\,a_q^{14/5}+p_qL^{-K/20}+p_q^{CK}x_q^{-1/2}
        \le e^{C(1+\log\log x_q)^2}\Big(2L^{-K/20}\Big)+e^{CK(1+\log\log x_q)^2-\frac12\log x_q} .
$$
Since $u_1<1$ the last exponent is less than $-\frac14\log x_q$ for large $q$, and since $u_1>u$
all terms are at most $e^{-(\log x_q)^u}$. For small $q$ use Theorem 4 of the products note.
$\square$

The estimate has one weak place. In the window the constants multiply to $p_q^{CK}$, and this
excludes $K$ of order $\log x_q$. So no power of the coupling is obtained in (5).

## 7. Consequences

**Theorem 3.** *In the reflection positive space of $\omega_\infty$, for each axis and each plane
$x_\mu\in(\mathbb Z+\frac12)a_0$ of Theorem 5 of the products note, both the even and the odd
subspace are infinite dimensional.*

*Proof.* Let the plane be $x_4=0$ after a translation, and take $z_q$ on it. For $n$ profiles
$g_1,\dots,g_n$ supported in small disjoint balls in $x_4>0$ consider the bilinears
$X_\alpha\cdot X_\beta$ with $\alpha\ne\beta$, or the currents $F_\mathsf p\cdot X_\alpha$, with
these profiles. By (5) their Gram matrix in $\omega_\infty$, multiplied by one positive number,
tends to the Gram matrix of $\Phi(g_j)$ in the free theory. There the vector $\Phi(g)$ is a
two-particle function: the Laplace–Fourier transform of $g$ at the total energy and momentum,
times a fixed amplitude that is not zero almost everywhere. For linearly independent $g_j$ these
are linearly independent, because energy and momentum of two massless particles fill an open set.
So the limiting matrix is positive definite, and the rank in $\omega_\infty$ is $n$ for
$q\ge q(n)$. For each $n$ this uses finitely many labels. No bound uniform in $n$ is claimed.
$\square$

**The conserved current.** Let $S_\mu=\gamma(F)\cdot\gamma_\mu X$ and
$T_\mu=\sum_\nu F_{\mu\nu}\cdot\gamma_\nu X$, with $X$ of minus chirality, be the two currents of
(7) of the supercurrent note, and $u_\infty\in\mathbb C^2$ the unit vector of its Theorem 4 (it
was found for a fixed subsequence, which we keep). By covariance the lifts act on their span as
$2\times2$ matrices, for all $\mu$ and all spinor components alike. So in terms of the fields
normalized at level $q$
$$
      J^{u_\infty}_\mu(f)=\Lambda_q\,O^{[q]}\big((\sigma_qS+\tau_qT)_\mu;f\big),\qquad
           |\sigma_q|^2+|\tau_q|^2=1,\quad\Lambda_q>0 .                                       \tag{21}
$$

**Theorem 4.** *$|\tau_q|\le C_u\,e^{-(\log x_q)^u}$ for each $u<1$. So the conserved current is,
at short distance and up to the phase of $\sigma_q$, the supercurrent $\gamma(F)\cdot\gamma_\mu X$
of the classical theory, and it is not zero. The same holds for the other chirality.*

*Proof.* In the free theory $\partial_\mu S_\mu=0$, by the Clifford and Bianchi identities, the
Maxwell equation and $\slashed\partial X=0$. And
$\partial_\mu T_\mu=F_{\mu\nu}\cdot\gamma_\nu\partial_\mu X$ is not zero. On a state of one gluon
with momentum $k$ and polarization $e$ and one gluino with momentum $l$ its amplitude is
$$
          \big((k\cdot l)\,\slashed e-(e\cdot l)\,\slashed k\big)s(l),\qquad
          \big((k\cdot l)\,\slashed e-(e\cdot l)\,\slashed k\big)^2=(k\cdot l)^2\,e\cdot e ,                  \tag{22}
$$
since $k\cdot k=k\cdot e=0$. This is not zero for a real transverse polarization and
$k\cdot l\ne0$. So by positivity in the free theory there are $f$ and a current
$W=\Theta\,T_\nu(\partial_\nu f)$ with separated supports and
$\langle T_\mu(\partial_\mu f)W\rangle_0\neq0$. Insert $f^{(q)}$ and $W^{(q)}$ in (18) of the
supercurrent note and divide by $\Lambda_q$. Theorem 1 with $n_F=n_\lambda=2$ gives
$$
      0=\sigma_q\,\langle S_\mu(\partial_\mu f)W\rangle_0+\tau_q\,\langle T_\mu(\partial_\mu f)W\rangle_0+O(e^{-(\log x_q)^u}),
$$
and the first term vanishes. The current is not zero because $|\sigma_q|\to1$ and the two-point
function of $S$ with its reflection is not zero. $\square$

**A contact.** Let $g$ be a profile, and $f\in C_c^\infty$ equal to one near
$\operatorname{supp}g$. Let $W$ be a word with supports away from $\operatorname{supp}f$. For a
bilinear $B$ put
$$
     \delta_{q}(B,g;W)=\Lambda_q^{-1}a_q\,
        \omega_\infty\big(J^{u_\infty}_\mu(\partial_\mu(f^{(q)}))\,B^{[q]}(g^{(q)})\,W^{(q)}\big) .                          \tag{23}
$$
All supports are separated, so this uses the functional at separated points only.

**Theorem 5.** *(23) does not depend on $f$. For $B=X_\alpha\cdot X_\beta$, $\alpha\ne\beta$, with
both slots of plus chirality and for a current $W$*
$$
      \widehat S_q^{2}h^4\,\delta_q(B,g;W)+\sigma_q\,\langle(\mathsf QB)(g)W\rangle_0\to0 ,           \tag{24}
$$
*where $\mathsf Q$ is the odd derivation with
$\mathsf Q_\rho X_\alpha=c\,(\gamma(F)C^{-1})_{\rho\alpha}$, $c\ne0$. The modulus of
$\widehat S_q^{2}h^4\,\delta_q$ tends to $|\langle(\mathsf QB)(g)W\rangle_0|$, which is not zero
for suitable $g,W$.*

*Proof.* If $f'$ is another choice, $f-f'$ has its support away from $g$ and $W$, and (18) of the
supercurrent note applies. By Theorems 1 and 4 the first term of (24) is $\sigma_q$ times the free
value of $S_\mu(\partial_\mu f)$, up to $o(1)$. Only $|\sigma_q|\to1$ is known. The phase of
$\sigma_q$ need not converge, and it is a common factor for all $B,g,W$. In the free theory
$\partial_\mu S_\mu=\gamma(F)\cdot\slashed\partial X$ up to the equations for $F$, which have no
contact with $B$. Between opposite chiralities $\slashed\partial\mathsf S$ is a multiple of
$C^{-1}\delta(x)$. Integration by parts gives the derivation. In
$\mathsf Q_\rho(X_1\cdot X_2)=c(G_{\rho1}\cdot X_2-G_{\rho2}\cdot X_1)$ the matrix
$G=\gamma(F)C^{-1}$ on plus spin contains the three components of one duality of $F$, and it is
symmetric. So this is a nonzero current. It has a nonzero two-point function with some current $W$
by positivity. $\square$

So the flux of the conserved current through a small surface around a bilinear acts on it, and at
short distance it acts as the free supersymmetry, up to the common phase $\sigma_q$. The number
$\Lambda_q$ and the factor $\widehat S_q^2$ are not computed further.

## 8. What this gives and what it does not

* **E11.** The conserved combination is identified at short distance up to a phase, and it is not
  zero.
* **E07.2 and E08.2.** The supercurrent note combines the two lattice field equations so that a
  total derivative remains, and does not compute the coefficients. By Theorem 4 the current in
  this derivative is the supercurrent at short distance, up to a phase. The mixing coefficients
  are still not computed, and the comparison on rough boxes and with a continuum curvature is
  still missing.
* **D11.** Of its requirements this note concerns nontriviality at short distance and the
  comparison with free fields. It does **not** give an interaction witness. The limit is free at
  zero distance. A witness needs a deviation from it, such as the running coupling.
* **E09.** Theorem 5 gives one contact, of a bilinear with two plus letters against one current,
  defined at separated points and independent of the smearing. E09 asks for a common prescription
  for mixing and normalization, all smeared correlations, and a normalization by a transformation
  identity. This is not given here.

It does not give the following.

* A normalization that does not depend on the scheme. $\Lambda_q$ is the inverse of a product of
  $q$ matrices. The factor $\widehat S_q$ is due to the thresholds in the stencils.
* The residue at the pole for the elementary or the measured fields. The letters are the smoothed
  auxiliary fields of the four box averages, and the pole $2p/|p|^2$ of bands (2) belongs to them.
* The powers of logarithms in $\mathcal L_{q,0}$, or that they agree with perturbation theory.
* An expansion in the running coupling. The error in (5) is larger than each of its powers.
* Convergence of the whole family of limits. All statements hold on the subsequence chosen in §1.
* Sectors with nontrivial center flux, which are not part of the functional.
* Coinciding points, elementary fields, loops, or fields of dimension above four.
* Uniformity in the number of labels, or as the supports approach each other.
* Continuous rotations of $\omega_\infty$. The free limit is invariant. The functional at finite
  distance need not be.
* Clustering, a mass gap, uniqueness of the vacuum, or uniqueness of the limit.
* A comparison for thermal spin. Theorem 2 uses reflections on all axes.

## 9. Finite check

    python3 -I -B -W error check_overlap_short_distance_dec25.py

The [checker](check_overlap_short_distance_dec25.py) tests finite statements only.

* Equation (16) for three successive flat steps of a Gaussian model with four even labels on
  quadratic forms, once for commuting and once for anticommuting fields, with random kernels. The
  joint cumulants are also computed from $\log\det$, which tests the weights of the Wick loops.
  Odd labels and products of the two kinds of fields are not in the model.
* The graph vector of bands (2) for the smooth column at widths $1,3,9$: the remainder
  $v-2p/|p|^2$ is bounded near zero. The kernel for width one on a lattice of side $96$ against
  (4), and its rate.
* The covariance (15) for the Wilson metric and for a second analytic metric that is one at zero:
  the symbol near zero, and the kernel on a lattice of side $40$ against the Maxwell kernel, with
  its rate. This uses the clover average of the curl and half-integer momenta, to avoid the zero
  mode. It is not a reliable test of smoothness of the metric at zero.
* On plane waves, the space of conserved combinations of all $96$ products
  $F_{\rho\sigma}X_\alpha$ with a vector index. It has dimension four and is spanned by the
  components of $\gamma(F)\gamma_\mu X$. $T_\mu$ is not conserved. The square in (22).
* The matrix $\gamma(F)C^{-1}$ in Theorem 5 is symmetric on each chirality and not zero.
* The recursion (10)–(11) with all bounds saturated and sample constants, with a larger growth
  above $q$ than in (10). The value at level zero is small, with the weight $L^{14(q-s_0)/5}$
  included.
* The choice of $K$ in §6, on the logarithms of the errors with sample constants, and its failure
  for $u_1=1$.
* Equation (12b) for a random potential in the axial gauge on a box in four dimensions.
* The argument on the tree tag, for an abelian field on a periodic lattice in three dimensions
  with $L=2$. The mean and the covariance of the curl agree for two random forests if the
  averaging sites of the predictor do not depend on the forest. They differ if these sites are
  changed.
* In a linear model on a line, the weight in (13a) after repeated steps with a kernel of unbounded
  range. The growth is bounded independently of the cutoff in space if $\kappa$ is smaller than
  the rate of the kernel, and it is not otherwise.
* On a ring, the difference (14b) between chains through four forms with full and with cut
  kernels, with the weight of the output, for three periods.

It does not test an estimate of the packets, the replacements in Lemma 3 for the interacting step,
or a limit of the interacting integral.

## 10. Review

**The first version.** The next three paragraphs concern the commit **6873bf12**, with its older
proof of Lemma 3 and its older checker. A separate agent of the same model family as the author
read this note against its cited sources, with the task of finding errors. It is an AI review and
it shares blind spots with the author. It found no blocking error. It re-derived Lemmas 1, 2 and 4
and Theorems 1–5 by hand, given the packets and Lemma 3. It checked each replacement in Lemma 3,
taking (10.20), the decay of the covariance and the component expansion as given.

It found two gaps. In Lemma 1 (a) a condition on $b_q$ was missing. In Lemma 3 the text cited
components (4) for cumulants of all orders and stationary §2 for the tree tags, and neither
citation covers what is needed. Both arguments are now written out in §4. The agent re-read the
changed parts and asked for the corrections made here, among them the two branches of the
predictor. In a linear abelian model of its own in three dimensions a predictor whose averaging
set depends on the tag changes the law of the curl by an amount of order one, while a change of
the trees alone does not. It calls Lemma 3 the weakest point. The title, the introduction, the
first and last items of §8, the conditions $d\ge3$ and $q\ge s_0$, the sources for the covariance
and for the two rescalings, the error of the propagators, the real polarization in (22), the
condition $\alpha\ne\beta$ and the description in §9 were also changed after its report.

With its own programs it tested (16) and the signs in (7) with odd labels and products of both
kinds of fields, a model in two variables with unmarked cubic and quartic vertices, in which every
correction through first order in $g$ carries a factor $g$, the recursions of §§2–3 for $q$ up to
$10^4$, the conservation of $S$, and the contact of Theorem 5 by a flux integral. It made 29
changes to the checker. On the present version 26 are caught. The others are an averaging
exponent, an equivalent change of the gauge fixing weight, and a constant in the choice of $K$. It
did not read the November manuscript, and took the theorems of the packets and their November
inputs as given. It did not judge a grade.

**A second reading, by another model family.** OpenAI Dot read the commit **6873bf12** of this
note and asked for changes before integration. That review is also an AI review. It confirmed the
pins and ran the checker. Its points and the changes are:

* The kernels of the whole lattice join forms that are disconnected in the gas. The sum of these
  chains is now estimated in (14a)–(14b), uniformly in the period and for each of the at most
  $C_k$ orders of the forms.
* The flat step does not preserve forms of bounded support, and coefficients of curls are not
  unique. Model forms now have exponentially weighted coefficients in the axial coordinates,
  (12a)–(12c), and (13a) shows that the rate is kept. The end of §6 uses the second bound in
  (12c).
* The independence of the tree tag was argued with transverse fields and a remark on predictors
  along tree paths. The remark is withdrawn. The proof now compares two slices directly for the
  full law, and uses only that the minimizing predictor has no tag and is covariant.
* $|\sigma_q|\to1$ does not give $\sigma_q\to1$. Theorem 5 now keeps the phase, and so do the
  introduction and Theorem 4.
* Theorem 3 now names the planes and says that each rank uses finitely many labels. §8 says that
  the pole of the smoothed letters is not a residue of elementary or measured fields.

The changed §4 has not yet been read again by that reviewer.

**The present §4.** A new agent of the author's family read the changed text, §§4–7, against the
cited packets. It found one false statement. The terms of $\mathcal CP$ were supported in full
balls, and the cover of a ball grows like the fourth power of its radius. So the first bound in
(12c) failed for coefficients with exponential tails. The supports are now neighborhoods of the
axial paths. It also asked for the remainder of the letter kernels in (14a), for the reason why
powers of $|\xi|$ are paid, and for a sharper test of (13a), which had passed with rates that are
too large. With these changes it accepts (12a)–(14c), Lemma 4 for unbounded forms, (17)–(19), (24)
and Theorem 3, given the packets. It did not read the November manuscript and did not derive
Lemmas 1 and 2 again.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
