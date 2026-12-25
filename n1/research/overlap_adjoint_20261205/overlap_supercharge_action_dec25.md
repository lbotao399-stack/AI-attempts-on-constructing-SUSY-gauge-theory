# The action of the conserved supercurrent on local fields, and its normalization

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E12.2, E11 and E13.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 25 December 2026 UTC.
Input main **48585338**. Use
[the short-distance note](overlap_short_distance_dec25.md),
blob **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**,
[the step note](overlap_composite_step_dec25.md),
blob **00e1f47fca40616f1b903db9a731aa1e24dd7e00**,
[the products note](overlap_composite_products_dec25.md),
blob **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**,
[the supercurrent note](overlap_supercurrent_separated_dec25.md),
blob **c7243f773b7215c5e43a3654569860108ad099b8**,
[the volume note](overlap_antiperiodic_volume_dec25.md),
blob **d0b834d5678f515f8feec873a7cf4d8c76e14f85**,
[the note on translations](overlap_antiperiodic_states_dec25.md),
blob **29703740ecaae04097e2ee4d223ae7b8436f0ae7**,
[connected (1)–(3)](overlap_division_connected_dec24.md),
blob **410a60374454c009fc491f795d845805283f7f17**, and
[inverse (1)–(2)](overlap_division_inverse_dec24.md),
blob **f12ef0115a40495304f9fa842698258455c299b8**.

The supercurrent note gives a current whose divergence vanishes at separated points. So its flux
through a small surface around a field does not depend on the surface. We show here that this
flux acts on the bilinears and on the currents as a linear map from local fields to local fields,
up to fields that vanish at separated points. The values are again renormalized fields of the
products note, and the identities are exact in the four-space functional.

The flux of the minus current on the plus current is then a tensor of dimension four, conserved
at separated points. Its own flux is the sum of the two iterated fluxes. On the two scalar
bilinears with letters of equal chirality, this sum is a nonzero number times the derivative. So
the tensor, divided by this number, generates the translations of these bilinears:
$$
   \omega_\infty\big(\mathcal T_{\mu\nu}(\partial_\mu f)\,B(g)\,W\big)=\omega_\infty\big((\partial_\nu B)(g)\,W\big)
$$
if $f=1$ near $\operatorname{supp}g$ and $W$ lies away from $\operatorname{supp}f$. This fixes the
normalization of the current by a transformation law.

The result is conditional on the packets cited and on their November inputs. Spin is
antiperiodic on all four axes. No grade is changed here.

## 1. Setting

**Fields.** For $v\in V_3$, $V_{7/2}$ or
$$
        \mathcal V=V_3\oplus V_4\oplus(V_3\otimes\mathbb R^4) \tag{1}
$$
let $O(v;g)$ be the renormalized field of the products note with the reading $v$ at level zero.
The last summand is the bilinear with the profile $\rho_0\partial_\mu g$. For a product of fields
with even $O(v;g)$ we use the connected value
$$
  \omega^{\rm c}(O(v;g)\,W)=\omega_\infty(O(v;g)\,W)-\omega_\infty(O(v;g))\,\omega_\infty(W), \tag{2}
$$
In a product of several fields a bracket marks the group that takes the place of $O(v;g)$ in (2).
A *word* $W$ is an ordered product of labels of the three kinds with $C^\infty$ profiles of
compact support, and of an auxiliary word of the volume note, with its buffer. It is *separated*
from a compact set if all its supports and reads have a positive distance from it. Two words are
separated if their supports are.

**Null fields.** Let $\mathcal N$ be the set of all $v$ such that (2) is zero for all $g$ and all
$W$ separated from $\operatorname{supp}g$. It is a subspace of each of the three spaces. A coset
in $\mathcal V/\mathcal N$ or $V_{w}/\mathcal N$ is what we can identify from separated points.
Examples of null fields come from the equations of motion and from kinematic identities. Both
occur in §5.

**Currents.** Let $J_{\mu\alpha}=J^{u_\infty}_{\mu\alpha}$ be the conserved current of Theorem 4
of the supercurrent note for plus output spin $\alpha$. It has charge $-1$. Let
$\bar J_{\mu\dot\alpha}$ be the one for minus output spin, with charge $+1$. For every
$f\in C_c^\infty$ and every $W$ separated from $\operatorname{supp}f$
$$
      \omega_\infty(J_\mu(\partial_\mu f)\,W)=0,\qquad
      \omega_\infty(\bar J_\mu(\partial_\mu f)\,W)=0 . \tag{3}
$$

**Flux.** Let $O(v;g)$ be a bilinear or a current. Take $f\in C_c^\infty$ equal to one near
$\operatorname{supp}g$, and $W$ separated from $\operatorname{supp}f$. Put
$$
      X_\alpha(v,g;W)=\omega^{\rm c}\big([J_{\mu\alpha}(\partial_\mu f)\,O(v;g)]\,W\big). \tag{4}
$$
Here $\operatorname{supp}\partial_\mu f$ and $\operatorname{supp}g$ are disjoint, so only the
functional at separated points enters. If $f'$ is another choice, $f-f'$ vanishes near
$\operatorname{supp}g$ and near $W$. So (4) does not depend on $f$, by (3) with the words
$O(v;g)W$ and $O(v;g)$. Hence $X$ is defined for all $W$ separated from $\operatorname{supp}g$,
and it is linear in $g$.

**A remark on (14a) of the short-distance note.** The theorems of that note are used here. OpenAI Dot
asked for one more sentence in its §4, and we give it here, so that the note itself stays as it is
pinned by others. The letters and the lift are cut there in the total connected length $\Lambda$ of
a term, and not in the distance of its ends. This is one condition on the whole path and not a cut
of each row. The number of labels is fixed, so the path has finitely many factors, and if
$\Lambda>c_Lb_s$ one of them is long. Split the spare weight $e^{-\eta\Lambda}$ into
$e^{-\eta c_Lb_s/2}$ and a part that still sums each factor. So the remainder is at most
$C_Le^{-c_Lb_s}e^{-2\kappa_0d}$ at all distances $d$, with smaller $\kappa_0$ and $c_L$, by the
tails in linear §3 and stationary §3. This is what (14a) uses.

## 2. The pair as one local field

Fix $w=3$ or $\frac72$, a unit vector $v\in V_w$, $g\in C_c^\infty$ and $W$. Let
$\phi,\chi\in C_c^\infty(\mathbb R^4)$ with $\sum_{k\in\mathbb Z^4}\chi(\cdot-k)=1$ and $\phi=1$
near $\operatorname{supp}\chi$. For a level $q$ and $x\in a_q\mathbb Z^4$ put
$$
     f_x(y)=\phi((y-x)/a_q),\quad \chi_x(y)=\chi((y-x)/a_q),\qquad
   X(v,g;W)=\sum_x\omega^{\rm c}\big([J_\mu(\partial_\mu f_x)\,O(v;\chi_xg)]\,W\big) . \tag{5}
$$
This holds for all $q\ge q_0(g,W)$, by linearity and independence of $f$. The error estimate below
is made for the right side at finite $N,d$, with the fixed vector $u_\infty$ in $J$. There (3) is
not used.

**Sizes.** Let $\varepsilon=\frac1{100}$. By inverse (2) and (10)–(12) of the step note the arrays
of $J$ and $O(v)$ at a level $s\ge q$ are the columns applied to $\mathcal L_{s,q}$ and to vectors
of size at most $CL^{-(\frac12-\varepsilon)q}$ and $CL^{-(4-w-\varepsilon)q}$. The derivative in
(5) costs $a_q^{-1}$. So the pair has the size
$$
                 P_q=L^{-(\frac72-w-2\varepsilon)q} \tag{6}
$$
in the normalization of Lemma 1 of the short-distance note. We use its scale polynomials $p_q$,
its norms, and the test norm (5) of the step note with $\rho_s$ for $s<q$.

**One array.** Let $A_s^o(x)[g]$ be the array of the two labels $J(\partial f_x),O(v;\chi_xg)$ at
the root $o$ of level $s$. Here $f_x$, $\chi_x$ and the vectors are fixed, and $g$ is a
**variable**. So an entry is a linear functional of one profile $g$. For $s\le q$ put
$$
                          K_s^o[g]=\sum_{x\in a_q\mathbb Z^4}A_s^o(x)[g] . \tag{7}
$$
This is an array with **one** label and one profile $g$. It is covariant under translations by
$a_s\mathbb Z^4$, because $a_q\mathbb Z^4\supset a_s\mathbb Z^4$. An entry reads $g$ on the
descendants of its support only.

**Its norm.** The cost of an entry is the supremum over all $g$ of norm at most one at its level,
taken inside the sum over entries, as in §5 of the step note. The same rule holds for scalars. For
$s\le q$ the norm of $g$ is (5) there, with $\rho_s=L^{-\nu s}$. For $s\ge q$ it is the same
expression with $\rho'_s=b_qa_qL^{-\nu(s-q)}$, as in the proof of Lemma 1 (a) of the
short-distance note. It is written $\|g\|'_s$. We use four facts.

* *Above $q$.* Since $\rho'_s\le b_qa_q$, one has $\|\chi_xg\|'_s\le Cb_q^5\|g\|'_s$, and
  $\partial_\mu f_x$ has norm at most $Ca_q^{-1}b_q^5$. The arrays of $O(v;\chi_xg)$ are the
  columns evaluated at $\chi_xg$. So Lemma 1 (a) there holds with the supremum over $g$ inside. In
  (b) the profile $\chi_xg$ is supported in $\operatorname{supp}\chi_x$ for every $g$, so the
  lower bound on the cover does not depend on $g$.
* *One step.* The numbers $\rho_s$ and $\rho'_s$ increase when $s$ decreases. So a function of
  norm one at the output level has at most norm one at the input level. In a product of arrays
  only the factor that contains the second label depends on $g$. Hence the bounds of connected
  (2)–(3) hold with the supremum over $g$ inside, by Lemma 3 (a) of the step note.
* *At $q$.* Here $\rho'_q/\rho_q=a_0b_qL^{-q/10}\le1$ for $q\ge q_1$, where $q_1$ depends on the
  packets only. So $\|g\|'_q\le\|g\|_q$, and the cost at level $q$ for the norm with $\rho_q$ is
  at most the cost for the norm with $\rho'_q$.
* *Below $q$.* The functions $f_x$ and $\chi_x$ are now part of the array and are not tested
  again. Only the absolute bounds of a step are used in Lemma 1 (c) there, and $g$ is tested with
  $\rho_s$. One has $a_q\le a_s\le b_sa_s\le C\rho_s$ by tests (1).

In this norm
$$
        K_s=T_sK_{s+1}+B_s,\qquad |K_q|\le p_qP_q,\qquad |B_s|\le p_qP_q\,L^{-\frac95(q-s)}\quad(s<q). \tag{8}
$$
Here $T_s$ includes the sum over children. The bound on $K_q$ is Lemma 1 (b) of the short-distance
note and the third fact. The number of $x$ with a nonzero entry at a root is at most $p_q(1+n)^4$
on a support of cover $n$. The forcing $B_s$ is the sum over $x$ of the connected products of the
array of $J(\partial f_x)$ with that of $O(v;\chi_xg)$. By Lemma 1 (c) there **each** of the two
arrays supplies its own factor $L^{-29(q-s)/10}$ in the total norm. The number of $x$ is at most
$CL^{4(q-s)}p_q(1+n)^4$, and $2\cdot\frac{29}{10}-4=\frac95$.

**Readings.** If $w=3$ the array (7) is odd, and $\mathcal P=P_{7/2}(1)$,
$\mathcal D_s=D^{(7/2)}_s$. If $w=\frac72$ it is even, and $\mathcal P,\mathcal D_s$ are those of
(10) of the step note for one label, on the space (1). They are the values at $g=1$ and, in the
even case, at $g=\ell_\mu$, with $\ell_\mu(y)=(y-z)_\mu/\rho_s$ for the root at $z$. By covariance
they do not depend on the root. Let $Q_q=K_q-\mathcal D_q[c_q]$ with $\mathcal PQ_q=0$, and for
$s<q$
$$
   z_s=(\mathcal P\mathcal D_s)^{-1}\mathcal P(T_sQ_{s+1}+B_s),\quad
   Q_s=T_sQ_{s+1}+B_s-\mathcal D_s[z_s],\quad c_s=L^4\mathcal M_sc_{s+1}+z_s . \tag{9}
$$
Then $K_s=\mathcal D_s[c_s]+Q_s$. Lemma 4 of the step note is a statement on linear functionals of
a variable profile, with the supremum inside. So it applies to $Q_{s+1}$, and $T_s$ costs at most
$CL^{-2/5}$ on arrays with $\mathcal P=0$, after the sum over $L^4$ children. So
$$
            |Q_s|+|z_s|\le p_qP_q\,L^{-\frac38(q-s)}\qquad(s<q) . \tag{10}
$$
Put
$$
    v_q=c_0=\mathcal L_{q,0}^{-1}c_q+\sum_{0\le s<q}\mathcal L_{s,0}^{-1}z_s,\qquad
    c_s-\mathcal L_{s,0}v_q=-\sum_{0\le t<s}\mathcal L_{s,t}z_t . \tag{11}
$$
Both equations follow from $c_s=\mathcal L_{q,s}^{-1}c_q+\sum_{s\le t<q}\mathcal L_{t,s}^{-1}z_t$.
In particular $|\mathcal L_{q,0}v_q|\le p_qP_q$. The arrays of the field $O(v_q;g)$ are
$\mathcal D_s[\mathcal L_{s,0}v_q]$. By (12) of the step note the difference
$$
        \Delta_s=K_s-\mathcal D_s[\mathcal L_{s,0}v_q]\quad\text{satisfies}\quad
                  |\Delta_s|\le p_qP_q\,L^{-\frac13(q-s)}\qquad(0\le s\le q). \tag{12}
$$

So below the scale $q$ the pair differs from one renormalized field by an array that is small at
level zero. The field has the profile $g$ itself, and nothing has to be moved to a point.

**One vector for all $g$ and $W$.** The numbers $c_q$ and $z_s$ are readings of the functional (7)
and of $T_sQ_{s+1}+B_s$. No particular $g$ enters, and no label of a word $W$ has been used. So
$v_q$ depends on $q,v,\alpha$, the functions $\phi,\chi$, the cutoff and the period only, and it
is linear in $v$. The estimates (8), (10) and (12) are uniform on $\|g\|_s\le1$ inside the
entries. From here on $g\in C_c^\infty$ and $W$ are fixed. By Lemma 3 (c) of the step note
$\|g\|_s\le C_g$ for all $s\ge0$, and $\|g\|'_s\le C_g$ for $s\ge q$. So the evaluated arrays obey
the same bounds with a factor $C_g$.

**Lemma 1.** *For $q\ge q_0$ and all selected periods $d$ with $d\ge d_0(g,W)$*
$$
  \Big|\sum_x\omega_d^{\rm c}\big([J_\mu(\partial_\mu f_x)O(v;\chi_xg)]W\big)-\omega_d^{\rm c}\big(O(v_q;g)W\big)\Big|
         \le C_{g,W}\,L^{-\frac15q} \tag{13}
$$
*with $C_{g,W}$ independent of $q$ and $d$. The vector $v_q$ does not depend on $g$ or $W$. The
same holds for $\omega_\infty$ with a limit of $v_q$ at fixed $q$, on one subsequence for all
$q,g,W$.*

*Proof.* This is the proof of Theorem 2 of the short-distance note with a new weight. Let $S_q$ be
the sum over $x$ and over all steps of the scalars of the pair, a number that is linear in $g$,
and
$$
     \mathcal Y=\Big(\sum_xJ_\mu(\partial_\mu f_x)O(v;\chi_xg)-S_q-O(v_q;g)\Big)W .
$$
There are at most $CL^{4q}$ points $x$, and the scalars of one pair sum to at most $p_qP_q$ by
Lemma 1 of the short-distance note. So $|S_q|\le CL^{4q}p_qP_q$ uniformly in $N$ and $d$. We may
assume that $W$ has definite parity. Take cells of a fixed side $\ell$, so large that all supports
for $q\ge q_0$ lie in one cell at distance at least $\delta_0$ from the faces, and that $g$ and
$W$ have distance at least $4\delta_0$. Put the image of $\mathcal Y$ in **every** cell. By §6 of
the products note the images of $S_q$ and $v_q$ are the scalar and the reading of the image. In a
cell $c$ the labels are those of $W$, the pairs $J_x,O_x$, and one label $\Phi$ for $O(v_q;g)$.
The value is multilinear. For each cell one takes the sum over $x$ of the coefficient of $J_xO_x$,
minus $S_q$, minus the coefficient of $\Phi$.

For $w=3$ the lifts are those on $V_{7/2}$, and (12) holds as well.

*Above $q$* use the bounds of Lemma 1 of the short-distance note for the pair and for $\Phi$
separately, with the weight $(p_qP_q)^{-1}$ for each of them, a small factor $r=r_0/p_q$ and
$L^{-4\delta(s-q)}$ for each label. The number $r_0$ is fixed below and does not depend on $q$.
*At and below $q$* combine them: the label set $\{\kappa_c\}$, which stands for the pair minus
$\Phi$, has the array (12). Use the weights
$$
   \Lambda_s=\frac{L^{\frac14(q-\max(s,s_0))}}{p_qP_q}\ \text{ for }\kappa_c,\qquad
   \Lambda'_s=\big(\Lambda_sL^{4(q-\max(s,s_0))}\big)^{1/2}\ \text{ for }J_x\text{ or }O_x\text{ alone}, \tag{14}
$$
a factor $r$ for each label, and $r^3$ for $\kappa_c$. The value is multilinear in $J$ and $O$, so
we may scale both to the size $P_q^{1/2}$. On $\{\kappa_c\}$ the weighted array decays like
$L^{-(q-s)/12}$. For $J_x$ alone it decays like $L^{-(\frac{29}{10}-\frac{17}8)(q-s)}$. The labels
of $W$ have bounded arrays, or arrays that grow at most like $L^{s/10}$, and we give them the
radii (14) of the products note.

*Unions.* If two sets with $J_x$ and $O_x$ join in one cell at a level $s_0\le s\le q$, the sum
over $x$ has at most $CL^{4(q-s)}p_q(1+n)^4$ terms. A spare unit of cover pays $(1+n)^4$. The rest
is
$$
     r^3\Lambda_s\cdot CL^{4(q-s)}p_q=(Cp_qr)\,(r\Lambda'_s)^2\le(r\Lambda'_s)^2
$$
if $r_0$ is small. So the weight of a union is at most the product of the weights, after this sum.
The same count covers the step from the pairs above $q$ to $\kappa_c$. The number of $x$ in a cell
is also at most $CL^{4q}$. So for a set that meets several cells the excess is at most $CL^{4s}$
for each cell, without a power of $1+n$. For $s<s_0$ it is at most $CL^{4s_0}r$ for each cell, and
this is less than one if $r_0$ is small, depending on $s_0$.

A set that contains labels of two cells, or $\kappa_c$, $J_x$ or $O_x$ with a label of $W$, meets
sets at distance at least $\delta_0$. By (13) of the products note its cover is at least
$c_0(m-1)L^{19s/20}$ for $m$ such sets. For $s\ge s_0$ this pays the change of all weights in one
step, the excess $CL^{4s}$ for each cell and the factors in (11) of the short-distance note, with
$s_0$ independent of $q$. Above $q$ the two parts of such a set are bounded separately, by
$e^{-cL^{19s/20}}$, which is less than any power of $L^{-q}$ for $s\ge q$. Below $s_0$ the weights
are constant and finitely many steps with bounded constants remain. So the recursion closes as
there.

The scalar of $\{\kappa_c\}$ is subtracted exactly, by the choice of $S_q$ and since the scalar of
the single label $\Phi$ is fully subtracted. The scalars of label sets of $W$ in one cell cost a
constant for each cell, by (10) of the products note. All others have the cover bound. In the
density at level zero each cell contributes either $\kappa_c$, or a pair $J_x,O_x$ in different
sets with a sum over at most $CL^{4q}$ points $x$. In both cases the factor is at most
$C_{g,W}\Lambda_0^{-1}\le C_{g,W}p_qP_qL^{-q/4}$. The powers of $1/r$ are in $p_q$. For $w=3$ and
$w=\frac72$ (6) gives $P_q\le L^{q/50}$. So the value of the filled torus is at most
$(C_{g,W}L^{-9q/40})^{\#\text{cells}}$.

*The cutoff limit.* For fixed $q$ the vectors $v_q$ are bounded uniformly in $N,d$. Take them for
a basis of the spaces $V_w$, all $\alpha$ and both chiralities. These are finitely many vectors
for each integer $q$. By a diagonal choice one subsequence of cutoffs serves all $q$ and all
selected periods, and then one subsequence of periods serves all $q$. We pass to it once. For
given $g$ the numbers $S_q$ are bounded too and converge on a further subsequence. This choice has
no effect, since $S_q$ cancels below. The chessboard estimate (6) of volume holds for the cutoff
limit, and applies to the limit of $\mathcal Y$. It gives
$|\omega_d(\mathcal Y)|\le C_{g,W}L^{-9q/40}$. The same bound with $W=1$, multiplied by
$\omega_d(W)$, is subtracted, and $S_q$ cancels. This is (13). $\square$

## 3. The flux on a field is a field

**Theorem 1.** *There are unique linear maps*
$$
     \mathsf Q_\alpha,\ \overline{\mathsf Q}_{\dot\alpha}:\quad V_3/\mathcal N\to V_{7/2}/\mathcal N,\qquad
                      V_{7/2}/\mathcal N\to\mathcal V/\mathcal N \tag{15}
$$
*such that for all $v$, all $g$, all $f$ equal to one near $\operatorname{supp}g$ and all $W$
separated from $\operatorname{supp}f$*
$$
 \boxed{\ \omega^{\rm c}\big([J_{\mu\alpha}(\partial_\mu f)\,O(v;g)]\,W\big)=\omega^{\rm c}\big(O(\mathsf Q_\alpha v;g)\,W\big)\ }
        \tag{16}
$$
*and the same with $\bar J,\overline{\mathsf Q}$. There is no remainder.*

*Proof.* Let $V$ be the target space. For a separated pair $(g,W)$ the function
$\ell_{g,W}(v')=\omega^{\rm c}(O(v';g)W)$ is linear on $V/\mathcal N$. By definition of
$\mathcal N$ these functions separate the points of this finite-dimensional space, so finitely
many of them form a basis of its dual. By (5) and Lemma 1 for $\omega_\infty$
$$
                X(v,g;W)=\ell_{g,W}(v_q)+O_{g,W}(L^{-q/5})\qquad\text{for all }q\ge q_0(g,W),
$$
and the left side does not depend on $q$. The vectors $v_q$ are the same for all pairs $(g,W)$. So
finitely many pairs show that $v_q$ converges in $V/\mathcal N$. Let $\mathsf Qv$ be the limit.
The equation holds in the limit for **every** pair $(g,W)$. This is (16). It determines
$\mathsf Qv$, so $\mathsf Qv$ is linear in $v$. Let $v\in\mathcal N$. The words
$J_\mu(\partial_\mu f)W$ and $J_\mu(\partial_\mu f)$ are separated from $\operatorname{supp}g$. So
in the left side of (16) one may replace $O(v;g)$ by the number $\omega_\infty(O(v;g))$, and the
rest is zero by (3). $\square$

*Remarks.* 1. The vectors $v_q$ need not converge in $V$, and they do not have to be bounded a
priori. For $w=\frac72$ the bilinear part of $c_q$ alone can grow like $a_q^{-1}$ in the
normalization at level zero. The theorem says that all such terms cancel up to null fields. The
reason is the exact conservation (3).

2. The number $\omega_\infty(J_{\mu\alpha}(\partial_\mu f)O(v;g))$, which (16) leaves out, is
$m_\alpha(v)\int g$, by the invariance under translations of products of currents and bilinears
with disjoint supports. It is zero if $v$ is even, or if the product has charge two modulo four.

3. The maps commute with proper signed permutations. They have charge $-1$ and $+1$ modulo four.
For this note that $\omega_\infty$ is invariant under these permutations about the points of
$((\mathbb Z+\frac12)a_0)^4$, that $J$ and the fields $O(v)$ are covariant, and that
$\omega_\infty(W)=0$ unless the charge of $W$ is zero modulo four. So $\mathcal N$ is the sum of
its parts of charge zero, one, two and three modulo four, and it is invariant under the
permutations.

## 4. A conserved tensor

Let $e_{\mu\alpha}\in V_{7/2}$ be the vector of $J_{\mu\alpha}$, and
$$
               T_{\mu\alpha\dot\alpha}(g)=O(v_T;g)-\omega_\infty(O(v_T;g)),\qquad v_T=\overline{\mathsf Q}_{\dot\alpha}e_{\mu\alpha},
        \tag{17}
$$
for a choice of representatives. This is a sum of fields of dimension four, bilinears, and
bilinears with the profile $\partial g$, with its one-point function subtracted.

**Theorem 2.** *For $h\in C_c^\infty$ and every $W$ separated from $\operatorname{supp}h$*
$$
        \omega_\infty\big(T_{\mu\alpha\dot\alpha}(\partial_\mu h)\,W\big)=0 ,\quad\text{and in general}\quad
   \omega_\infty\big(T_{\mu\alpha\dot\alpha}(\partial_\mu h)\,W'\big)
      =\omega_\infty\big(\bar J_{\nu\dot\alpha}(\partial_\nu\bar f)\,J_{\mu\alpha}(\partial_\mu h)\,W'\big) \tag{18}
$$
*if $W'$ is separated from $\bigcup_\mu\operatorname{supp}\partial_\mu h$ and
$\bar f\in C_c^\infty$ is one near this set and zero near $W'$.*

*Proof.* Use (16) for each $\mu$ with $g=\partial_\mu h$, and $W=W'$. It gives the second equation
for connected values of the group $[\bar JJ]$. The number that is left out is
$\omega_\infty(\bar J_\nu(\partial_\nu\bar f)J_\mu(\partial_\mu h))$ times $\omega_\infty(W')$. It
does not depend on the choice of $\bar f$ near one, so take $\bar f=1$ near all of
$\operatorname{supp}h$. Then it is zero by (3) for $J$. This is the second equation. If $W'=W$ is
separated from $\operatorname{supp}h$, take again $\bar f=1$ near $\operatorname{supp}h$. The word
$\bar J_\nu(\partial_\nu\bar f)W$ is separated from $\operatorname{supp}h$, and (3) for $J$ gives
zero. $\square$

**Theorem 3.** *Let $B(g)$ be a bilinear, $f$ equal to one near $\operatorname{supp}g$ and $W$
separated from $\operatorname{supp}f$. Then*
$$
  \boxed{\ \omega^{\rm c}\big([T_{\mu\alpha\dot\alpha}(\partial_\mu f)\,B(g)]\,W\big)
         =\omega^{\rm c}\big((\{\mathsf Q_\alpha,\overline{\mathsf Q}_{\dot\alpha}\}B)(g)\,W\big)\ },\qquad
     \{\mathsf Q,\overline{\mathsf Q}\}=\overline{\mathsf Q}\mathsf Q+\mathsf Q\overline{\mathsf Q}. \tag{19}
$$

*Proof.* Let $f_1=1$ near $\operatorname{supp}f$, with $W$ separated from its support. Let $f_2=1$
near $\operatorname{supp}g$ with support in the interior of $\{f=1\}$. Then $\bar f=f_1-f_2$ is
one near the supports of the $\partial_\mu f$ and zero near $\operatorname{supp}g$. By (18) with
$W'=B(g)W$
$$
  \omega_\infty\big(T_\mu(\partial_\mu f)\,B(g)\,W\big)=\omega_\infty\big(\bar J_\nu(\partial_\nu f_1)J_\mu(\partial_\mu f)B(g)W\big)
          -\omega_\infty\big(\bar J_\nu(\partial_\nu f_2)J_\mu(\partial_\mu f)B(g)W\big) .
$$
In the first term $J_\mu(\partial_\mu f)B(g)$ is replaced by $(\mathsf QB)(g)$, by (16) with the
word $\bar J_\nu(\partial_\nu f_1)W$. Then $f_1=1$ near $\operatorname{supp}g$, and (16) for
$\bar J$ gives $\overline{\mathsf Q}\mathsf QB$. In the second term exchange the two odd factors,
whose supports are disjoint. This changes the sign. Then $\bar J_\nu(\partial_\nu f_2)B(g)$ is
replaced by $(\overline{\mathsf Q}B)(g)$, since $f=1$ near $\operatorname{supp}f_2$, and (16) for
$J$ gives $\mathsf Q\overline{\mathsf Q}B$. Each use of (16) on an even output leaves a number
times $\omega_\infty(W)$. The case $W=1$ shows that their sum is removed by the bracket in (19).
$\square$

All supports in this proof are disjoint. No coinciding points and no equal-time commutator are
used.

## 5. Null fields in the vector channel

**Lemma 2.** *For each cutoff $N$ let $Y\mapsto Y_N^o(g)$ be a linear map from a space $E$ of
dimension $m$ to even one-label arrays at the bare level, covariant, with*
$$
   |Y_N(g)|\le K|Y|,\qquad |P_4Y_N(1)|\ge\kappa|Y| ,
$$
*and $K,\kappa>0$ independent of $L$ and $N$. For each separated pair $(g,W)$ and $d\ge d_0(g,W)$
let*
$$
        \Big|\omega^{\rm c}_{d,N}\Big(\sum_oY_N^o(g)\,W\Big)\Big|\le C_{g,W,d}\,L^{-N}|Y| . \tag{20}
$$
*Then for $L$ large $\dim\mathcal N\ge m$. If $E$ is a representation of the permutations that fix
the root, $Y\mapsto Y_N$ commutes with them and all $Y_N$ have one charge modulo four, then
$\mathcal N$ contains a copy of $E$ with this charge.*

*Proof.* Expand from level $N$ as in (9), without forcing. Then
$c_N=(\mathcal P\mathcal D_N)^{-1}\mathcal PY_N(\cdot)$ and
$|Q_s|+|z_s|\le CK|Y|(CL^{-2/5})^{N-s}$. Let $v=c_0$ be the reading at level zero, so that
$\mathcal L_{N,0}v=c_N+\sum_{s<N}\mathcal L_{N,s}z_s$. The constant $B_\varepsilon$ in (12) of the
step note depends on $L$, so we do not use it here. By (8) there each factor obeys
$\|(L^4M^{(4)}_s)^{-1}\|\le2$, and the recursion in the proof of (12) then gives
$\|\mathcal L_{N,s}\|\le C2^{N-s}$ with $C$ independent of $L$. So the sum is at most
$CK|Y|\sum_{n\ge1}(2CL^{-2/5})^n\le C'K|Y|L^{-2/5}$. For $L$ large, depending on $K/\kappa$, one
has $|\mathcal L_{N,0}v|\ge c\kappa|Y|$. The map $Y\mapsto v$ is injective, and
$|Y|\le C_\varepsilon L^{\varepsilon N}|v|$. Take $|v|=1$. As in (12) the arrays of $Y$ and of
$O(v;g)$ differ at level $s$ by at most $C_\varepsilon L^{\varepsilon N-\frac13(N-s)}$. A set that
contains this difference and a label of $W$ has the cover bound (13) of the products note, which
pays every power of $L^s$ for $s\ge s_0$. So as in Theorem 3 of the supercurrent note, at a fixed
period, (20) gives $\omega_{d,N}^{\rm c}(O(v;g)W)\to0$, uniformly on the unit vectors $v$ of the
image. The images are subspaces of dimension $m$ and the Grassmannian is compact. So a limit in
$N$, and then in $d$, is a subspace of $\mathcal N$ of dimension $m$. The columns are covariant,
so $Y\mapsto v$ commutes with the permutations. All these images are isomorphic to $E$. The limit
is so too, since the character of an invariant subspace is continuous. $\square$

**The channel.** Let $B_1=X_1\cdot X_2$ and $B_2=X_3\cdot X_4$ be the bilinears with two plus and
with two minus letters. They are scalars under the double cover of the proper signed permutations.
Their charges are $+2$ and $-2$. Let $\mathcal V_{\rm vec}$ be the part of $\mathcal V$ of charge
two modulo four that transforms like the four-vector.

**Lemma 3.** *$\mathcal V_{\rm vec}$ is the sum of six copies of the vector. The part
$\mathcal N_{\rm vec}$ of $\mathcal N$ has exactly four. The quotient is spanned by the classes of
$\partial_\mu B_1$ and $\partial_\mu B_2$, which are independent.*

*Proof.* *The count.* The fields $F\cdot F$ have charge zero. The bilinears of charge two are the
scalars $B_1,B_2$, so $V_3$ contributes nothing and $V_3\otimes\mathbb R^4$ contributes
$\partial B_1,\partial B_2$. In $V_4$ there remain $K_{\alpha\beta\mu}$ with $\alpha,\beta$ of
equal chirality. The part antisymmetric in $\alpha,\beta$ is one vector. The symmetric part is
$(1,0)\otimes(\frac12,\frac12)$, or $(0,1)\otimes(\frac12,\frac12)$, and contains one more. This
is a character sum over the 384 elements.

*First relation.* Let
$\ell_{\alpha\beta\mu}(o)=h^{-2}\big(X_\alpha(o)\cdot\operatorname{Ad}U\,X_\beta(o+\mu)-(\alpha\leftrightarrow\beta)\big)$
be the link bilinear of the step note, §1. The letters anticommute, so
$K_{\alpha\beta\mu}(o)-K_{\beta\alpha\mu}(o)=\frac12(\ell_{\alpha\beta\mu}(o)-\ell_{\alpha\beta\mu}(o-\mu))$.
So for each $\alpha<\beta$ of equal chirality the array
$$
      Y^o(g)=g(a_No)\big(K_{\alpha\beta\mu}-K_{\beta\alpha\mu}\big)(o)+\tfrac12\big(g(a_N(o+\mu))-g(a_No)\big)\,\ell_{\alpha\beta\mu}(o)
        \tag{21}
$$
has $\sum_oY^o(g)=0$ identically. It is bounded, and its reading in $V_4$ is that of
$K_{\alpha\beta\mu}-K_{\beta\alpha\mu}$. The second term has the reading of
$\partial_\mu(X_\alpha\cdot X_\beta)$ on the last summand of (1). A permutation with
$\mu\mapsto-\mu$ moves the link term to the other link at $o$, so the arrays (21) alone do not
span a representation. Average them over the permutations that fix the root, with the action on
$(\alpha\beta\mu)$. The sum over $o$ is still zero, and the reading in $V_4$ is the same, because
it is covariant. The averages are the map of Lemma 2, for each of the two chiralities.

*Second relation.* Let $\alpha$ be a plus index and $\dot\beta$ a minus index, and
$$
      Y^o(g)=h^{-2}g(a_No)\,X_\alpha(o)\cdot(P_-DP_+X)_{\dot\beta}(o) . \tag{22}
$$
This is the part of charge two of $X_\alpha\cdot(DX)_{\dot\beta}$, whose other part
$X_\alpha\cdot(P_-DP_-X)_{\dot\beta}$ has charge zero. By (9b) of the supercurrent note
$DX\Psi=(D-1)C^{-1}X^\dagger\Psi$ next to the ket. Move the near $X^\dagger$ to the left. In
addition to what is said there, one bracket with $X_\alpha(o)$ occurs. It is the color trace of an
entry of $(D-1)C^{-1}$ at $(o,o)$ between opposite chiralities. This is a function $\tau_o$ of the
links without letters. It vanishes at flat links, but not in general. The far part is a label with
an exponentially small kernel, by Lemma 3 there. If $W$ has charge two modulo four, the part of
charge zero does not contribute. Neither does $\tau_o$, since the charge rule of the supercurrent
note holds at each configuration of the links, and so $\omega_{d,N}(\tau_oW)=0$. For other charges
of $W$ the expectation of (22) with $W$ is zero, and so is that of (22) alone. So (20) holds. The
row $D$ is a sum of local terms as in the supercurrent note, and its flat symbol between opposite
chiralities is $\frac{\mathrm i}2\gamma\cdot p+O(p^3)$. So $P_3Y=0$ and the reading in $V_4$ is a
nonzero multiple of $\sum_{\mu\beta}(\gamma_\mu)_{\dot\beta\beta}K_{\alpha\beta\mu}$. This is one
vector. It contains the symmetric part of $K$ with a nonzero coefficient, because $\gamma_\mu$
contracts only one of the two spin indices. For minus letters exchange the chiralities.

*Conclusion.* The readings of the four relations in $V_4$ are independent, so Lemma 2 gives at
least four copies in $\mathcal N_{\rm vec}$. It remains to see that no combination
$\partial_\mu(k_1B_1+k_2B_2)$ with $k\ne0$ is null. If it were,
$\omega^{\rm c}(O(k;\partial_\mu g)W)=0$ for all separated $g,W$. Write $k_1B_1+k_2B_2$ as a
multiple of $O^{[q]}(k_q;\cdot)$ with $|k_q|=1$ and take $W=B_j^{[q]}(g'^{(q)})$, $g^{(q)}$ as in
Theorem 1 of the short-distance note. In the limit $q\to\infty$ along a subsequence with
$k_q\to k_*$ the free two-point function of $\partial_\mu(k_*\cdot B)$ with $B_j$ would vanish for
$j=1,2$. But $\langle B_1(x)B_2(0)\rangle_0$ is a nonzero multiple of $|x|^{-6}$, and
$\langle B_1B_1\rangle_0=\langle B_2B_2\rangle_0=0$. So $k_*=0$, a contradiction. $\square$

## 6. The momentum on the scalar bilinears

**Lemma 4.** *The conserved current is unique up to a factor: for each chirality the space of
$u\in\mathbb C^2$ such that $J^u$ satisfies (3) for all $f,W$ has dimension one.*

*Proof.* Here $u$ labels the combinations of the two currents $S,T$ of dimension $\frac72$ only.
The space contains $u_\infty$. If it were $\mathbb C^2$, then for each $q$ (3) would hold for the
current $T_\mu=\sum_\nu F_{\mu\nu}\cdot\gamma_\nu X$ normalized at level $q$. In the proof of
Theorem 4 of the short-distance note this is the case $\sigma_q=0$, $\tau_q=1$. For large $q$ it
contradicts $\langle T_\mu(\partial_\mu f)W\rangle_0\ne0$. $\square$

The same line is found in §4 of [the note on the phase](overlap_current_phase_dec25.md), blob
**74ff4c73469dbef9ecc1b11e5e54a8da1c763000**. By its §5 the vector $u_\infty$ is real up to a
phase.

There is also no freedom of improvement by a polynomial field. A term
$\partial_\nu\Sigma_{[\mu\nu]}$ needs a gauge-invariant field of dimension $\frac52$, and there is
none.

**The matrix.** Put $t^\nu_{\alpha\dot\alpha}=(\gamma_\nu C^{-1})_{\alpha\dot\alpha}$. The
matrices $\gamma_\nu C^{-1}$ are symmetric, and $t^1,\dots,t^4$ is a basis of the $2\times2$
matrices. Let $U$ be the span of $B_1,B_2$. For $B\in U$ the vectors
$\{\mathsf Q_\alpha,\overline{\mathsf Q}_{\dot\alpha}\}B$ have charge two modulo four and
transform like $t^\nu$. The vector is an irreducible representation of the signed permutations. So
by Lemma 3 and Schur's lemma there is a linear map $c:U\to U$ with
$$
   \{\mathsf Q_\alpha,\overline{\mathsf Q}_{\dot\alpha}\}B=\sum_\nu t^\nu_{\alpha\dot\alpha}\,\partial_\nu(cB)\qquad\text{in }\mathcal V/\mathcal N ,\ B\in U.
        \tag{23}
$$

**Theorem 4.** *$c=a\cdot1$ with a number $a\ne0$. So for both scalars $B=B_1,B_2$, all $f$ equal
to one near $\operatorname{supp}g$ and all $W$ separated from $\operatorname{supp}f$*
$$
 \boxed{\ \omega_\infty\big(T_{\mu\alpha\dot\alpha}(\partial_\mu f)\,B(g)\,W\big)
          =a\sum_\nu t^\nu_{\alpha\dot\alpha}\ \omega_\infty\big((\partial_\nu B)(g)\,W\big)\ },\qquad (\partial_\nu B)(g)=-B(\partial_\nu g).
        \tag{24}
$$

*Proof.* $B$ has charge two modulo four, and $T$ has charge zero. So $\omega_\infty$ of $B(g)$, of
$(\partial_\nu B)(g)$ and of $T(\partial f)B(g)$ is zero, and (19) with (23) gives (24) with $cB$
in place of $aB$. It remains to study $c$. This has three steps.

*Step 1: there is one eigenvalue, and it is not zero.* Normalize at level $q$. The lifts of $V_3$
preserve $U$, so $B_i=\sum_jm_q^{ij}B_j^{[q]}$ with an invertible matrix $m_q$. By Theorem 4 of
the short-distance note $J=\Lambda_qO^{[q]}(S+o(1))$ and
$\bar J=\bar\Lambda_qO^{[q]}(\bar S+o(1))$. There $\Lambda_q>0$ and the phase is in $\sigma_q$.
Here it is included in $\Lambda_q$ and $\bar\Lambda_q$. By the proof of Theorem 3 the left side of
(24) is a difference of two products of $\bar J$, $J$, $B$ and $W$ with separated supports. Use
profiles at the scale $a_q$ and $W=B_k^{[q]}(g'^{(q)})$, $k=1,2$. Let $c_q$ be the matrix of $c$
in the basis $B_j^{[q]}$. It is similar to $c$. Theorem 1 of the short-distance note gives, after
division by common factors,
$$
      s_q\,\Big(\big\langle(\{\mathsf Q^0_\alpha,\overline{\mathsf Q}{}^0_{\dot\alpha}\}B_j)(g)\,B_k(g')\big\rangle_0+o(1)\Big)
            =\sum_{l,\nu}(c_q)_{jl}\,t^\nu_{\alpha\dot\alpha}\Big(\big\langle(\partial_\nu B_l)(g)\,B_k(g')\big\rangle_0+o(1)\Big),
        \tag{25}
$$
with $s_q=\Lambda_q\bar\Lambda_qa_q^{-1}\widehat S_q^{-2}h^{-2}$. The left side is the iterated
flux of $S,\bar S$ in the free theory. There
$$
     \{\mathsf Q^0_\alpha,\overline{\mathsf Q}{}^0_{\dot\alpha}\}B_j=c_0\sum_\nu t^\nu_{\alpha\dot\alpha}\,\partial_\nu B_j,\qquad c_0\ne0,\quad j=1,2,
        \tag{26}
$$
at separated points, with the **same** $c_0$. Indeed $S$ has minus letters and has no flux on the
minus letters of $B_2$, and $\bar S$ has none on $B_1$. So one of the two orders contributes to
each $B_j$. The remaining flux of $\bar S$ on
$(\gamma(F)C^{-1})_{\alpha1}\cdot X_2-(\gamma(F)C^{-1})_{\alpha2}\cdot X_1$ comes from the
contraction of the two curvatures. By the Clifford identity and the field equation it is a
derivative of $X_1\cdot X_2$. The exchange of the chiralities gives the other case with the same
number, since $t^\nu$ is symmetric. The checker computes the constants from the surface integrals.
The free two-point functions in (25) form an invertible matrix in $l,k$ for suitable $g,g'$. So
$$
                              s_q^{-1}\,c_q\ \longrightarrow\ c_0\,1\qquad(q\to\infty). \tag{27}
$$
The two eigenvalues of $c$ do not depend on $q$, and both are $s_q(c_0+o(1))$. So they are equal
and not zero. Hence $c=a(1+n)$ with $a\ne0$ and $n^2=0$.

*Step 2: the reflection.* Let $\Theta$ be the reflection of one axis, and $\theta$ its antilinear
action on $V_w$. It exchanges the chiralities and $\theta B_1=\zeta B_2$, $\theta B_2=\zeta B_1$
with $|\zeta|=1$. By the adjoint identity (18) of the products note $\Theta J$ satisfies (3) for
minus output, and it is covariant. So by Lemma 4 it is $\bar J$ up to an invertible matrix on the
spinor index and the reflection of the profile, and $\Theta\bar J$ is $J$ in the same sense. Apply
$\Theta$ to (19) and (23). For each $B\in U$ this gives
$\sum_\nu\bar t^\nu_{\alpha\dot\alpha}\epsilon_\nu\partial_\nu(\theta cB)=\sum_\nu\hat t^\nu_{\alpha\dot\alpha}\partial_\nu(c\,\theta B)$
modulo $\mathcal N$, where $\hat t^\nu$ is $t^\nu$ after the two matrices, and
$\epsilon_\nu=\pm1$. By Lemma 3 the derivatives are independent modulo $\mathcal N$. Compare one
entry with $t^\nu_{\alpha\dot\alpha}\ne0$. So $\theta c\,\theta^{-1}=\kappa c$ with a number
$\kappa$. Here $\theta c\,\theta^{-1}=\bar a(1+\theta n\theta^{-1})$. The eigenvalues give
$\bar a=\kappa a$, and hence
$$
                 \theta\,n\,\theta^{-1}=n . \tag{28}
$$
The reflection acts on the fields normalized at level $q$ by the same $\theta$. So (28) holds for
the matrix $n_q$ of $n$ in the basis $B_j^{[q]}$. Let $nB_1^{[q]}=p_qB_1^{[q]}+r_qB_2^{[q]}$ and
$nB_2^{[q]}=r'_qB_1^{[q]}-p_qB_2^{[q]}$. Then (28) gives $|r_q|=|r_q'|$, and $n^2=0$ gives
$p_q^2=-r_qr_q'$. So
$$
                 |p_q|=|r_q|=|r'_q| . \tag{29}
$$

*Step 3: the flux at distance one.* Let $f$ be a **fixed** function that is one near zero, with
$\operatorname{supp}\partial f$ in $\frac12\le\max|x_\nu|\le1$. Let
$F_q=B_1^{[q]}(g_1^{(q)})B_2^{[q]}(g_2^{(q)})$ with $z_q=0$ and disjoint supports in $|x|\le a_q$.
By (18) one can divide the surface into two small ones, as in Corollary 1 below. With (24), $cB$
in place of $aB$, and
$D^\nu_{jk}=\omega_\infty\big((\partial_\nu B^{[q]}_j)(g_1^{(q)})B^{[q]}_k(g_2^{(q)})\big)$
$$
     \omega_\infty\big(T_{\mu\alpha\dot\alpha}(\partial_\mu f)F_q\big)
        =a\sum_\nu t^\nu_{\alpha\dot\alpha}\big(2p_qD^\nu_{12}+r_qD^\nu_{22}-r'_qD^\nu_{11}\big). \tag{30}
$$
Here we used that products of two bilinears with disjoint supports are invariant under continuous
translations, by Theorem 1 of the note on translations. So a derivative can be moved from one
factor to the other with a minus sign, and the terms with $1$ in $c=a(1+n)$ cancel. The c-numbers
in that theorem do not occur, because the bilinears have charge two.

The left side of (30) times $h^4$ is **bounded** in $q$. Divide $\partial_\mu f$ by a finite
partition of unity $\psi_i$, so that $\psi_i$ is supported in $\pm x_\lambda\ge\frac14$ for one
axis $\lambda=\lambda(i)$ and one sign. Let $\bar f_i=1$ near $\operatorname{supp}\psi_i$, with
support in $\pm x_\lambda\ge\frac18$, and
$G_i=\bar J_{\nu}(\partial_\nu\bar f_i)J_\mu(\psi_i\partial_\mu f)$. By (16) the left side of (30)
is $\sum_i\big(\omega_\infty(G_iF_q)-\omega_\infty(G_i)\,\omega_\infty(F_q)\big)$. These words
contain currents and bilinears with disjoint supports only. So by §3 of the note on translations
the reflected form is positive at every plane orthogonal to an axis. Take the plane
$\pm x_\lambda=2a_q$. It separates $G_i$ from $F_q$, and
$$
        |\omega_\infty(G_iF_q)|^2\le\omega_\infty\big((\Theta G_i)G_i\big)\ \omega_\infty\big((\Theta F_q)F_q\big).
$$
The first factor is bounded for $q\ge q_0$ by (16) of the products note, since the supports in it
have a distance bounded below. The second is a product of four bilinears normalized at the scale
$a_q$ with separated supports in $|x|\le5a_q$. By Theorem 1 of the short-distance note $h^8$ times
it converges. The same is true for $h^4\omega_\infty(F_q)$.

By the same theorem $h^4a_qD^\nu_{12}\to\langle(\partial_\nu B_1)(g_1)B_2(g_2)\rangle_0$, while
$h^4a_qD^\nu_{11}$ and $h^4a_qD^\nu_{22}$ tend to zero. Choose $g_1,g_2,\alpha,\dot\alpha$ so that
$\sum_\nu t^\nu_{\alpha\dot\alpha}\langle(\partial_\nu B_1)(g_1)B_2(g_2)\rangle_0\ne0$. Then (30)
and (29) give $|p_q|\le Ca_q+o(1)|p_q|$. So $\|n_q\|\le Ca_q$ for large $q$. On the other hand
$n_q$ is similar to $n$ by $m_q$, a product of $q$ matrices $L^3M_s$ of inverse §1, or their
inverses, and a number. By inverse (2) each differs from a multiple of the identity by a relative
error $C/L$. So
$$
       \|n\|\le\|m_q\|\,\|m_q^{-1}\|\,\|n_q\|\le C(1+C/L)^{q}\,a_q\ \longrightarrow\ 0 .
$$
Thus $n=0$. $\square$

The second step is needed. The equation (30) contains only $p_q$ in leading order. Without (29) a
matrix $n$ with $r_q\ne0$ and $p_q=r_q'=0$ would pass.

**The tensor.** Write
$T_{\mu\alpha\dot\alpha}=a\sum_\nu t^\nu_{\alpha\dot\alpha}\,\mathcal T_{\mu\nu}$. This defines
$\mathcal T_{\mu\nu}$, since the $t^\nu$ form a basis. It does not depend on the factors in $J$
and $\bar J$. By (18) and (24)
$$
 \boxed{\ \omega_\infty\big(\mathcal T_{\mu\nu}(\partial_\mu f)\,B(g)\,W\big)=\omega_\infty\big((\partial_\nu B)(g)\,W\big),\qquad
        \omega_\infty\big(\mathcal T_{\mu\nu}(\partial_\mu h)\,W\big)=0\ } \tag{31}
$$
for $B\in U$, with $f=1$ near $\operatorname{supp}g$ and $W$ separated from $\operatorname{supp}f$
and $\operatorname{supp}h$.

**Corollary 1.** *Let $F=B^1(g_1)\cdots B^n(g_n)$ with $B^i\in U$ and disjoint supports, $f=1$
near all of them and $W$ separated from $\operatorname{supp}f$. Then*
$$
   \omega_\infty\big(\mathcal T_{\mu\nu}(\partial_\mu f)\,F\,W\big)=\sum_i\omega_\infty\big(B^1(g_1)\cdots(\partial_\nu B^i)(g_i)\cdots B^n(g_n)\,W\big),
        \tag{32}
$$
*and for $W=1$ both sides are zero.*

*Proof.* Take $f_i=1$ near $\operatorname{supp}g_i$ with disjoint supports. The function
$f-\sum_if_i$ vanishes near all $g_i$ and near $W$. So the second equation of (31) applies to it.
Then use the first for each $i$. For $W=1$ the right side is the derivative of the translation
invariant function of Theorem 1 of the note on translations. $\square$

So $\mathcal T$ is a local generator of translations on the words in the two scalars, and its flux
at infinity vanishes on these words. The relations (31) do not determine $\mathcal T$. For example
a multiple of $\epsilon_{\mu\nu\rho\sigma}\partial_\rho A_\sigma$ with a bilinear $A_\sigma$ of
charge zero is conserved identically and has no flux. The definition (17) selects one tensor
modulo $\mathcal N$.

**Corollary 2 (normalization).** *Let $\bar J$ be the image of $J$ under the reflection of one
axis, up to the fixed matrix on its spinor index. Then the condition $|a|=1$ in (24) determines
$J$ up to a phase. The number $a$ is the same for both scalars and for all $f,g,W$.*

*Proof.* If $J$ is multiplied by $\lambda$, then $\bar J$ is multiplied by $\bar\lambda$ and $a$
by $|\lambda|^2$. Use Lemma 4. $\square$

## 7. What this gives and what it does not

* **E09.** The conserved combination of the two currents $S,T$ is a prescription for the mixing,
  and it is unique up to a factor in this space of two polynomial fields. There is no polynomial
  improvement term of the same dimension. Nothing is said on other local fields. The modulus of
  the factor is fixed by (24). This is a transformation identity, and not a subtraction of a
  vacuum energy. It does not depend on the spectator $W$. The normalized current converges with
  all words of the products note and the joint list, on the subsequence chosen. The phase is a
  convention.
* **E12.2.** The contacts of $J$ with every bilinear and every current are renormalized local
  fields, by Theorem 1. The coefficients of $\mathsf Q$ and $\overline{\mathsf Q}$ are not
  computed one by one. We know the sum of their two products on $U$, and for the two scalars also
  their leading part at short distance. Contacts with the fields of dimension four are not
  treated, since they need fields of dimension $\frac92$.
* **E13.2.** The contact of $\bar J$ with $J$ is the tensor $T$, conserved by (18). We do not show
  that $\mathcal T$ is symmetric up to null fields, or identify it with the classical expression.
* **E11.** (3) is not extended to more observables. (31) adds the conservation of $\mathcal T$
  against the same words.

It does not give the following.

* Fields of dimension above four, loops outside the joint list, or nontrivial center flux.
* Any statement on $J$ and $O$ at coinciding points in the scheme of the products note. The flux
  uses separated supports. The difference between the two contacts is a choice of scheme that is
  not computed.
* That $\mathsf Q$ is a derivation on products, or a charge operator on a Hilbert space. By the
  proof of Corollary 1 the flux around several fields is the sum of the fluxes around each. But
  $\omega_\infty(\mathsf QF)$ for odd $F$ is a flux at infinity, and it is not shown to be zero.
  So nothing is said on whether supersymmetry is unbroken.
* The momentum on the four bilinears of charge zero, and on the currents. For the former
  $\{\mathsf Q,\overline{\mathsf Q}\}$ may contain other fields of dimension four. For the latter
  one needs fields of dimension $\frac92$.
* Rotations. A conserved tensor does not give them without its symmetry and a bound on the flux at
  infinity.
* The value of $a$ in the normalization at level zero, or an interaction witness.
* Uniqueness of the four-space limit. The normalization is made for each limit functional.
* Thermal spin.

## 8. Finite check

    python3 -I -B -W error check_overlap_supercharge_action_dec25.py

The [checker](check_overlap_supercharge_action_dec25.py) tests the finite statements.

* The six copies of the vector in $\mathcal V_{\rm vec}$, by characters of the 384 elements of the
  double cover. The rank of the readings of the four relations, with the symbol of the overlap
  operator.
* The identity (21) for anticommuting letters and random links on a ring.
* The free fluxes of Step 1, by integrals over three-spheres of two radii. $S$ and $\bar S$ have
  no flux on the scalar with letters of the same chirality as their own. The flux on the other
  scalar is the current of Theorem 5 of the short-distance note. The second flux is a multiple of
  $t^\nu\partial_\nu B_j$. The constants are the same for both scalars and radii. For $\gamma(F)$
  with the sum over planes, the kernel $\gamma\cdot x\,C^{-1}/|x|^4$ and the gluon propagator
  $1/x^2$ they are $2\pi^2$ and $-8\pi^2$.
* The algebra of Steps 2 and 3: the solutions of (28) have $|r_q|=|r'_q|$, and (30) holds. A
  nilpotent matrix with (28) is seen by (30). One without (28) need not be.
* The function $\tau_o$ of the second relation, for the adjoint overlap operator on a small
  lattice. It is zero at flat links and varies from site to site at random links.
* The exponents in (6)–(14), and the inequality for unions after (14) with its factors $p_q$ and
  $r$. The expansion (9)–(12) and the count in Lemma 2 in a linear model with random matrices and
  saturated bounds.

It does not test Lemma 1 itself, any estimate of the packets, any limit, or an interacting
integral. The linear model has a fixed finite dimension and assumes the gains. It does not test
that $L$ can be taken large depending on $K/\kappa$.

## 9. Review

This is an AI review inside one model family, and not external refereeing. A separate agent of the
author's family read the note against the cited packets, made its own programs and changed the
checker in 36 places. It found no error that blocks a theorem. It found six gaps, which are
repaired above.

* In Lemma 1 the inequality for unions lacked a factor $p_q$. The weight $r^3$ for $\kappa_c$ and
  the count for each cell supply it. The bound on $S_q$ and the order of the limits were not
  stated.
* In Lemma 2 the choice of $L$ used a constant that depends on $L$.
* In Lemma 3 the function $\tau_o$ was called a number. The reviewer computed it on a small
  lattice and found that it depends on the links. The conclusion holds by the charge rule. The
  arrays (21) had to be averaged.
* In Theorem 1 the case $v\in\mathcal N$ needs (3).

The reviewer confirmed by independent programs the multiplicities, the free fluxes on cubes
instead of spheres with $c_0=-16\pi^4$ in the normalization of §8, the identity (11) in exact
arithmetic, (28), (29) and (30). It read the repaired places again and accepts them. Not checked
are the November inputs, the proofs inside the packets, Lemma 3 of the short-distance note, and
the independence of $L$ of the constants $K,\kappa$ for (22), which is taken from the supercurrent
note.

The author's own run of 28 deliberate changes of the final checker leaves one that is not caught.
It is an equivalent change of a random sign.

The short-distance note was changed after this review, in its Lemma 3 and in the phase of its
Theorem 5. The statements used here are its Lemma 1 and Theorems 1, 2 and 4, and they are
unchanged up to that phase.

**A reading by another model family.** OpenAI Dot read the commit **b5de75a8**. That is also an AI
review. It confirmed the pins, ran the checker and recomputed the exponents of §2. It found the
arguments of Step 3 of Theorem 4 consistent. It asked for one repair before integration. The
estimates (7)–(12) were written for evaluated arrays at a fixed $g$, and this does not give one
vector $v_q$ for all $g$ and $W$. The paragraphs on the norm and on the one vector, the remark
that each array supplies its own decay, the choice of the subsequence and the limits on uniqueness
follow its request. It then read the commit **6c25f661** and accepts the repaired §2, in the scope
of this note. It asked that the short-distance note stay byte for byte as published, because others
pin it. So the sentence on the total length is now the remark at the end of §1 and not a change of
that note.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
