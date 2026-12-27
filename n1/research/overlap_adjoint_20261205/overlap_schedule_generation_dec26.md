# On the common schedule the 30 lowest fields generate the local fields of every dimension

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D12, F05, F06 and F09.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **6ae6b4f507fba4edf9b86fd8b929355341650699**. Use

* [Common §1](overlap_schedule_common_dec26.md), blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
* [Integration §§1–4](overlap_schedule_step_dec26.md), blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
* [Columns §§1–4](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
* [Products §§1–5](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
* [Reflection §§4–5](overlap_schedule_reflection_dec26.md), blob **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**,
* [Limits §§1–5](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Translations §§3–4](overlap_schedule_translations_dec26.md), blob **5f988c639db34254db83b538ce41e709b3d2a66e**,
* [Fields §§1–3](overlap_fields_all_dimensions_dec25.md), blob **62a24320746e84e9a011578754baed6f9886bbbd**,
* [Schedule short distance](overlap_schedule_short_distance_dec26.md), blob **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**,
  here called *Short*,
* [Schedule field equations, Theorem 1](overlap_schedule_field_equations_dec26.md), blob
  **674823e519b703f01a1f50f78ac91f3258a65b38**,
* [Older fields §5](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**, and
  only for Corollary 2
* [Forward cone](overlap_forward_cone_dec26.md), blob **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**, and
* [Rotations](overlap_rotations_dec26.md), blob **85f13a2f3805d247d5966581607b14f31523f1a6**.

The common schedule has the gauge-invariant local fields of every dimension. Little is known about those of dimension
five and more. Here they are reduced to the lowest ones.

* A local field of dimension $w\ge5$, applied beside any words of local fields, is a limit in norm of combinations of
  products of fields of dimension **less than** $w$ at short distances (Theorem 1). At the scale $a_q$ of the
  distances the error is a power of $a_q$.
* So the words of the $30$ fields of dimension $3$ and $\frac72$ are dense in the state space of all local fields
  (Theorem 2). In particular this space has no more vacuum vectors than the one of the $30$ fields.
* If the vacuum energy of the older functional is zero, its Hamiltonian and momentum with $H\ge|\mathbf P|$, its
  supercharges and its unitary representation of the Poincaré group act on this space (Corollary 2).

The older generation notes stop at dimension five, since the older integration has no other fields. They compare
coefficients of a few fields one by one. Here one argument is used in all dimensions. Products of two thin fields are
renormalized by thin fields of dimension at most $w$, such that the remainder has the decay of a field of dimension
$w+1$ (Lemmas 1, 3 and 4). The coefficients of the fields of dimension $w$ are those of free fields up to a small
error (Lemmas 2 and 3). In the free theory they span everything (Lemma 5). Dimension $\frac92$ is excluded there: the
color-odd $\epsilon XXX$ has no such coefficient. It is taken from Older fields.

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes.
$m=0$. No grade is changed here.

## 1. Statement

Let $\omega_\infty$ be the functional of Short §1, with a separate field for each vector of $V_w$ in every dimension
$w$, and with the scalars corrected for translations. It is $\omega_2$ of Older fields. A *field of dimension $w$* is
$O(v;f)$ with $v\in V_w$ and $f\in C_c^\infty(\mathbb R^4)$. Here $V_w$ is the space (2) of Fields. For
$V=(v_{w,\gamma})$ in the space $\mathcal V_{\bar w}$ of Short §1 the field $O(V;f)$ is a sum of fields of dimension
$w\le\bar w$ on derivatives of $f$. A *word* is a product of such fields with supports at positive distances from each
other. $\mathcal H$ is the closed span of the classes $[F]$ of the words $F$ with supports in $x_4>0$, in the
reflection positive form $\omega_\infty((\Theta F)G)$.

**Theorem 1.** *Let $w\ge5$, $v\in V_w$, and let $\mathcal U$ be an open neighborhood of $\operatorname{supp}f$ with
compact closure in $x_4>0$. Let $W_1,\dots,W_n$ be words of local fields of any dimensions, with supports in $x_4>0$
at positive distances from $\mathcal U$. For large interior levels $q$ there are linear combinations $E_q$ of $1$ and
of words with supports in $\mathcal U$, of at most four fields, all of dimension **less than** $w$, with*
$$
        \max_i\big\|\,[\,O(v;f)\,W_i\,]-[\,E_q\,W_i\,]\,\big\|\le C\,M_{0,q}^{-4/5},\qquad M_{0,q}=a_0/a_q .                         \tag{1}
$$

**Theorem 2.** *(a) Let $v\in V_w$ for any $w$, and let $f,\mathcal U,W_i$ be as in Theorem 1. For each $\epsilon'>0$
there is a linear combination $E$ of $1$ and of words with supports in $\mathcal U$ of fields of dimension at most
$\frac92$ such that $\|[O(v;f)W_i]-[EW_i]\|<\epsilon'$ for all $i$.*

*(b) $\mathcal H$ is the closed span of $1$ and of the words of the $30$ fields $V_3$, $V_{7/2}$. The six bilinears
and the images of the older conserved currents are enough.*

The theorems hold for every choice of the sequences in the construction of $\omega_\infty$, on a schedule that obeys
the requirements of the notes used and the one in §2.

*Proof of Theorem 2 from Theorem 1.* (a) Let $w\ge5$ be the largest dimension that occurs in a combination of words.
Take one label of dimension $w$ in one of the words and apply Theorem 1 to it, beside the products of the other labels
of this word with the $W_i$, in a small neighborhood of its support. The new words have one label of dimension $w$
less, and otherwise labels of lower dimension. Dimensions are multiples of $\frac12$. So after finitely many steps all
are at most $\frac92$. (b) Let $F$ be a word. Apply (a) to its labels one after the other, each time beside the
combinations and labels that remain. So $[F]$ is in the closed span of the words of fields of dimension at most
$\frac92$. This is the space $\mathcal H_2^{\le9/2}$ of Older fields, and the words of the $30$ fields, or of the
fewer ones named, are dense in it by Theorem 3 there. $\square$

In Theorem 1 the words $W_i$ are arbitrary. This is why the induction is not circular: the fields of lower dimension
need not be approximated beside $W_i$ in the same step. In (b) the approximating words depend on the vector.

## 2. Constants and thin fields

**The plane.** $\omega_\infty$ is invariant under all translations of $\mathbb R^4$. So in the proof of Theorem 1 we
may translate $f$, $\mathcal U$, the $W_i$ and the plane of the reflection by one vector, and we do this once, here.
From now on the plane is a grid link plane $x_4=(n+\frac12)a_0$, and "$x_4>0$" means the side of it that contains
$\mathcal U$ and the $W_i$. The lattices $\Lambda_s$ are not translated.

**The schedule.** Use the notation of Short §1: the ratios $L_s$, the index $J_s$, $M_{i,s}=a_i/a_s$, the numbers
$x_s,b_s$, and
$$
   \lambda=1+\log\log x_q,\qquad P_q=e^{\lambda^3},\qquad \varepsilon_q=e^{-\lambda^4},\qquad K_q=\lceil\lambda^5\rceil .
$$
$q$ is always a large interior level. We need finitely many pre-ratio constants $C_j$ at each index $j$, for lists of
at most $j$ labels of dimension at most $j$. As in Short §1 we require $C_j\le L(j)^{1/600}$ for them. This is a
requirement of the kind in Common §1. The products of such constants that occur in one step below are finitely many
for each $j$, and we include them in the list. So with $\epsilon=\frac1{100}$ each of them is at most
$L^{\epsilon/2}$. The dimension $w$ is fixed, and $C$ depends on $w$, on the words $W_i$ and on fixed profiles, not on
$q,N,d$. It can change from line to line.

**The window.** Let $q'$ be the largest level below $q$ with $R:=M_{q',q}\ge e^{\lambda^{7/2}}$. By Short §1
$\log L\le C\lambda^{1/10}$ near $q$, so $R\le e^{2\lambda^{7/2}}$ and $q-q'\le K_q$. For each fixed $C$
$$
      P_q^C\le R^{\epsilon},\qquad R^C\big(\varepsilon_q+L^{-K_q/20}\big)\to0,\qquad P_q^C\le M_{0,q}^{\epsilon} .               \tag{2}
$$
The first two hold since $3<\frac72<4$, and the last since $\log M_{0,q}\ge cx_q$ for large $q$.

**Thin fields.** Fix a parity. For a dimension $\varpi$ in it put $V_{\le\varpi}=\bigoplus_{w'\le\varpi}V_{w'}$, the
sum over the dimensions of this parity. It is zero if $\varpi$ is below the lowest dimension $w_0\in\{3,\frac72\}$. An
element $d$ of it is the vector of $\mathcal V_\varpi$ with the components $(w',0)$. For a point $o$ of the lattice
$\Lambda_q$ of spacing $a_q$ and a profile $\varphi\in C_c^\infty(|x|<\varrho)$ put
$$
        \varphi_o(x)=\varphi\big((x-o)/a_q\big),\qquad O(d,\varphi)_o:=O^{[q]}\big(E_qd;\varphi_o\big),                         \tag{3}
$$
with $O^{[q]}$ and $E_q$ of Short (4) and (8). By Theorem 1 there these fields are normalized at the scale $a_q$ as
the free Wick polynomials $\Phi(d;\varphi)$. $\|\varphi\|$ is a fixed $C^{\mathsf r}$ norm with $\mathsf r$ as large
as needed there. The profiles have norms at most a fixed constant, and those of labels at one $o$ that are multiplied
with each other have distances at least $2\delta_1>0$. $E_q$ is triangular: the component $(w',0)$ of $E_qd$ is
$\kappa_q(1+c_q)d_{w'}$ up to $O(\varepsilon_q^2)$ plus terms from the $d_{w''}$ with $w''>w'$, and
$|E_q|+|E_q^{-1}|\le P_q^C$.

## 3. Arrays with one root, and tuning

Take finitely many thin labels at one point $o$. Let $A_s(I)$ be their arrays. At the level $q$ assign the root $o$ to
every entry, whatever its root was, and join $o$ to its support. An entry that is not zero has a descendant in the
support of a thin profile, which is within $Ca_q$ of $o$. So its support grows by a bounded number of balls. By Short,
proof of Lemma 1, an entry of cover $n$ has its root within $Cnb_qa_q$ of $o$. So spare cover pays for the sum over
the former roots, at the cost $P_q^C$. Below $q$ the root of an output is the parent of the root of its inputs. So at
the levels $s<q$ all entries have the root $o_s$, the ancestor of $o$. The root is a name for the block to which a
term is assigned and the point at which it is read. In the step a product is placed at the parent of a root of one of
its factors, with shares that add up to one, by Columns §1. Another assignment changes only the placement and the
frame of a term. The bounds of the step allow for each of them, and the integral of the sum does not change. Call
these arrays $G_s(I)$, and $|G_s(I)|$ their norm with cover exponent two. For $s<q$
$$
     G_s(I)=T_sG_{s+1}(I)+B_s(I),\qquad |B_s(I)|\le P_q^C\sum_{\{I_i\},\,m\ge2}\ \prod_{i=1}^m|G_{s+1}(I_i)| ,                    \tag{4}
$$
by Products (7), with the partitions of $I$ into $m\ge2$ sets. There is one root, so no factor for the children
occurs. The numerical estimate (2) of Columns applies: if the readings of $G$ below a dimension $w'$ vanish, then
$|T_sG|\le C_jL^{-w'}|G|$.

**Lemma 1 (tuning).** *Let $\varpi$ be a dimension of the parity considered, and
$\varpi+\frac12<\theta\le\varpi+1-\epsilon$. Let $G_s=T_sG_{s+1}+B_s$ for $s<q$, with $|G_q|\le b$ and
$|B_s|\le bM_{s,q}^{-\theta}$. There is a linear map $\ell=\ell_\varpi$ of $(G_q,(B_s)_{s<q})$ to $V_{\le\varpi}$ with
$|\ell|\le P_q^Cb$ such that*
$$
          \ell=0\quad\Longrightarrow\quad |G_s|\le P_q^C\,b\,M_{s,q}^{-\theta}\qquad(0\le s\le q).                                       \tag{5}
$$

*Proof.* Let $P$ be the readings of the dimensions $w'\le\varpi$ at the root, and $r_*$ the first level with
$J_{r_*}\ge\varpi+3$. It does not depend on $q$.

*Lifts.* Let $D_q$ map $V_{\le\varpi}$ to the compact arrays at $o$ with $PD_q=1$ (Fields §1). For $r_*\le s<q$ put
$\mathsf M_s=PT_sD_{s+1}$ and $D_s=T_sD_{s+1}\mathsf M_s^{-1}$, so $PD_s=1$. Write $D_{s+1}=D^{\rm c}+\Delta$ with the
compact arrays $D^{\rm c}$, so $P\Delta=0$. On the column $w'$ the array $D^{\rm c}$ gives $C_jL^{-w'}$ by the first
line of Columns (2), the reading $L^{-w'}H_{w'}$ in the dimension $w'$ and at most $C_jL^{-w'-1}$ below. $\Delta$
gives $C_jL^{-\varpi-1}|\Delta|$. Here $j=J_{s+1}$ as in Columns, and $K=K(j)$ is a number that bounds $|D_{s+1}|$. So
$$
      \mathsf M_s=(H_s+Y_s)\operatorname{diag}(L^{-w'}),\qquad |Y_s|\le C_j(1+K/L),\qquad |T_sD_{s+1}\operatorname{diag}(L^{w'})|\le C_j(1+K/L),
$$
and the part of $Y_s$ that does not raise the dimension is at most $C_jK/L$. So $H_s+Y_s$ has an inverse at most
$C_j^*$ for large $L$, and $|D_s|\le C_j^*$ with constants that do not depend on $K$. Choose $K(i)$ above the
constants of both neighboring indices, and then the ratios. So all $|D_s|\le K(J_s)$, as in Columns §3. Moreover
$|\mathsf M_s^{-1}|\le L^{\varpi+\epsilon/2}$.

*Decomposition.* Put $c_s=PG_s$ and $Q_s=G_s-D_sc_s$. Then
$$
     c_s=\mathsf M_sc_{s+1}+z_s,\qquad z_s=P(T_sQ_{s+1}+B_s),\qquad Q_s=(1-D_sP)(T_sQ_{s+1}+B_s).                                \tag{6}
$$
All readings of $Q_{s+1}$ through $\varpi$ vanish, so $|T_sQ_{s+1}|\le C_jL^{-\varpi-1}|Q_{s+1}|$. Since
$L^{\theta-\varpi-1}\le L^{-\epsilon}$, induction gives $|Q_s|+|z_s|\le P_q^CbM_{s,q}^{-\theta}$. The constants of
single steps are not iterated, and $C_{J_s}\le P_q$. Put
$$
      \ell=c_q+\sum_{r_*\le i<q}(\mathsf M_i\mathsf M_{i+1}\cdots\mathsf M_{q-1})^{-1}z_i .                                               \tag{7}
$$
The term with $i$ is at most $P_q^CbM_{i,q}^{\varpi+\epsilon/2-\theta}$, and $\theta>\varpi+\frac12$. So the sum
converges, uniformly in $q$. If $\ell=0$, then by (6)
$$
         c_s=-\sum_{r_*\le i<s}(\mathsf M_i\cdots\mathsf M_{s-1})^{-1}z_i,\qquad
         |c_s|\le P_q^Cb\sum_{i<s}M_{i,s}^{\varpi+\epsilon/2}M_{i,q}^{-\theta}\le P_q^CbM_{s,q}^{-\theta} .
$$
This is (5) for $s\ge r_*$. The finitely many levels below $r_*$ cost a constant. If $\varpi<w_0$, there are no
readings and (5) is the first line of Columns (2). $\square$

## 4. The coefficients in the window

**Free coefficients.** For labels $i\in I$ with $d_i$ and $\varphi_i$ write the product
$\prod_{i\in I}\Phi(d_i;\varphi_i)$ of free Wick polynomials as a sum over graphs by Wick's theorem. Keep the graphs
without a line inside one label whose lines connect all labels of $I$. The letters that are not contracted are at
points of $|x|\le\varrho$. Expand them in Taylor series at $0$. The terms of dimension $w'$ define an element of
$V_{w'}$, as polynomials in the linear curvature and the gluino. These elements form
$\tau^0_I=\tau^0(d_i,\varphi_i;i\in I)$. For one label
$$
     \mu_\varphi(d):=\tau^0(d,\varphi),\qquad \mu_\varphi(d)_{w'}=\sum_{|\alpha|\le w'-w_0}\frac1{\alpha!}\int x^\alpha\varphi\,\mathrm dx\ \,\partial^\alpha d_{w'-|\alpha|} .  \tag{8}
$$
If $\int\varphi=1$, then $\mu_\varphi$ is unipotent on each $V_{\le\varpi}$, and $\mu_\varphi^{-1}$ changes a
component only by total derivatives of lower components.

**Lemma 2.** *There are linear maps $\mathcal R=\mathcal R_q$ from the arrays with the root $o_{q'}$ to $V_{\le w}$
and $S=S_q$ on $V_{\le w}$ with $|\mathcal R|+|S|+|S^{-1}|\le P_q^C$, such that for at most four labels as in §2, with
$|d_i|\le P_q^C$, and for each set $I$ of them*
$$
      \mathcal R\,G_{q'}(I)=S\operatorname{diag}(R^{-w'})\,\tau_I+O(R^{-2w}),\qquad |\tau_I-\tau^0_I|\le P_q^CR^{-3} .                \tag{9}
$$
*$\mathcal R$ and $S$ do not depend on $I$ and on the labels.*

*Proof.* *Forms.* Let $t=q+2K_q$, and let $\mathcal X_q$ be the raw fields of Short §2, with the arrays (7) there. By
Lemma 5 there and its proof the arrays of the fields (3) and of the raw fields with the same $d_i,\varphi_i$ differ at
the levels $q'\le s\le q$ by at most $P_q^CL^{-K_q/20}$ in the total norm. Iterate Lemma 2 there from $t$ to $q'$.
These are at most $3K_q$ steps. As in Short §6 the arrays of the raw fields at $q'$ are
$\mathcal CP_{q'}(I)+O(\varepsilon_q^2)$. Here $P_{q'}(I)$ arise from the forms $P_t(i)$ of single labels by the flat
steps (18) there. Let $\mathsf T$ be the composed linear open map: the fields at $t$ are $\mathsf T$ applied to the
fields at $q'$, plus the noise of the steps. Let $C_t,C_{q'}$ be the covariances of the functionals
$\langle\ \rangle_t,\langle\ \rangle_{q'}$ there, and $N$ that of the noise. By Lemma 3 (a) there
$$
                C_t=\mathsf TC_{q'}\mathsf T^{\rm t}+N .                                                                            \tag{10}
$$
*Graphs.* $P_t(i)={:}p_i{:}_t$ with the polynomials $p_i$ of (29) there. Then
$$
      P_{q'}(I)={:}\,p_I\circ\mathsf T\,{:}_{q'}\quad\text{up to a number},                                                       \tag{11}
$$
where $p_I$ is the sum over all graphs on the $p_i$, $i\in I$, without lines inside a label, in which each line
carries either $N$ or $\mathsf TC_{q'}\mathsf T^{\rm t}$, and the lines with $N$ connect $I$. Indeed
$\prod_{i\in I}{:}p_i{:}_t$ is the sum over all graphs with lines $C_t$, in Wick order for $C_t$. A step maps a Wick
polynomial at $s+1$ to the one at $s$ with the linear open maps, by Lemma 3 (b) there. Split each line by (10). In
each term the lines with $N$ define a partition $\pi$ of $I$, and the other lines between different sets of $\pi$ are
the contractions in the product of the Wick polynomials ${:}p_J\circ\mathsf T{:}_{q'}$, $J\in\pi$. So the image of the
product is $\sum_\pi\pm\prod_{J\in\pi}{:}p_J\circ\mathsf T{:}_{q'}$ with the numbers included. This is the relation
between moments and cumulants, and it determines the cumulants.

*The map $\mathcal R$.* An array at $q'$ determines its part of degree at most $m_0$ at identity, by (17) of Short.
Undo the Wick order with $C_{q'}$, and take the value on lattice restrictions of the homogeneous polynomial fields
through dimension $w$ about $o_{q'}$, in units $a_{q'}$. This is $\mathcal R$. The norm contains an exponential of the
cover, and an entry of cover $n$ has its slots within $Cnb_{q'}$ of the root. So all moments that occur are at most
$P_q^C$, and $C_{q'}(\xi,\xi')\le C'_j(1+|\xi|)(1+|\xi'|)$ as in Short §6. By (11) $\mathcal R\,G_{q'}(I)$ is the
value of $p_I$ on $\mathsf T$ applied to these polynomial fields, up to
$P_q^C(\varepsilon_q^2+L^{-K_q/20})\le R^{-2w}$.

*The map $S$.* One flat step carries a homogeneous polynomial field of dimension $w'$ at $s$ to $L^{-w'}$ times the
same field about the child root plus fields of lower dimension with coefficients at most $C'_jL^{-w'}$, up to a gauge
transformation. This is in Columns §2, in the part *Expansion* and in the paragraph on the principal alias after it.
The fields are products of single polynomial curvatures and gluinos, and the dimension is the total one. In units
$a_q$ the polynomial of dimension $w'$ at $q'$ has the factor $R^{-w'}$. A term of dimension $w''<w'$ that arises in
the step to the level $s+1$ has the coefficient $C'_jM_{q',s+1}^{-w'}$ in units $a_{s+1}$, that is
$C'_jM_{q',s+1}^{-(w'-w'')}R^{-w''}$ in units $a_q$. The sum over the steps converges like a geometric series, also
for terms that are lowered several times. So the composed map is $S\operatorname{diag}(R^{-w'})$ with a unipotent $S$,
$|S|+|S^{-1}|\le P_q^C$, and it is the same for all $p$. This gives (9), where $\tau_I$ is the value of $p_I$ on the
lattice restrictions at $t$ of the homogeneous polynomial fields in units $a_q$ about $o$.

*The lines.* All labels are at distances at least $\delta_1a_q$ from each other. By Lemma 3 (d) of Short a line $C_t$
between two letters is the continuum contraction in units $a_q$ up to the relative error $C'_jL^{-2K_q}$. Consider a
line $\mathsf TC_{q'}\mathsf T^{\rm t}$ between two letters of dimensions $\Delta,\Delta'$ at $t$, with their
derivatives counted in $\Delta,\Delta'$. The value of one letter at a point of level $t$ is a linear functional of one
curl or of one gluino, with zero readings on polynomials of dimension less than $\Delta$. The part *Expansion* of
Columns §2 treats each argument separately and gives (2) of Columns for such a functional, with the color index as a
spectator. As for (25) of Short its image at $s$ is $M_{s,t}^{-\Delta}$ times a compact functional plus $Q_s$ with
$|Q_s|\le C_jL^{-\Delta-1}|Q_{s+1}|+C_jM_{s,t}^{-\Delta}$, so it is at most $2C_jM_{s,t}^{-\Delta}$, and no constant
is iterated. The line is the contraction of two such functionals at $q'$. In units $a_q$ it is at most
$P_q^CR^{-\Delta-\Delta'}\le P_q^CR^{-3}$. So by (10) replacing each $N$ by the continuum contraction and dropping the
graphs with a line $\mathsf TC_{q'}\mathsf T^{\rm t}$ costs $P_q^CR^{-3}$. The sums over the profiles converge to
integrals up to $C'_jL^{-2K_q}$. What remains is $\tau_I^0$. $\square$

**Lemma 3.** *Let $G_s=G_s(I)$ be arrays as in (4) for a set $I$ of thin labels at $o$, or a finite sum of such, with
$|G_q|\le P_q^C$ and $|B_s|\le P_q^CM_{s,q}^{-\theta}$, $\theta$ as in Lemma 1. Let $\int\psi=1$. For large $q$ there
is exactly one $d\in V_{\le\varpi}$ such that $\ell_\varpi$ vanishes on $G_s$ minus the arrays of $O(d,\psi)_o$.
Moreover $|d|\le P_q^C$ and*
$$
         \big|d-\mu_\psi^{-1}(\tau^0_I)_{\le\varpi}\big|\le P_q^CR^{\varpi-\theta} .                                                      \tag{12}
$$

*Proof.* Let $\ell(d)$ be the value of $\ell_\varpi$ on the arrays $G_s^\psi(d)$ of $O(d,\psi)_o$. Here $B_s=0$.
Suppose $\ell(d)=0$. By (5) $|G^\psi_{q'}(d)|\le P_q^C|d|R^{-\theta}$. By (9) for $|d|=1$ the component $w'\le\varpi$
of $\mu_\psi(d)$ is at most $P_q^C(R^{w'-\theta}+R^{-3}+R^{w'-2w})$. This is less than a constant if $q$ is large, and
$|\mu_\psi(d)|\ge c|d|$. So $d=0$, and $\ell$ is invertible on $V_{\le\varpi}$. This gives the unique $d$. The same
estimate for $G_s-G_s^\psi(d)$, with (5) and (9), gives
$|(\tau_I^0)_{\le\varpi}-\mu_\psi(d)|\le P_q^C(1+|d|)R^{\varpi-\theta}$, since $\varpi-\theta\ge-1$. As
$|\tau_I^0|\le P_q^C$ and $R^{\varpi-\theta}\le R^{-1/2}$, first $|d|\le P_q^C$ and then (12) follow. $\square$

## 5. Renormalized thin products

Take $k\in\{1,2,4\}$ labels with vectors $c_i\in V_{w_i}$ and profiles $\varphi_i$, and for each nonempty
$I\subset\{1,\dots,k\}$ an order $\varpi_I$ in the parity of $I$ and a profile $\psi_I$ with $\int\psi_I=1$. All
profiles have disjoint supports as in §2. The profile $\psi_I$ of the full set $I=\{1,\dots,k\}$ need not be disjoint
from the others, since $O(d_I,\psi_I)$ is only added for this set and is in no product. In particular the two profiles
for $k=1$ are arbitrary. Put $\mathbf k=\{1,\dots,k\}$. There are two cases.

* $k=1$, $w_1=\varpi_{\{1\}}=w$.
* $k\ge2$, all $w_i<w$, $\varpi_{\{i\}}=w_i-1$, $\varpi_I<w$ for $I\ne\mathbf k$, $\varpi_{\mathbf k}=w$, and
$$
     \sum_j(\varpi_{I_j}+1)\ \ge\ \varpi_I+1\qquad\text{for each partition of a set }I\text{ into at least two sets }I_j .                   \tag{13}
$$

For $k=2$ this is the condition $w_1+w_2\ge w+1$. For $k=4$ we need one case only: $w=6$, $w_i=\frac92$, and
$\varpi_I=5,\frac{11}2$ for $|I|=2,3$. The numbers $\varpi_I+1$ are $\frac92,6,\frac{13}2,7$ for $|I|=1,2,3,4$, so
(13) holds. Lemma 4 and Proposition 1 also hold in a third case that is not used in this note: $k=2$ with (13),
$w_i\le w+1$, $\varpi_{\{i\}}\le w_i-1$ and $\varpi_{\mathbf k}=w$. The proofs use only these inequalities. There the
terms of $X_o$ need not be of dimension less than $w$. For nilpotent label variables $\eta_i$ and
$\eta_I=\prod_{i\in I}\eta_i$ let $X_o$ be the coefficient of $\eta_1\cdots\eta_k$ in
$$
   \exp\Big(\sum_i\eta_iO(c_i,\varphi_i)_o-\sum_I\eta_I\big(O(d_I,\psi_I)_o+N_I\big)\Big),\qquad d_I=d_I(o)\in V_{\le\varpi_I},          \tag{14}
$$
with numbers $N_I$, $N_{\{i\}}=0$. For $k=2$ this is
$$
       X_o=\big(O(c_1,\varphi_1)-O(d_1,\psi_1)\big)_o\big(O(c_2,\varphi_2)-O(d_2,\psi_2)\big)_o-O(d_{12},\psi_{12})_o-N_{12} .
$$
Put $\theta_I=\varpi_I+1-\epsilon(2|I|-1)$ and $\theta=\theta_{\mathbf k}\ge w+1-7\epsilon$. By (13) for these
partitions
$$
     \sum_j\theta_{I_j}\ge\theta_I+\epsilon,\qquad \sum_j\big(\theta_{I_j}-\tfrac\epsilon2\big)\ge\theta_I-\tfrac\epsilon2 .                   \tag{15}
$$

**Lemma 4.** *For large $q$ there are unique $d_I(o)$ such that $\ell_{\varpi_I}$ vanishes on the arrays $D_s(I)$ that
belong to $\eta_I$ in the exponent, for all $I$. With them*
$$
         |D_s(I)|\le P_q^CM_{s,q}^{-\theta_I}\quad(s\le q),\qquad |d_I(o)|\le P_q^C,\qquad |d_I(o)-d_I^0|\le P_q^CR^{-1/2} .          \tag{16}
$$
*Here $d_I^0=\mu_{\psi_I}^{-1}(\tau_I^{0})_{\le\varpi_I}$, where $\tau^0_I$ is the sum of the free coefficients of §4
over the partitions of $I$: a set $\{i\}$ carries $\Phi(c_i;\varphi_i)-\Phi(d_i^0;\psi_i)$ and a set $J$ with
$|J|\ge2$ carries $-\Phi(d_J^0;\psi_J)$, without the terms with $d^0_I$. In particular $d^0_{\{i\}}=0$ for $k\ge2$.*

*Proof.* Induction in $|I|$. At $q$ all norms are at most $P_q^C$ by Lemma 1 of Short. The field with $d_I$ enters
$D_s(I)$ linearly, and it enters no other array of a subset of $I$. Without it the arrays obey (4), and by induction
and (15) $|B_s(I)|\le P_q^CM_{s,q}^{-\theta_I-\epsilon}$. The conditions on $\theta$ in Lemma 1 hold for $\theta_I$.
So Lemma 3 gives $d_I$ and its bound, and Lemma 1 the first estimate. (12) gives the last one, with
$\varpi_I-\theta_I\le-1+7\epsilon$ and with the free coefficients of the vectors $d_J(o)$ in place of $d_J^0$ for
$J\ne I$. These coefficients are multilinear, so the replacement costs $P_q^CR^{-1/2}$ by induction. For $k\ge2$ the
components of $\mu_{\varphi_i}(c_i)$ of dimension at most $w_i-1$ are zero. $\square$

Let $N_I$ be the sum over all levels of the scalars that belong to $\eta_I$, for $|I|\ge2$. By (4) for the scalars and
(16) they are at most $P_q^C$. For fixed $q$ let the vectors $d_I(o)$ and the numbers $N_I$ converge on a further
subsequence of cutoffs and periods, for all $o$ in a bounded set. There are finitely many such $o$. So $X_o$ is
defined in $\omega_\infty$. The functional $\omega_\infty$ does not change.

## 6. The estimate in volume

**Proposition 1.** *Let $W$ be a word with supports in $x_4>0$ at positive distances from $\mathcal U$, and
$\mathcal U_0$ a compact part of $\mathcal U$. For large interior $q$ and all $o$ for which the profiles of $X_o$ have
supports in $\mathcal U_0$*
$$
             \|[X_oW]\|\le C\,P_q^C\,M_{0,q}^{-\theta+\epsilon/2} .                                                                        \tag{17}
$$

*Proof.* First use the scalars of Products. The plane is a grid link plane by §2, so the reflection acts on the
lattice integrals. It is enough to estimate $\omega_d(\Theta(X_oW)X_oW)$ in the cutoff limit, uniformly in $d$. Take
the cells of Limits §3 with a fixed side $\ell$ so large that one cell contains $\mathcal U$ and the supports of $W$
with a distance of at least $\delta_0$ from its faces, one of which lies in the plane. By the chessboard estimate of
Limits §4, for $X_oW$ in this cell, its reflection in the next one and the identity in the others, it is enough to
show that the torus with the reflected images of $X_oW$ in **all** $M_{\rm c}^4$ cells has a value at most
$\kappa^{M_{\rm c}^4}$, with $\kappa$ the right side of (17). This combines Limits §3 with the proof of Theorem 2 of
Short.

*Weights.* A *group* is the set of the thin labels in one cell, or one label of $W$ in one cell. Different groups have
distances at least $2\delta_0$, for small $\delta_0$. For a set $\mathbf I$ of labels of the torus let $m(\mathbf I)$
be the number of groups that occur, $\mathbf I_c$ the thin labels in the cell $c$, and $n(\mathbf I)$ the number of
labels of the words $W$. Give $\mathbf I$ the weight
$$
 \Omega_s(\mathbf I)=r_s^{\,n(\mathbf I)}\prod_{c:\,\mathbf I_c\ne\emptyset}\Omega'_s(\mathbf I_c),\qquad
 \Omega_s'(I)=\begin{cases}\rho^{|I|}M_{\max(s,l_0),q}^{\theta_I-\epsilon/2},&s<q,\\(\rho M_{q,s}^{-w-1})^{|I|},&s\ge q ,\end{cases}                              \tag{18}
$$
with $r_s$ of Limits (2) for $p=1$ and with small numbers $\rho$ and $r_*$. $l_0$ is fixed below. By (15) the weight
of a disjoint union is at most the product of the weights. Let $g_s$ and $h_s$ be the suprema over the roots of
$\sum\Omega_s(\mathbf I)|A_s(\mathbf I)|$ over the sets with $m=1$ and with $m\ge2$.

*One group.* For the labels of $W$ use the first line of Limits (3). For the thin labels use (16) for $s<q$ and Lemma
1 (a), (b) of Short for $s\ge q$. One spare unit of cover sums over the cells near a root. So
$$
     g_s\le Cr_*M_{0,s}^{-2\delta}+\rho P_q^C\big(M_{s,q}^{-\epsilon/2}\text{ for }l_0\le s<q,\ \ M_{q,s}^{-1/2}\text{ for }s\ge q\big),                \tag{19}
$$
and for $s<l_0$ the second term is at most $\rho P_q^CM_{l_0,q}^{-\epsilon/2}$. Here $\delta=\frac1{40}$.

*Several groups.* There are no starting terms and no local subtractions. An entry of $\mathbf I$ has the cover
$n\ge c_0(m(\mathbf I)-1)M_{0,s}^{19/20}$ for $s\ge l_0$, by Limits §3. A set with $m$ groups has at most $km$ labels,
so in one step its weight changes by at most $L^{Cm}$, where $C$ does not depend on $q$. The proof of Limits (4) gives
$$
     h_s\le\sup_{m\ge2}L^{Cm}e^{-2c_0(m-1)M_{0,s}^{19/20}}\Big(C_jL\,h_{s+1}+p_s(g_{s+1}+h_{s+1})^2\Big)\qquad(s\ge l_0),               \tag{20}
$$
if $p_s(g_{s+1}+h_{s+1})\le\frac12$. Choose $l_0$ independently of $q$ such that the supremum times $4(1+C_jL)(1+p_s)$
is at most $e^{-c_0M_{0,s}^{19/20}}$, as after Short (14), and such that
$M_{l_0,s}^{Cm}\le e^{\frac12c_0(m-1)M_{0,s}^{19/20}}$ for all $m\ge2$ and $s\ge l_0$. The second condition is used
for the scalars below. Then take $\rho=P_q^{-C'}$ with $\rho P_q^{2C+1}\le1$ for the constant $C$ of (19), and $r_*$
small and independent of $q$. Since $p_s\le C_{\delta}M_{0,s}^\delta$, and $p_s\le P_qM_{q,s}^{1/4}$ for $s\ge q$,
$p_s\le P_q$ for $s<q$, the condition holds, and $h_s\le(r_*+\rho)e^{-c_0M_{0,s}^{19/20}}$ for $s\ge l_0$. Finitely
many further steps cost a constant.

*Scalars.* Those of the thin labels of one cell cancel exactly with the $N_I$: the arrays are covariant under the
reflections by Reflection §5, so the vectors and the numbers of a reflected image are the reflected ones. Those of one
label of $W$ are bounded per cell, as in Limits §3. Those with $m\ge2$ are read with the constant weight at $l_0$. The
change of the weight from the level $s$ to $l_0$ is at most $M_{l_0,s}^{Cm}$, and the cover pays for it by the choice
of $l_0$. So their sum is at most $Cd^4$, as in Short and in Limits §3.

*Value.* Each term in the coefficient of all labels is a product over sets $\mathbf I_1,\dots,\mathbf I_n$ that
partition the labels. So
$\prod_i\Omega_0(\mathbf I_i)\ge\big(\rho^kM_{l_0,q}^{\theta-\epsilon/2}r_{l_0}^{\,n(W)}\big)^{M_{\rm c}^4}$, with
$n(W)$ the number of labels of $W$. With the bounds of the unmarked part and of the vacuum in Reflection §4, as for
Limits (6) at the level zero, the value is at most $\kappa^{M_{\rm c}^4}$ with
$$
        \kappa=C\rho^{-k}r_{l_0}^{-n(W)}M_{l_0,q}^{-\theta+\epsilon/2}\le CP_q^CM_{0,q}^{-\theta+\epsilon/2} .
$$

*Corrected scalars.* They differ from those of Products by a number for each even label, since all labels are
separated. A word of $W$ with corrected scalars is a combination of its subwords with the other scalars, with fixed
coefficients. So (17) holds for it too. In $X_o$ we keep the scalars of Products. Written with corrected fields it has
in addition numbers and products with fewer factors, and these are admitted in the use of (17) below. $\square$

## 7. The free coefficients span

Let $\mathcal T_w\subset V_w$ be the span of the total derivatives $\partial_\mu u$, $u\in V_{w-1}$, and of the
polynomials that vanish by the free field equations. Let $\mathcal O_w$ be the span of $\mathcal T_w$ and of the
components of dimension $w$ of all $\tau^0_{\mathbf k}$ in Lemma 4, for $k\ge2$, all admissible $w_i<w$, and all
$c_i,\varphi_i,\psi_I$.

**Lemma 5.** *$\mathcal O_w=V_w$ for all $w\ge5$ in both parities.*

*Preliminaries.* For $k=2$ $\tau^0_{\mathbf k}$ is $\iint\varphi_1(x)\varphi_2(y)$ times the sum of the graphs with at
least one line between $c_1(x)$ and $c_2(y)$. $\mathcal O_w$ is closed, and it contains $\mathcal T_w$. So one can
take $x=\xi\ne0$ and $y=0$, and we write $c_1(\xi)\,c_2(0)$ for the component of dimension $w$ of this sum. The
condition is
$$
                    w_1<w,\qquad w_2<w,\qquad w_1+w_2\ge w+1 .                                                                       \tag{21}
$$
Fixed linear combinations of the $c_i$ are allowed, and they can depend on $\xi$.

*Letters.* Modulo $\mathcal T_w$ the fields are polynomials in the derivatives of four free fields, the two
chiralities $X_+,X_-$ of the gluino and the self-dual and anti-self-dual parts $F^+,F^-$ of the curvature. We call
these the four classes. A *letter* of level $g$ is a combination of derivatives of order $g$ of one class, modulo
field equations. Its dimension $|\ell|$ is $\frac32+g$ or $2+g$. The letters of level $g$ form a space of dimension
$$
            D_{X,g}=(g+1)(g+2),\qquad D_{F,g}=(g+1)(g+3)                                                                              \tag{22}
$$
for each color. The only contractions are between $X_+$ and $X_-$ and between $F^+$ and $F^-$. These classes are
called dual. By invariance $V_w$ is spanned modulo $\mathcal T_w$ by
$T_t(\ell_1,\dots,\ell_m)=\sum t_{a_1\dots a_m}\ell_1^{a_1}\cdots\ell_m^{a_m}$ with $m\ge2$, $\sum|\ell_i|=w$ and
invariant tensors $t$ of $SO(3)$. We write $\ell\cdot\ell'$ for $T_\delta(\ell,\ell')$.

*Jets.* Let $Z$ be the field of the class dual to a class $\mathsf C$, $\xi\ne0$ and $n\ge g$. *A letter $\ell\ne0$ of
$\mathsf C$ of level $g$ has a contraction $\langle\partial^\kappa Z(\xi)\,\ell(0)\rangle\ne0$ with $|\kappa|=n$.*
Indeed let $h(x)=\langle Z(x)\ell(0)\rangle$, and suppose that all its derivatives of order $n$ vanish at $\xi$. $h$
is homogeneous of a negative degree. So Euler's identity for $\partial^{\kappa'}h$, $|\kappa'|=n-1$, shows that the
derivatives of order $n-1$ vanish at $\xi$, and so on. So $h$ vanishes at $\xi$ to an order larger than $n$. In
quaternions $x-y=x(1-x^{-1}y)=(1-yx^{-1})x$. Use the first form if the index of $Z$ stands on the side of $x$, and the
second one for the other chirality. The kernels are $(\bar x-\bar y)^{-1}|x-y|^{-2}$ for $X$ and the symmetric part of
$(\bar x-\bar y)^{-1}\otimes(\bar x-\bar y)^{-1}|x-y|^{-2}$ for $F$. So the part of order $g$ in $y$ is an invertible
matrix function of $x$ times a homogeneous polynomial $p$ of degree $g$ in $x^{-1}$. It vanishes at $\xi^{-1}$ to an
order larger than $g$. So $p=0$ and $h=0$. The letters $\ell$ with $h=0$ are an invariant subspace of the letters of
level $g$. These are irreducible under $\operatorname{Spin}(4)$, and not all contractions are zero. So $\ell=0$. Here
all components of $Z$ are used, and $\partial^\kappa Z$ stands for each of them.

*Order of the proof.* Induction in the number $m$ of letters. For given $m\ge3$ let $\lambda$ be the largest dimension
of a letter, and use induction downwards in $\lambda$. So fields with fewer letters, and those with $m$ letters one of
which has a dimension larger than $\lambda$, are known to be in $\mathcal O_w$. "Known" refers to this. If two pairs
are contracted, the number of letters is lower by two than with one pair. So all terms with more than one line are
known. For $m=3$ they have one letter and are zero, since $SO(3)$ has no invariant vector. For $m=2$ they are numbers.

*Two letters.* Modulo total derivatives the fields are $\partial^\gamma Z_1\cdot Z_2$ with fields $Z_1,Z_2$ of two
classes. Put $g=|\gamma|$. $\ell_g$ denotes any letter of level $g$ in the class named.

* $Z_1=X_\pm$, $Z_2$ in the same class, $w=3+g$, $g\ge2$. Take $c_1=F^\tau\cdot Z_1$ and $c_2=\ell_{g-1}\cdot Z_2$
  with $\ell_{g-1}$ in the class dual to $F^\tau$. The dimensions are $\frac72$ and $\frac72+g-1$, and (21) holds. The
  only contraction is that of $F^\tau$ with $\ell_{g-1}$. The statement on jets for the component of $F^\tau$ at the
  point $\xi$ and for $n=g-1$ gives an $\ell_{g-1}$ for which it is not zero, also near $\xi$. The result is a
  multiple of $Z_1(\xi)\cdot Z_2(0)$, whose part of dimension $w$ is
  $\sum_{|\gamma|=g}\frac{\xi^\gamma}{\gamma!}\partial^\gamma Z_1\cdot Z_2$. As $\xi$ varies in an open set, these
  span the $\partial^\gamma Z_1\cdot Z_2$. The letter $\ell_g$ is chosen in the same way, and $\xi$ is varied in the
  same way, below.
* $Z_1=X_+$, $Z_2=X_-$, $w=3+g$, $g\ge3$. Take $c_1=\partial^\kappa X_-\cdot X_+$ with $|\kappa|=2$ and
  $c_2=\ell_{g-1}\cdot Z_2$ with $\ell_{g-1}$ in $X_+$. The dimensions are $5$ and $2+g$. The contraction of
  $\partial^\kappa X_-$ with $\ell_{g-1}$ gives the field. The other contraction, of $X_+$ with $Z_2$, leaves two
  letters of dimensions at least $\frac72$ and $\frac12+g$, which is more than $w$.
* The same with $g=2$, $w=5$. $\partial^\gamma X_+$ has the spin $(\frac32,1)$. By the field equation of $X_-$ and up
  to total derivatives only the part of $\partial^\gamma X_+\cdot X_-$ with the spin $(\frac32,\frac32)$ is left.
  $\mathcal O_w$ is invariant under $\operatorname{Spin}(4)$. So one product with a highest weight part in it is
  enough. Let $\psi,\bar\psi,\partial$ be the components of highest weight of $X_+,X_-$ and of the gradient, and
  $\xi\cdot\partial=\zeta\partial+\dots$ in the corresponding coordinates. Then
  $s(x)=\langle\psi(x)\bar\psi(0)\rangle$ is a multiple of $\eta|x|^{-4}$ with another coordinate $\eta$. One has
  $\partial\eta=0$, since it has the highest weight of the spin $(1,1)$, and $\partial|x|^2$ is a nonzero multiple of
  $\eta$. Take $c_1=\bar\psi\cdot\psi$ and $c_2=\partial\psi\cdot\bar\psi$, of dimensions $3$ and $4$. The terms with
  one line are up to signs $\partial s(\xi)\,\psi(\xi)\cdot\bar\psi(0)$ and
  $s(\xi)\,\bar\psi(\xi)\cdot\partial\psi(0)$. Their part of highest weight in dimension $5$ is
$$
    \pm\tfrac12\zeta^2\,\partial s\ \partial^2\psi\cdot\bar\psi\pm\zeta s\ \partial\bar\psi\cdot\partial\psi\ \equiv\ \big(\pm\tfrac12\zeta^2\,\partial s\pm\zeta s\big)\,\partial^2\psi\cdot\bar\psi
$$
  up to total derivatives. Here $\zeta\,\partial s/s$ is a multiple of $\zeta\eta/|\xi|^2$ and not constant. So the
  coefficient is not zero for all $\xi$.
* $Z_1=F^\tau$, $Z_2=X_\sigma$, $w=\frac72+g$, $g\ge2$. Take $c_1=X_\sigma\cdot Z_1$ and $c_2=\ell_g\cdot Z_2$ with
  $\ell_g$ in the class dual to $X_\sigma$. The dimensions are $\frac72$ and $3+g$. The only contraction is that of
  $X_\sigma$ with $\ell_g$.
* $Z_1=F^\tau$, $Z_2=F^{\tau'}$, $w=4+g$, $g\ge1$. Take $c_1=X_+\cdot Z_1$ and $c_2=\ell_g\cdot Z_2$ with $\ell_g$ in
  $X_-$. The dimensions are $\frac72$ and $\frac72+g$. If the classes of $Z_1,Z_2$ are dual, their contraction leaves
  a product of two gluino letters. This is in $\mathcal O_w$ by the first items.

*At least three letters, first case.* Let $\ell_1=\partial^\gamma Z'$ be a letter with $|\ell_1|=\lambda$, $Z'$ a
field of one class, and $g=|\gamma|$. Let $\mathsf C$ be a class, and an $X$ class if $\ell_1$ is a letter of $F$. Let
$h$ be the highest level of $\mathsf C$ with a dimension less than $\lambda$, and suppose that it exists and that
$$
                 \#\{a\ge2:\ \ell_a\in\mathsf C\}<D_{\mathsf C,h} .                                                                        \tag{23}
$$
Let $Z$ be the field of the dual class, and $n$ the smallest number with $|Z|+n>\lambda$. So $n>h$. By the statement
on jets the letters of level $h$ in $\mathsf C$ give a space of dimension $D_{\mathsf C,h}$ of vectors
$(\langle\partial^\kappa Z(\xi)\ell(0)\rangle)_{|\kappa|=n}$. So there are a letter $\ell'$ of level $h$ and numbers
$e_\kappa$, which depend on $\xi$ and on the component of $Z$, such that $Z_e=\sum_\kappa e_\kappa\partial^\kappa Z$
has the contraction one with $\ell'$ and zero with all $\ell_a\in\mathsf C$, $a\ge2$. Take
$$
              c_1=Z_e\cdot Z',\qquad c_2=T_t(\ell',\ell_2,\dots,\ell_m) .
$$
*Dimensions.* For a letter $\ell_1$ of $X$ one has $\lambda=\frac32+g$, $w_1\le\lambda+1+\frac32$ and $w\ge\lambda+3$.
For one of $F$ the dimension $|Z|+n$ is a half-integer and $\lambda$ is an integer. So $w_1=\lambda+\frac12+2$. In
both cases $w_1<w$. $w_2=w-\lambda+|\ell'|<w$. And $w_1+w_2>\lambda+|Z'|+w-\lambda+|\ell'|\ge w+3$. So (21) holds.
*Terms with one line.* A line at $Z_e$ ends at $\ell'$ and gives $T_t(Z'(\xi),\ell_2,\dots)$. Its part of dimension
$w$ is $\sum_{|\gamma|=g}\frac{\xi^\gamma}{\gamma!}T_t(\partial^\gamma Z',\ell_2,\dots)$. A line at $Z'$ leaves $m$
letters, one of them $Z_e(\xi)$ or a derivative, with a dimension larger than $\lambda$. So it is known. As $\xi$
varies, all $T_t(\partial^\gamma Z',\ell_2,\dots,\ell_m)$ are in $\mathcal O_w$.

*When the first case applies.* If $\ell_1$ is a letter of $X$ of level $g\ge1$, one can take all four classes, with
$h=g-1$. Then (23) fails for all of them only if $m-1\ge2D_{X,g-1}+2D_{F,g-1}=2g(2g+3)\ge10$. If $\ell_1$ is a letter
of $F$ of level $g$, one can take the two $X$ classes, with $h=g$. Then (23) fails for both only if
$m-1\ge2D_{X,g}=2(g+1)(g+2)\ge4$. If all letters are gluinos of level zero, there is no $h$. For $m=3$ this is the
dimension $\frac92$, which is excluded. For $m=4$ it is the dimension $6$.

*Second case, $m\ge5$.* Suppose that the first case does not apply. For $m\ge5$ the invariant tensors of $SO(3)$ are
spanned by products of tensors $\delta$ and at most one $\epsilon$. So $t$ can be taken as
$\delta_{a_1a_2}t'_{a_3\dots a_m}$ up to the order. Let $A$ be the set of $\ell_1,\ell_2$ and one more letter
$\ell_3$, such that $A$ contains a letter of dimension $\lambda$. Put $\zeta=\lambda+\frac12$, and let $z,z'$ be
letters of dimension $\zeta$ in two dual classes with a contraction that is not zero at $\xi$. If $\lambda$ is a
half-integer these are $F$ classes, otherwise $X$ classes. Take
$$
        c_1=(\ell_1\cdot\ell_2)(\ell_3\cdot z),\qquad c_2=T_{t'}(z',\ell_4,\dots,\ell_m) .
$$
Let $|A|$ and $|A'|$ be the sums of the dimensions of the letters in $A$ and of the others. (21) holds if $\zeta<|A|$
and $\zeta<|A'|$, since $w_1+w_2=w+2\zeta$. $|A|\ge\lambda+3$. For $|A'|\ge\frac32(m-3)$ there are three
possibilities. For $X$ of level $g\ge1$ it is at least $\frac32(2g(2g+3)-2)>g+2=\zeta$. For $F$ of level $g$ it is at
least $\frac32(2(g+1)(g+2)-2)>g+\frac52=\zeta$. For level zero of $X$ it is at least $3>2=\zeta$. *Terms with one
line.* The line between $z$ and $z'$ gives a multiple of $T_t(\ell_1,\dots,\ell_m)$ with $\ell_1,\ell_2,\ell_3$ at
$\xi$, and its part of dimension $w$ has all letters at $0$. A line between $z$ or $z'$ and a letter $\ell_a$ leaves
the dimension $w+\zeta-|\ell_a|>w$ at least, and a line between two of the $\ell_a$ leaves $w+2\zeta-2\lambda>w$. So
these have no part of dimension $w$.

*Four gluinos of level zero.* Here $w=6$. The invariant tensors with four indices have dimension three. The tensors
$\sum_e\epsilon_{abe}\epsilon_{cde}$ and their permutations span two dimensions, and the third is
$\mathsf s=\delta_{ab}\delta_{cd}+\delta_{ac}\delta_{bd}+\delta_{ad}\delta_{bc}$, which is orthogonal to them. For the
first take $c_1=T_\epsilon(\ell_1,\ell_2,z)$ and $c_2=T_\epsilon(z',\ell_3,\ell_4)$ with $z,z'$ in $F^\pm$ of level
zero, both of dimension $5$. The line between $z$ and $z'$ gives the field. A line between two gluinos leaves the
dimension $7$.

$T_{\mathsf s}$ is antisymmetric in the spinor indices. So it is a multiple of one field, with $\ell_a=\chi_a$ and the
four components $\chi_1,\chi_2$ of $X_+$ and $\chi_3,\chi_4$ of $X_-$. Products of two lower fields do not give it:
the fields of dimension less than six have at most three letters, so a graph with four open gluinos has one line, and
its color tensor is one of the $\sum_e\epsilon_{abe}\epsilon_{cde}$. So use the product with $k=4$,
$$
     c_1=T_\epsilon(\chi_1,\chi_1,\chi_1),\quad c_2=T_\epsilon(\chi_3,\chi_3,\chi_3),\quad c_3=T_\epsilon(\chi_2,\chi_2,\chi_2),\quad c_4=T_\epsilon(\chi_4,\chi_4,\chi_4)
$$
of dimension $\frac92$. We determine the part of $\tau^0_{\mathbf k}$ of dimension $6$ in the direction of
$T_{\mathsf s}$. The open letters are $\chi_1,\chi_2,\chi_3,\chi_4$ without derivatives.

* *The partition into four sets.* The $d^0_{\{i\}}$ are zero. A connected graph has four lines. Each of the four
  fields has one letter that is open, so it has two lines. Lines join $\chi_1,\chi_2$ to $\chi_3,\chi_4$ only. So the
  graph is the cycle $1,2,3,4$. Its color tensor is a multiple of
  $\operatorname{tr}(\mathsf t_a\mathsf t_b\mathsf t_c\mathsf t_d)=\delta_{ab}\delta_{cd}+\delta_{ad}\delta_{bc}$ with
  the matrices $\mathsf t_a$ of the adjoint representation. Its product with $\mathsf s$ is $30$. All contractions
  with this graph are equal, by the symmetry of the $c_i$. The factor of the lines is a product of four components of
  $x\mapsto x|x|^{-4}$ at the differences of the points. Each is real analytic and not identically zero, so for almost
  all points none of them is zero.
* *The other partitions.* A field $\Phi(d_J^0;\psi_J)$ has a dimension at most $5$ or $\frac{11}2$, so at most three
  letters. The open letters are gluinos without derivatives. If a set $J$ has three elements, the other has one, and
  there are at most three letters each. So four are open only with one line. If there are two sets with two elements,
  the same holds. If there is one set $J$ with two elements and two with one, the letters of $\Phi(d^0_J)$ cannot
  contain an $F$, since it would stay open. So it has two gluinos, and with $2+3+3$ letters there are two lines. In
  all cases the graph is a tree, and its vertices carry $\delta$ or $\epsilon$. So the color tensor is one of the
  $\sum_e\epsilon_{abe}\epsilon_{cde}$, and its product with $\mathsf s$ is zero.

So for suitable points the direction of $T_{\mathsf s}$ occurs. This proves the lemma. $\square$

## 8. Proof of Theorem 1

Let $W_1,\dots,W_n$, $f$ and $\mathcal U$ be as in the theorem. For a combination $Y$ of words with supports in
$\mathcal U$ put
$$
        [Y]_*=\inf_E\max_i\|[YW_i]-[EW_i]\| ,                                                                                          \tag{24}
$$
where $E$ runs over the linear space spanned by $1$ and by the words with supports in $\mathcal U$ of at most four
fields, all of dimension less than $w$. This is a seminorm. It is zero on such $E$. We have to show
$[O(v;f)]_*\le CM_{0,q}^{-4/5}$. In all steps only such $E$ occur, since $X_o$ has at most four factors.

*Step 1: thin fields with free coefficients.* By Lemma 5 there are finitely many data of §5 with $k\ge2$ such that the
components of dimension $w$ of their $\tau^0_{\mathbf k}$ span $V_w$ together with $\mathcal T_w$. Fix them, and fix
$\psi\in C_c^\infty$ with $\int\psi=1$. Neither $\tau^0_{\mathbf k}$ nor $\mathcal O_w$ depends on $\psi_{\mathbf k}$.
So we can take $\psi_{\mathbf k}=\psi$ in all of them. The numbers $\varrho$ and $\delta_1$ of §2 are fixed after
this. All terms of $X_o$ except $O(d_{\mathbf k},\psi)_o$ are numbers or words of fields of dimension less than $w$.
So by Proposition 1
$$
       [O(d_{\mathbf k}(o),\psi)_o]_*\le\kappa_q,\qquad \kappa_q:=P_q^CM_{0,q}^{-(w+1)+8\epsilon} .                                                      \tag{25}
$$
By Lemma 4 the component of dimension $w$ of $d_{\mathbf k}(o)$ is that of $\mu_\psi^{-1}\tau^0_{\mathbf k}$ up to
$P_q^CR^{-1/2}$, uniformly in $o$. The first is equal to the component of $\tau^0_{\mathbf k}$ modulo total
derivatives, which are in $\mathcal T_w$. So these components of $\mu_\psi^{-1}\tau^0_{\mathbf k}$ also span $V_w$
together with $\mathcal T_w$.

*Step 2: null fields.* Let $\mathcal N^0$ and $\mathcal N_q$ be the spaces of Schedule field equations for $\bar w=w$.
The components $(w,0)$ of the elements of $\mathcal N^0$ span $\mathcal T_w$: for a field equation times a polynomial
this is clear, and for $\partial_\mu u$ take the element with $\partial_\mu u$ at $(w,0)$ and $u$ at the profile
derivative $\partial_\mu$. Let $V^0\in\mathcal N^0$. By Theorem 1 there are $V_q\in\mathcal N_q$ with $V_q\to V^0$.
The field $O^{[q]}(E_qV_q;\psi_o)$ is a number beside all words. So its seminorm is zero.

*Step 3: all thin fields on one profile.* Let $v_1,\dots,v_p$ be the components of dimension $w$ of the
$\mu_\psi^{-1}\tau^0_{\mathbf k}$ of step 1 and of finitely many elements of $\mathcal N^0$ whose components $(w,0)$
span $\mathcal T_w$. They contain a basis of $V_w$. $E_q$ is triangular, and fields of dimension less than $w$ do not
count in the seminorm. So steps 1 and 2 give for all $o$ with supports in a compact part of $\mathcal U$
$$
        \big[\,O^{[q]}(e_q(v_a+\eta_a(o));\psi_o)\,\big]_*\le\kappa_q,\qquad |\eta_a(o)|\to0\ \text{ uniformly in }o .                                        \tag{26}
$$
Let $\mathsf m_q$ be the maximum of $[O^{[q]}(e_q(u);\psi_o)]_*$ over $|u|=1$, $u\in V_w$, and these finitely many
$o$. It is finite. Write $u=\sum_ay_av_a$ with $|y|\le C$. Then
$\mathsf m_q\le C\kappa_q+C\max_a|\eta_a|\,\mathsf m_q$. So $\mathsf m_q\le2C\kappa_q$ for large $q$.

*Step 4: all profiles.* Let $\varphi$ be any profile of norm at most a fixed constant and $u\in V_w$, $|u|\le1$. The
case $k=1$ of §5 with $c_1=u$ gives $X_o=O(u,\varphi)_o-O(d(o),\psi)_o$ with $d(o)\in V_{\le w}$ and
$|d(o)|\le P_q^C$. By Proposition 1 and step 3
$$
     [O^{[q]}(e_q(u);\varphi_o)]_*\le\kappa_q+P_q^C\,\mathsf m_q\le P_q^C\kappa_q .                                                                          \tag{27}
$$

*Step 5: the sum over the cells.* Let $\sum_{o\in\Lambda_q}\chi((x-o)/a_q)=1$ with $\chi\in C_c^\infty$. Then
$f\chi_o=\varphi^{(o)}_o$ with profiles whose norms are at most $C$. By (4) of Short, for the vector $v$ at $(w,0)$
and the reference level $r$,
$$
        O(v;f)=a_r^4\sum_oO^{[q]}\big(\mathcal L_{q,r}v;f\chi_o\big) .
$$
There are at most $CM_{0,q}^4$ terms. By (6)–(8) of Columns the components of $\mathcal L_{q,r}v$ belong to dimensions
less than $w$, except for one $u'\in V_w$ at $(w,0)$ with $|u'|\le CM_{0,q}^{w-4+\epsilon}$. It is the component of
$e_q(u)$ with $|u|\le P_q^C|u'|$, by Lemma 4 of Short. So by (27)
$$
     [O(v;f)]_*\le CM_{0,q}^4\cdot M_{0,q}^{w-4+\epsilon}\cdot P_q^C\kappa_q\le P_q^CM_{0,q}^{-1+9\epsilon}\le CM_{0,q}^{-4/5}
$$
by (2). By the definition of the infimum there is $E_q$ with the norms in (24) at most $CM_{0,q}^{-4/5}$ with a larger
$C$. This proves (1). $\square$

Three points of this proof should be noted. The seminorm $\mathsf m_q$ occurs on both sides in step 3, and only
$\eta_a\to0$ is used there. The powers are sharp enough because the tuned remainder has the decay of dimension $w+1$,
while the lift and the number of cells together cost the dimension $w$. And the estimate is made with the fixed words
$W_i$ inside the seminorm. No fields are replaced in $W_i$.

## 9. Consequences

**Corollary 1.** *(a) The vectors of $\mathcal H$ that are invariant under $e^{-tH}$, or under all translations, are
in the closed span of the words of the $30$ fields. If the vacuum is unique there, it is unique in $\mathcal H$.*

*(b) Let $V\in\mathcal V_{\bar w}$ be a field that is a number beside all words of fields of dimension at most
$\frac92$ with supports away from its own. Then it is a number beside all words of local fields.*

*Proof.* (a) is Theorem 2 (b), since $\mathcal H$ is that closed span. (b) Let $W$ be a word away from
$\operatorname{supp}f$. By translation invariance let all supports be in $x_4>0$. Apply Theorem 2 (a) to the labels of
$W$ one after the other, beside the others and $O(V;f)$, and also beside the others alone. This gives combinations $E$
of words of dimension at most $\frac92$, away from $\operatorname{supp}f$, with $[O(V;f)E]\to[O(V;f)W]$ and
$[E]\to[W]$ in $\mathcal H$. The scalar products with the vacuum converge. $\square$

**Corollary 2.** *Let $\omega_1$ be the older functional, on the same sequences, and let its vacuum energy $e$ be
zero. The isometry $\mathcal J$ of Older fields, Corollary 2, maps the space $\mathcal H_{\mathfrak M}$ of Forward
cone onto $\mathcal H$. So the operators constructed there and in Rotations act on $\mathcal H$: the Hamiltonian and
the momentum with $H\ge|\mathbf P|$, the closed supercharges $Q_\alpha$, and the unitary representation of the
universal cover of the Poincaré group, with the relations stated there. On words of images under $r$ of fields of
$\mathfrak M$ they act by the formulas there. $H$ and $\mathbf P$ are the generators of the translations of all local
fields.*

*Proof.* $\mathfrak M$ consists of the fields of the multiplet of the current, which have dimensions $3$, $\frac72$
and $4$. It contains the six bilinears and the conserved currents, that is the set $\mathfrak G$ of Cubic generation.
So $\mathcal H_{\mathfrak G}\subset\mathcal H_{\mathfrak M}$, and $\mathcal H_{\mathfrak M}$ is contained in the
domain $\mathcal H_1^{\le9/2}$ of $\mathcal J$. The first and the last space are equal by Theorem 1 of Cubic
generation, as used in Older fields. So $\mathcal H_{\mathfrak M}$ is the domain of $\mathcal J$. Forward cone uses
words at points. They have the same closed span as the smeared ones, since the products are smooth functions of the
points. $\mathcal J$ maps words to words of the images with the same supports. By Theorem 2 (b) its image is
$\mathcal H$. The translations act on the profiles on both sides, and the functionals are invariant under them. So
$\mathcal J$ intertwines them. Theorems 2 and 3 of Forward cone and Theorem 3 of Rotations are statements on
$\mathcal H_{\mathfrak M}$. $\square$

The formula for a rotation or a supercharge on a vector with a field of dimension more than $\frac92$ is not given by
this. It needs that the field is mapped to a field. By (1) it is a limit of words on which the action is known, but
the limits have to be exchanged. This is a separate step.

## 10. Range, check and review

**What this gives and what it does not.** The state space of the local fields of every dimension is that of the $30$
lowest fields. This is relevant for the parts of D08, D12, F05, F06 and F09 that ask for the full algebra of local
fields. Not shown are: covariance under rotations, Ward identities or locality for the fields of dimension five and
more, a rate in Theorem 2, a statement on coinciding arguments or on measured links, uniqueness of the vacuum, a gap,
and $e=0$ for the sequences of the common schedule. Everything is conditional on the packets cited and on their
November inputs. The estimates of Columns, Products, Reflection, Limits and Short are used as stated. We did not prove
them again.

**Finite check.** [The checker](check_overlap_schedule_generation_dec26.py) makes 146760 comparisons. It tests

* the color tensors, the statement on factors $\delta$ for five and six indices, the contraction with $k=4$, and the
  colors of trees;
* the free contractions, the numbers (22) and the statement on jets for $g\le3$ and $n\le g+2$, by exact ranks modulo
  a prime;
* Lemma 5 for $w=5,\frac{11}2,6$, by the ranks of random products of lower fields with their full free coefficients.
  At $w=6$ products of two fields miss one field, and $T_{\mathsf s}$ completes them;
* the dimensions and (23) in both cases of Lemma 5, for all lists of up to thirteen letters of the lowest levels in
  the four classes;
* (15), the choice of $R$ and $K_q$ in §2, and the final power;
* Lemma 1 in a finite model with exact numbers, and (11) for two and three labels with polynomials in two variables.

It tests no estimate of the packets, and it does not test Lemma 2 or Proposition 1.

**Review.** Two separate agents of the same model family as the author read the note. One read the analysis, the other
the free part and the checker. They share blind spots with the author. They found no wrong theorem, given the packets.
The first one found three errors in the text. The proof of Corollary 2 described $\mathfrak M$ wrongly. The bound of
four factors in Theorem 1 was not proved, because the seminorm (24) allowed words of any length. And the translation
to a grid link plane was made for scalars that are not invariant under it. It also asked for the reasons for one root
in §3, for a condition on $l_0$ in §6, and for the order of the choices in §8. The second one asked for the last step
on jets, for the remark on single letters, and for a statement on which profiles must be disjoint. It found one
comparison in the checker that was always true. It ran its own code for Lemma 5 at the dimensions $6$ to $\frac{15}2$
in several sectors, with the result of the lemma. All of this is repaired. The first agent read the repairs again and
accepted them, with changes of wording that are made. This supports no grade. A reading by another model family is
asked for, above all of (4) and Lemma 1, of Lemma 2, of Proposition 1, and of steps 1 to 3 in §8.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
