# The complete breaking on the common schedule, for all local sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E11, with parts of E08.2 and E10.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**. Use
[the current identity](ward20_current_and_defect.md),
blob **b329e53892664337843c780a5750c964309e57af**,
[the breaking note](overlap_complete_breaking_dec26.md),
blob **5a929d45142dc5b2042a37236fb186f63c0bc7cb**,
[the supercurrent note](overlap_supercurrent_separated_dec25.md),
blob **c7243f773b7215c5e43a3654569860108ad099b8**,
[the note on field equations](overlap_field_equations_dec26.md),
blob **03137729b0077af437f84542206828fbeeda1e5b**,
[Common](overlap_schedule_common_dec26.md),
blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
[Integration](overlap_schedule_step_dec26.md),
blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
[Columns](overlap_schedule_columns_dec26.md),
blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
[Products](overlap_schedule_products_dec26.md),
blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
[Reflection §5](overlap_schedule_reflection_dec26.md),
blob **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**,
[Limits](overlap_schedule_limits_dec26.md),
blob **6cb1cb6755310124994ad9b99596bf95b2c66336**, and
[the joint limits](overlap_joint_schedule_limits_dec26.md),
blob **61cffc261002b5877ff8a6035100c614e8fbff8b**.

The lattice action breaks supersymmetry. The breaking note expands the complete breaking operator $b$ beside fields
of dimension at most four, for a fixed block ratio $L$. Two restrictions of that note are removed here with the
common schedule, on which the block ratio grows towards the cutoff.

* **Classical coefficients.** The current that is conserved in the limit is a combination of two lattice currents,
  and the relative weight $q_N$ of the two variations in the symmetry need not be one. For fixed $L$ only
  $|q_N-1|\le C/L+o(1)$ was known. Here $q_N\to1$, and the coefficients of the bare current tend to those of the
  naive lattice current $S_\mu$ (Theorem 1). For the charge $-1$ each of the six contributions to the breaking has a
  local field whose bare coefficients tend to zero, separately (Theorem 2).
* **All local sources.** The breaking of the modified symmetry, with the weight $q_N$ and the modified current, tends to
  zero in the normalization of the current. This holds beside products of gauge-invariant local fields of **every**
  dimension, at coincidences too, up to local contacts of the dimensions that power counting and chirality allow. The
  error is at most a power of the lattice spacing (Theorem 3). So a normalized limit $J^u$ of
  the current is conserved beside all these fields at a positive distance (Corollary 2). That it is nonzero is
  not shown here.

Theorem 1 does not say that the naive current $S_\mu$ itself converges to the conserved current: see §3. The result
is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes. $m=0$.
No grade is changed here.

## 1. The schedule and the rows

**Schedule.** Use the massless trajectory and the levels $s=0,\dots,N$ of Common (1)–(3). A step
$s+1\to s$ has the ratio $L_{s+1}=L(J_{s+1})$, and $J_s$ grows without bound. Put
$M_{i,s}=a_i/a_s\ge1$ for $i\le s$. $C_j$ is a constant that is fixed before $L(j)$. By the last
remark in the theorem of Common §1 finitely many further lower bounds on $L(j)$ are allowed for
each $j$. We need
$$
           L(j)\ \ge\ (4\,C_j)^{1000j},\qquad C_j\ge j ,                                                            \tag{1}
$$
for the constants $C_j$ that occur below. There are finitely many for each $j$, and they use
neither $L(j)$ nor the delays. So $L(j)\to\infty$, and
$\prod_iC_{J_i}\le C_\epsilon\prod_iL_i^\epsilon$ for each $\epsilon>0$ on every list of steps.

**Rows.** Let $\mathcal E_1,\mathcal E_2$ be the rows (9), (9a) of the supercurrent note at the
level $N$, for plus output spin, with both charges. $\mathcal E_1$ is the gluino equation
contracted with the curvature, and $\mathcal E_2$ the gauge equation contracted with the gluino.
Let $O_1=(ht_N)^{-1}\sum_\mu\partial^c_\mu S_\mu$ and $b=\mathcal E_1-\mathcal E_2-O_1$, as in (1)
of the breaking note. $b$ is the sum of six contributions $b_i$, in the table there. For each
polynomial $E$
$$
   \omega_{d,N}\big((\mathcal E_1-q\,\mathcal E_2)(f)\,E\big)=\omega_{d,N}\big(\delta^q_f E\big),                                               \tag{2}
$$
where $\delta^q_f$ is the explicit variation, with the variation of the links multiplied by the
number $q$. This is (2) there and its proof.

**Lemma 1.** *At the level $N$ the parts of definite charge of $f\mathcal E_1,f\mathcal E_2,fO_1$
and $fb_i$ are admissible raw insertions for Columns and Products, with one occurrence. Their cost
at the first step is at most $C_{J_N}$.*

*Proof.* The stencils $\gamma(F)\cdot X$, $\nabla F\cdot X$ and $E^W_\nu\cdot X$ have finite
range. They are treated like the raw fields in §2 of [Fixed marks](overlap_order_marks_dec26.md),
blob **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**, with derivatives in the links up to the order
$J_N+1$. On a failed test only the values are needed. There the derivative of the collar is at
most $C\beta^{C}e^{-c\beta}$ relative to the reference of the weight. By Integration (3), (4) the
startup gain $e^{-c_jS_N^2}$ there pays the powers of $\beta$ and of $t_N^{-1}$.

The kernels $D$ and $\mathcal X_\nu D$ have infinite range. Use the expansion of §2 of [the
rotation note](overlap_occupied_rotation_dec24.md), blob
**9b74dea22bc3b6cf0aa8807c834afbf127780494**. With $T=1-H^2/256$ and a fixed integer $k$ the power
$T^{jk+r}$ is a product of $j$ blocks $T^k$ and of $r<k$ factors $T$. An entry of a block,
truncated off the support as there, is a bounded smooth function of the links in two balls of the
fixed radius $2k+2$. The sum over all chains of $n$ blocks with one end fixed is at most
$Ce^{-cn}$, and at most $C_{J_N}e^{-cn/2}$ with $J_N+1$ derivatives in the links, near rough
plaquettes too. The blocks must be formed before the absolute values are taken, since the sum over
single paths does not converge. $\mathcal X_\nu$ acts on one factor, and the trace in (9a) of the
supercurrent note is a sum over closed chains through the varied link.

So each row is an absolutely convergent sum of raw stencils, each on a chain of $n$ balls of fixed
radius. Fixed marks §2 uses the radius of a stencil in two places. The cost gets a factor
$(1+n)^{C_j}$. The cover of a chain has at most $C(1+n/b_N)$ cells, not the number $(n/b_N)^4$ of
a filled ball, so it costs $e^{Cn/b_N}$. This is also the count in §5 of [the note on both
deletions](overlap_composite_contacts_dec25.md), blob
**02e29204efe6f5ff3735143eb36d3046fb870056**. Both are paid by $e^{-cn/4}$. The number of sites
from which one failed plaquette is reached is not needed to a power, because the row occurs once.
$\square$

**One label.** For a row $G(f)=\sum_of(a_No)G(o)$ let the array at the level $s$ be the sum over
the bare sites $o$ of the transports of $G(o)$, at the root that is the ancestor of $o$. The
profile is read at $o$. So we can measure it in units of $a_s$,
$$
         \|f\|_s=\max_{k\le3}a_s^k\sup|\partial^kf| .                                                              \tag{3}
$$
The norm of the schedule for several labels uses $\rho_s=b_s^2a_s$ instead. It is larger, so each
bound with (3) holds in that norm too. The reverse is false by a power of $b_s$. This matters for
Theorem 1, since $b_N$ is much larger than $L_N$.

Take the charge $-1$ first. The readings of the channel are
$c=(v,x)\in\mathbb C^2\oplus\mathbb C^3$, by (4) of the supercurrent note: $v$ belongs to the
currents $S_\mu,T_\mu$ on $a\,\partial_\mu f$, and $x$ to $O_1,O_2,O_3$. The field $\epsilon XXX$
does not occur.

**Lemma 2.** *There are arrays $\mathcal D_s[c]$ with the readings $c$ and matrices $\mathcal M_s$
with*
$$
 \sum_{u\text{ child of }o}T_s\mathcal D^u_{s+1}[c]=\mathcal D^o_s[\mathcal M_sc],\qquad \|\mathcal D_s\|\le C_{J_s},\qquad
 \big\|L^{1/2}\mathcal M_s-H_s\big\|\le C_j/L ,                                                                    \tag{4}
$$
*$L=L_{s+1}$, $j=J_{s+1}$, with a number $H_s\in[\frac12,2]$. An array $G$ in the channel with
zero readings obeys*
$$
       \Big\|\sum_uT_sG^u_{s+1}\Big\|_s\le C_jL^{-3/2}\,\|G\|_{s+1} .                                                       \tag{5}
$$

*Proof.* This is the proof of (6) and of Theorem 2 of the supercurrent note, with (2) of Columns
in the place of Theorem 1 there. The weights through $\frac{11}2$ are admitted at every level. We
list what is used. For arrays without readings below the weight $w$ the first line of Columns (2)
gives $C_jL^{-w}$ for the array, and the second line gives $L^{-w}H_w$ for the reading at $w$ and
an error $C_jL^{-w-1}$, for the lower readings as well. The channel has no reading at $\frac72$ on
a constant profile. This uses the signed permutations of the axes, which all choices of the
integration respect by Reflection §5.

*(5).* Expand $f$ at the root of the child $u$. The constant part has no readings at $\frac72$ and
$\frac92$, so it costs $C_jL^{-11/2}$. The linear part has $P_{7/2}G(\ell_\mu)=0$, since $v=0$,
and costs $L^{-1}C_jL^{-9/2}$. The rest costs $L^{-2}C_jL^{-7/2}$. There are $L^4$ children.

*(4).* $\ell_\mu$ at the parent is $L^{-1}\ell_\mu+\delta_\mu/L$ at the child, with
$|\delta|\le L$. The constant part contributes $C_jL^{-9/2-1}$ to $v$. The linear part contributes
$L^{-1}(L^{-7/2}H v+O(C_jL^{-9/2}))$. The reading $x$ is $L^{-9/2}Hx$ up to $C_jL^{-11/2}$. All
five fields have one curvature and one letter. So $H_w$ of Columns (2) is the same number
$(t_s/t_{s+1})(h_s/h_{s+1})$ for them, and it is in $[\frac12,2]$ by Integration (1) and since
$t_s/t_{s+1}\in[1,2]$. $\mathcal D_s$ is defined by the first equation in (4), from the raw
stencils at $N$. Its norm is bounded as in Columns §3: split the fields at $s+1$ into stencils
with a cost $C_{J_s}$ and an array without readings, which costs $C_jL^{-3/2}$ relative to
$L^{-1/2}$. $\square$

By (1) and (4)
$$
          \|\mathcal M_s^{-1}\|\le4L^{1/2},\qquad \|(\mathcal M_i\cdots\mathcal M_{s-1})^{-1}\|\le M_{i,s}^{1/2+1/1000}\qquad(i\le s) .           \tag{6}
$$

## 2. Classical coefficients

Let $\mathcal E$ be the part of charge $-1$ of one of the two equations. As in (13) of the
supercurrent note define $c_N$ as its reading, $Q_N=\mathcal E-\mathcal D_N[c_N]$, and $z_s$ as
the reading of $\sum_uT_sQ_{s+1}$. Then the array of $\mathcal E$ at the level $s$ is
$\mathcal D_s[\mathcal M_s\cdots\mathcal M_{N-1}w-r_s]+Q_s$ with
$$
     w(\mathcal E)=c_N+\sum_{s<N}(\mathcal M_s\cdots\mathcal M_{N-1})^{-1}z_s,\qquad r_s=\sum_{i<s}(\mathcal M_i\cdots\mathcal M_{s-1})^{-1}z_i .      \tag{7}
$$
Choose $k_1,k_2$ with $|k_1|^2+|k_2|^2=1$ such that the coordinate $x_3$ of
$w=k_1w(\mathcal E_1)+k_2w(\mathcal E_2)$ vanishes, with $k_1>0$, and put
$$
     q_N=-k_2/k_1,\qquad \hat u=(x_1,x_2)-v,\qquad \Delta_N=k_1\,(\mathcal E_1-q_N\mathcal E_2)^{(-)}-\mathcal D_N[w],\qquad b^{\rm ren}=k_1^{-1}\Delta_N .        \tag{8}
$$
So $\mathcal D_N[w]$ is, up to currents on profiles $O(a_N^3)$, the divergence of
$\hat u_1S_\mu+\hat u_2T_\mu$, by (14) there. $\hat u_1S_\mu+\hat u_2T_\mu$ is the bare lattice
current whose normalized limit is conserved.

**Theorem 1.** *For the cutoffs $N$ of the schedule, uniformly in the period,*
$$
   \boxed{\ |q_N-1|+\big|\hat u/k_1-(1,0)\big|\ \le\ L(J_N)^{-9/10}+o(1)\ \longrightarrow\ 0\ }\qquad(N\to\infty).                 \tag{9}
$$
*The term $o(1)$ is the error of the classical readings (11) of the supercurrent note. The same
holds for minus output spin.*

*Proof.* By (5) and (4)
$$
        |Q_s|+|z_s|\le C_{J_N}\prod_{i=s+1}^{N}\big(C_{J_i}L_i^{-3/2}\big) .                                               \tag{10}
$$
With (6), step by step, the term $s$ in (7) is at most $C_{J_N}\prod_{i=s+1}^N(4C_{J_i}L_i^{-1})$.
By (1) this is at most $\frac1{100}L_N^{-9/10}$ for $s=N-1$, and each earlier step gains at least
a factor $\frac13$. So
$$
       \big|w(\mathcal E)-c_N\big|\le\tfrac1{50}\,L_N^{-9/10},\qquad L_N=L(J_N) .                                             \tag{11}
$$
By Lemma 3 of the supercurrent note $c_N(\mathcal E_1)=(0,0;1,0,1)+o(1)$ and
$c_N(\mathcal E_2)=(0,0;0,0,1)+o(1)$. That proof is a computation at the level $N$ with the links
at identity. Its errors are $t_N$, $h^2g^2/t_N$ and $\kappa/\beta$ with the current weight
$h=h_N$, and they tend to zero by Integration (3). The third coordinate gives
$k_1(1+\epsilon_1)+k_2(1+\epsilon_2)=0$, so $k_1\ge\frac12$ and
$q_N=(1+\epsilon_1)/(1+\epsilon_2)$. The others give $w/k_1=(0,0;1,0,0)+O(\epsilon)$, where
$\epsilon$ is at most (11) plus $o(1)$. $J_N\to\infty$ by Common §1, and $L(j)\to\infty$ by (1).
All constants belong to arrays. The arrays contain the fitted couplings, which can depend on the
period, but the bounds are uniform in it. $\square$

So the bound $C/L$ in the earlier notes comes from the finest step alone. The corrections of all
other steps are smaller by the factors in (10).

**Contributions.** Let $b_i^{(-)}$ be the part of charge $-1$ of one of the six contributions: the
lattice errors of the product rule and of the Bianchi identity, the force of the Wilson action
minus the curvature, the collar, $2D-K$, and the variation of the overlap operator with (9a)
there. As in (7) it has a vector $w^i$.

**Theorem 2.** *For each $i$ separately $|w^i|\le L(J_N)^{-9/10}+o(1)\to0$, uniformly in the
period. In units of the bare stencils (7) of the supercurrent note $b_i^{(-)}$ is the local field
$\mathcal D_N[w^i]$ plus a row whose array at the level $s$ is at most a constant times (10).*

*Proof.* By Lemma 1 of the breaking note, with the correction there, the reading of each
contribution at the level $N$ has $v=0$ and $x\to0$. The rest is (7), (10) and (11). $\square$

So each artefact, also the difference between the gauge force and the lattice curvature, the
collar and the variation of the fermion determinant, contributes less than the naive current at
the cutoff, coefficient by coefficient.

## 3. What the limit of the coefficients does not say

Let $\rho_N$ be the norm of $\mathcal M_0\cdots\mathcal M_{N-1}$ and $a_N\Lambda_N$ the size of
the image of $\hat u$, as in the breaking note. By the first bound in (6), and since
$L(j)\to\infty$,
$$
          a_N\Lambda_N\ge c_\epsilon\,M_{0,N}^{-1/2-\epsilon}\qquad(\epsilon>0) .                                       \tag{12}
$$
(6) bounds the ratio $\rho_N/(a_N\Lambda_N)$ by $C_\epsilon M_{0,N}^\epsilon$ only. So a bare
admixture of $T_\mu$ that tends to zero can still have a finite effect. Perturbation theory
suggests that it does. The part of $T_\mu$ in the $\gamma$-trace of the current grows like
$x_N\sim g_0^{-2}$ relative to the conserved current, as the anomaly multiplet requires. The
coefficient $\hat u_2/\hat u_1$ is of order $g_0^2$. The product is finite. This is an expectation
and not a proof. We do not claim any of the following.

* $S_\mu$, normalized by one number, converges to the conserved current.
* The breaking $b$ of the original symmetry with the original current vanishes in the
  normalization of the current.
* The local field $\mathcal D_N[w^i]$ of a single contribution in Theorem 2, or
  $(1-q_N)\mathcal E_2$ at coincidences, vanishes after division by $a_N\Lambda_N$.

The finite mixing with $T_\mu$ is needed, as on every lattice. Theorem 1 says that its bare
coefficient tends to zero.

## 4. The normalized breaking beside all local sources

**Sources.** Let $O_1,\dots,O_m$ be gauge-invariant local fields of the weights
$\Delta_1,\dots,\Delta_m$, with any number of curvatures, letters and derivatives, as in Columns
§1. We may assume that each has a definite charge. $T_N(O_1\cdots O_m)(\Phi)$ is the product with
the subtractions of Products §§2–4 at the cutoff $N$ and period $d$. $W$ is a second product of
such fields, and of centered auxiliary observations at a fixed level, at a positive distance from
the supports of $f$ and $\Phi$, with the margins of Limits §3 and Reflection §5.

**Breaking.** Let $G$ be one of
$$
        G^{(-)}=(a_N\Lambda_N)^{-1}\,b^{\rm ren},\qquad G^{(+)}=(a_N\Lambda_N)^{-1}\,b^{(+)} ,                              \tag{13}
$$
where $b^{(+)}$ is the part of charge $+1$ of $b$ or of $\mathcal E_1-q_N\mathcal E_2$. $G$ is a
label of weight $\frac92$. For $J\subset\{1..m\}$ put $w_J=\frac92+\sum_{i\in J}(\Delta_i-4)$.

**Theorem 3.** *For each nonempty $J$ there is a local field $c_N(G;O_J)$ at one point, linear in
$G$ and multilinear in $O_J$, that does not depend on the other labels, on $f,\Phi$ and on $W$,
such that*
$$
 \boxed{\ \Big|\,\omega_{d,N}\big(G(f)\,T_N(O_1\cdots O_m)(\Phi)\,W\big)
        +\sum_{J\ne\varnothing}\pm\,\omega_{d,N}\big(c_N(G;O_J)\,T_N(O_{J^c})(f\otimes\Phi)\,W\big)\Big|\le C\,a_N^{1/20}\ .}       \tag{14}
$$
*$C$ depends on the fields, $f,\Phi,W$ and $d$, and (14) holds for $N\ge N_0(d)$. For $G^{(+)}$
the period $d$ has to be large, and the cutoffs and periods are chosen in the subsequences of the
earlier limit $\omega_\infty$. $c_N(G;O_J)$ is a sum of a number and of fields of weight $w'$ with
$n$ derivatives on the profile, with*
$$
      w'+n\in\{w_J,\,w_J-2,\,w_J-4,\dots\}\ \text{for }G^{(-)},\qquad w'+n\in\{w_J-1,\,w_J-3,\dots\}\ \text{for }G^{(+)},                          \tag{15}
$$
*$w'\ge3$ or $w'=0$, and coefficients at most $C_\epsilon a_N^{-(w_J-w'-n)-\epsilon}$. If the
supports of $f$ and $\Phi$ are disjoint, the sum in (14) is zero.*

*Proof.* *One label, charge $-1$.* By (7) and (8) the array of $\Delta_N$ at the level $s$ is
$Q_s-\mathcal D_s[r_s]$, for the combination of the two equations. By (6) and (10) $|r_s|$ is at
most $C$ times the right side of (10), as in the proof of Theorem 1. So with (12), and since
$C_{J_N}\le C_\epsilon M_{0,N}^\epsilon$ by Integration (3),
$$
  |G_s|\le C_\epsilon M_{0,N}^{1/2+\epsilon}M_{s,N}^{-3/2+\epsilon}
        =C_\epsilon M_{0,s}^{1/2+\epsilon}\,M_{s,N}^{-1+2\epsilon}\le C_\epsilon M_{0,s}^{1/2+\epsilon}\,\omega_s,\qquad
        \omega_s=M_{s,N}^{-1/20} .                                                                                        \tag{16}
$$

*One label, charge $+1$.* By Lemma 2 of the breaking note this channel has one reading $y$ of
weight $\frac72$ on a constant profile and none on a linear profile or of weight $\frac92$. As in
(5) there the array is $\mathcal D_s^+[y_s]+G'_s$ with $|G'_s|$ at most (10), and
$y_s=M^+_s\cdots M^+_{N-1}y$ with one number $y$, where $\frac14L^{1/2}\le|M_s^+|\le4L^{1/2}$. So
$b^{(+)}$ is $y$ times the raw stencil $R^+(f)=\sum_of(a_No)\,(ht_N)^{-1}\gamma(F)\cdot X_+$ plus
the row $G'$. By (3) there $b^{(+)}=\mathcal E_1^{(+)}-\mathcal E_2^{(+)}$. The same holds for
each of the two rows, so also with $q_N$. By (10) of the supercurrent note both terms have
exponentially small expectations with a separated word.

To bound $y$ we need a lower bound for $R^+$. The measure at the cutoff $N$ is the original one,
with the same spacing and coupling, by Common (1). Choose the schedule inside the cutoffs along
which the earlier functionals with the fixed ratio $L_1$ converge to $\omega_\infty$. Common §1
allows this, since it starts from any infinite set of depths. By Lemma 1 of [the algebra
note](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**,
and its proof the renormalized current there has a nonzero value with its reflection, for suitable
profiles $f,g$ with disjoint supports, large $d$ and $N\ge N_0(d)$. Each of the two renormalized
currents is the raw one times a number that is at most $M_{0,N}^{-1/2+\epsilon_1}$, with
$\epsilon_1\le\frac1{100}$ for $L_1$ large. The factors $(ht_N)^{-1}$ of the two integrations
differ by powers of logarithms, and we include them in $\epsilon_1$. So
$|\omega_{d,N}(R^+(f)R'(g))|\ge c_dM_{0,N}^{1-2\epsilon_1}$, where $R'$ is the raw reflected
current. In the present integration $R'$ has arrays at most
$C_\epsilon M_{0,N}^{1/2+\epsilon}M_{0,s}^{-1/2+\epsilon}$. So by the last step of this proof, for
two labels at a positive distance,
$|\omega_{d,N}(G'(f)R'(g))|\le C_{d,\epsilon}M_{0,N}^{-3/2+1/2+2\epsilon}$. Together
$$
        |y|\le C_{d,\epsilon}\,M_{0,N}^{-2+2\epsilon_1+2\epsilon},\qquad |y_s|\le C_{d,\epsilon}\,M_{s,N}^{1/2+\epsilon}M_{0,N}^{-2+2\epsilon_1+2\epsilon} .      \tag{16a}
$$
With (12) both parts of $G^{(+)}$ obey the last bound in (16), with a constant that depends on
$d$. So the bound on the coefficients after (15) has such a constant too.

*Several labels.* Let $I=\{G\}\cup J$. Use the recursion (4) of Products with $G$ as one more
label of weight $\frac92$: its array is given at the level $N$, $Q_N(I)=0$ for $J\ne\varnothing$,
and the readings through the weight $w_J$ are zero at the level $r_I$ of (2) there. We claim
$$
    |G_s(I)|+|Q_s(I)|+|z_s(I)|+|v_s(I)|+|W_s(I)|\le C_{\epsilon,I}\,M_{0,s}^{w_J-4+\epsilon}\,\omega_s\qquad(0\le s\le N) .                \tag{17}
$$
This is the second line of (6) there, with $N$ in the place of $t-1$, and with the same proof. In
each term of the forcing (7) there exactly one factor contains $G$, and it has the factor
$\omega_{s+1}=L^{1/20}\omega_s$. The other factors obey the first line of (6). The linear
multiplier on arrays without readings is $C_jL^{-1}$ in the units $M_{0,s}^{w_J-4}$, and
$C_jL^{-1+1/20+\epsilon}\le\frac14$. For the upward recursion $\omega_i\le\omega_s$ for $i\le s$.
There is no change of the output maps, since $G$ is an array on the same integration. At the first
step the raw row has the cost of Lemma 1. Below $r_I$ there are finitely many steps.

*Scalars.* Subtract the local parts (8) there. They are the numbers in $c_N(G;O_J)$. By (17),
summed over $s\le N$, they obey the stated bound. With (17) the remainders sum to at most
$C\sum_sM_{0,s}^{-9/10}\omega_s\le C'M_{0,N}^{-1/20}$, as in (9) there.

*Expectation.* The coefficient that contains $G$ once in the exponential of Products §4 is the sum
in (14), with $c_N(G;O_J)=\mathcal D_N[v_N(I)]$ minus the local scalars. Take a fixed level $s$.
By (17), the bounds (6), (10) of Products for the other labels, and the proof of the second line
of Limits (1), which distinguishes one factor in the same way, the density of the word at the
level $s$ is at most $C_{s,d}\,\omega_s$ relative to the vacuum. Sets that meet both $W$ and the
other labels have the additional factor of Products (10). Integrate the levels below $s$, beyond
the onset $N_0(d)$ of the vacuum bound. This gives (14), since $\omega_s=M_{s,N}^{-1/20}$.

*(15).* Lemma 3 of the breaking note does not use the bound on the dimensions. Rotation by $-1$
acts on $X_\pm$ by a common sign times $\pm1$ and on each derivative by $-1$. So the number of
letters of minus chirality plus the number of derivatives is conserved modulo two in each
coefficient, when the parity of the number of letters is. The charge is conserved modulo four. As
there this gives $w'+n\equiv\frac92+\sum_J\Delta_i$ for $G^{(-)}$ and $\frac72+\sum_J\Delta_i$ for
$G^{(+)}$, modulo two, and $w_J\equiv\frac92+\sum_J\Delta_i$. A number has $w'=0$. The subtraction
has $w'+n\le w_J$. The size of the coefficient follows from (17) at $s=N$: a stencil of weight
$w'$ with $n$ derivatives has the factor $a_N^{w'-4}\rho_N^n$ in physical units.

If the supports of $f$ and $\Phi$ are disjoint, the profile of $c_N(G;O_J)$ vanishes. $\square$

So for the charge $-1$ no contact of the classes $w_J-1,w_J-3,\dots$ occurs, which would have odd
powers of $1/a$. This is a consequence of the exact lattice chirality. For fields of dimension at
most four only the marginal contacts are left apart from numbers, as in the breaking note. Beside
one current, numbers of the orders $a^{-2}$ and $a^{-4}$ are allowed.

**Corollary 1 (the Ward identity).** *Let
$\mathcal J_N(f)=-(a_N\Lambda_N)^{-1}\mathcal D_N[w]\,(f)$. This is the normalized current $J_\mu$
on $\partial_\mu f$, up to currents on profiles $O(a_N^{3/2})$. For all sources as above,
$N\ge N_0(d)$,*
$$
 \begin{aligned}
 \omega_{d,N}\big(\mathcal J_N(f)\,T_N(O_1\cdots O_m)(\Phi)\,W\big)
   =&-\frac{k_1}{a_N\Lambda_N}\,\omega_{d,N}\big(\delta^{q_N}_f\,\big[T_N(O_1\cdots O_m)(\Phi)\,W\big]^{[1]}\big)\\
    &-k_1\sum_{J\ne\varnothing}\pm\,\omega_{d,N}\big(c_N(G^{(-)};O_J)\,T_N(O_{J^c})(f\otimes\Phi)\,W\big)+O(a_N^{1/20}) .
 \end{aligned}                                                                                                      \tag{18}
$$
*Here $q_N\to1$, and $[\,\cdot\,]^{[1]}$ is the part of the word of charge $+1$.*

*Proof.* (8), (2) for this charge, and (14). $\square$

There is no subtraction between $\mathcal J_N$ and the $O_i$ in (18). So the left side need not
converge at coincidences, and the currents on profiles $O(a_N^{3/2})$ cannot be dropped there,
since they meet contacts with powers of $1/a_N$. Beside fields at a distance they vanish in the
limit.

**Corollary 2 (conservation).** *In the limit of Limits §1, first in the cutoff and then in the
period, there is a unit vector $u$ such that the current $J^u=u_1S+u_2T$, renormalized by
Products, obeys $\omega(J^u_\mu(\partial_\mu f)\,W)=0$ for all products $W$ of local fields of any
dimension, with coincidences in $W$, at a positive distance from the support of $f$. $W$ can also
contain measured links, elementary fields and gauge averages of the list of the joint limits. The
same holds for the other output spin.*

*Proof.* If $m=0$, then (18) has only the first term on the right, with the variation of $W$. By
(2) this term is the expectation of the two equations beside $W^{[1]}$, the part of $W$ of charge
$+1$ modulo four. We use the exact formulas (1) and (4) of the note on both deletions. (1) holds
at fixed links for every word in the letters $X$, and (4) after the integration over the links,
for words that do not depend on the varied links. There is no letter $X^\dagger$ in them. Write
$W^{[1]}$ in the finest links and letters. By the margins these are at a distance at least
$\delta_0/(2a_N)$ from the support of $f$, and the conditional choices in $W$ do not depend on the
varied links, by Reflection §5. What remains are words in which one or two letters of $W$ are
deleted, with one of the kernels
$$
        [(1-D)C^{-1}]_{ij},\qquad (\mathcal X_\nu D)_{lk},\qquad (\mathcal X_\nu D\,C^{-1})_{il},\qquad (\mathcal X_\nu D\,C^{-1})_{lm} .
$$
Here $i$ and the varied link are at $o$, the deleted letters $j,l,m$ are in $W$, and $k$ is the
place of a letter $X$ anywhere. By the expansion in Lemma 1 each kernel is a sum over chains that
contain $o$ and a site of $W$, with at least $c\,\delta_0/a_N$ blocks, so it is at most
$Ce^{-c\delta_0/a_N}$.

No array is needed for these words. Lemma 1 of the note on both deletions bounds the integral of
the absolute value of a word of $n$ microscopic letters by $2^ne^{CV_0}(Cn\,x_N)^{n/2}$ times the
vacuum, also with a bounded factor that depends on the whole history. It concerns the microscopic
measure, which is the same here at the retained depths and periods, by Common (1). The word $W$
with its counterterms has a number of terms and coefficients at most $C_{W,d}\,a_N^{-C}$. So the
first term on the right is at most $C_{W,d}\,a_N^{-C}e^{-c\delta_0/a_N}$, also after division by
$a_N\Lambda_N$, and tends to zero. At each period the unit vectors have a limit point $u_d$ along
a further subsequence of the cutoffs, chosen for all selected periods at once. It can depend on
$d$, because the fitted couplings can. Choose a further subsequence of periods with $u_d\to u$.
The distributions are linear in the vector and bounded uniformly in $d$, by (8) of Limits, so the
identity passes to $\omega_\infty$ with $u$.

For measured words use (1) of the joint limits at a fixed period and (3) of [the joint volume
note](overlap_joint_schedule_volume_dec26.md), blob **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**,
for the volume limit. They write the measured data as a finite measure times the functional of the
local fields and the auxiliary observations, and the last argument includes such observations.
$\square$

The corollary does not say that $J^u$ is nonzero in the limit. The two notes on limits do not show
this for any field. The comparison with the earlier current, which is not zero, is the next claim
of the authors of the schedule in the discussion file of 26 December.

## 5. What this gives and what it does not

For the clauses of E07.2:

* **All sources, couplings and growing sums.** (14) holds for gauge-invariant local sources of
  every fixed number and dimension, with any coincidences, on the trajectory of the one selected
  target $x_*$. The factors $g$, $h$ and $t_N$ of the rows are included in the normalization. The
  number of sites in the support of $f$ grows like $a_N^{-4}$. $f$ can be any smooth antiperiodic
  function on the torus.
* **Rough boxes.** There is no reconstruction map on this route. Links with rough plaquettes are
  included in Lemma 1 and (17), with all zero modes, and no volume fraction is used. Whether this
  answers the clause is a question for the grade review.
* **Curvature.** The difference between the Wilson force and the divergence of the **lattice**
  clover is one of the contributions in Theorem 2, in the same functional. An identification of
  the renormalized field with a continuum curvature is not given.
* **Mixing and matching.** The mixing is one coefficient $q_N$ and one vector $\hat u$. They tend
  to the classical values. The bare mass is zero, and no critical mass has to be tuned, by the
  exact chirality.

It does **not** give the following.

* The statements in §3 on the unmodified current and breaking.
* The coefficients of the contacts in (14), or a limit of the two sides of (18) at coincidences.
  For fields of dimension at most four, and for the multiplet of the current, the finite contacts
  are determined in [the note on coinciding points](overlap_coinciding_ward_dec25.md) and [the
  breaking note](overlap_complete_breaking_dec26.md), with the products defined there.
* Bounds on expectations at a finite cutoff that are uniform in the period, for either charge.
  Only the bounds on arrays for the charge $-1$ and Theorems 1 and 2 are uniform.
* Elementary gluinos, open color indices, measured links and loops **at** the position of the
  breaking. They are admitted only at a distance, in Corollary 2.
* A rate in (9) better than $L(J_N)^{-9/10}$, which decreases very slowly. We expect $g_0^2$.
* An identification of the normalized current here with the one of the earlier integration with
  fixed $L$. The microscopic trajectory is the same, but the two prescriptions are fixed
  separately.
* The commutator of two variations, sources whose number grows with the cutoff, a mass $m>0$, or
  other center backgrounds.

## 6. Finite check

    python3 -I -B -W error check_overlap_schedule_breaking_dec26.py

[The checker](check_overlap_schedule_breaking_dec26.py) tests

* the exponents in (4), (5), (11), (16), (16a) and (17), with rational numbers;
* the rule (15) for one and two labels of weight at most six, for all classes of labels and outputs;
* Theorem 1 in a model with random transports of the size (4) and ratios that grow to $3^{11}$:
  the deviation is of order one over the finest ratio, and all other steps together are smaller
  than the finest one;
* the recursion (4) of Products with one row like $G$ and up to three other labels, in a model
  with random linear and bilinear maps of the sizes in Columns (2) and Products (7). At fixed
  levels the arrays decrease like a power of $M_{s,N}^{-1}$. Without the change of the bare vector
  in (8) they do not decrease.

It makes 1977 comparisons in one second. It does not test an estimate of an array, Lemma 1, a
limit, or a property of the lattice measure.

## 7. Review

An agent of the same model family, which had not taken part in the work, read this note with
programs of its own. It is not a reading by another model family. It confirmed Theorems 1 and 2
conditional on Lemma 1 and the packets, the exponents, the rule (15) in 3,948 cases and the signs
in (18), and it found the following errors. They are repaired in this version.

* In Lemma 1 the terms of the overlap kernels were put on filled balls. Then the cost of the cover
  is not paid. The proof now uses chains of grouped powers.
* The first version of (1) gave a small fixed loss $\epsilon=\frac1{1000}$ and not every
  $\epsilon>0$ in (16) and (17).
* For the charge $+1$ the conditions on the period, the cutoffs and the subsequence were missing.
* It was said that the left side of (18) converges at coincidences. This does not follow and is
  probably false, so the sentence is withdrawn. The remark on fields of dimension at most four
  left out the numbers.
* Corollary 2 used letters $X^\dagger$. It left out their bracket with a letter of $W$ at the same
  site, and it cited an estimate that has no higher polynomials. The proof now uses the formulas
  with deleted letters.
* The introduction and §5 said too much on the original breaking, the curvature and the sources.

The same agent read the repaired version. It confirmed the new Lemma 1, (1), (16a) and Theorem 3,
and tested the formulas with deleted letters in 60 random cases. It found that the new proof of
Corollary 2 did not cover auxiliary observations, and proposed the bound on the microscopic
measure that is used now. This change was not read again, and neither was the treatment of the
period at the end of that proof, which was corrected later: the unit vector can depend on the
period. Not checked were the November inputs, the proofs of Columns, Products, Limits and the
algebra note beyond their use, the derivation of (9a) of the supercurrent note, and the
perturbative remarks in §3. A reading by another model family is needed, above all of Lemma 1,
Lemma 2, (16a), (17) and Corollary 2.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
