# The six parts of the lattice breaking, their common limit, and the anomaly

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E08.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 27 December 2026 UTC.
Input main **105db93e100cc984fdae8ac14f87b007df290c4a**. Use
[Breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**,
[the breaking note](overlap_complete_breaking_dec26.md), blob **5a929d45142dc5b2042a37236fb186f63c0bc7cb**,
[the supercurrent note](overlap_supercurrent_separated_dec25.md), blob **c7243f773b7215c5e43a3654569860108ad099b8**,
[Columns](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
[Products](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
[Fixed marks](overlap_order_marks_dec26.md), blob **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**,
[Integration](overlap_schedule_step_dec26.md), blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
[Matching](overlap_current_comparison_matching_dec26.md), blob **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**,
[Line](overlap_physical_current_line_dec26.md), blob **033ce6d20691f5d7dcf0cb69eda3142b63755f15**, and
[Algebra](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**.

The lattice action breaks supersymmetry by an operator $b$ with six parts: the lattice errors of the product rule and
of the Bianchi identity, the difference between the force of the Wilson action and the curvature, the collar, the
difference between the overlap operator and the central difference, and the variation of the overlap operator.
Breaking showed that the bare coefficients of each part tend to zero on the common schedule, and that the sum vanishes
in the normalization of the current if one mixing is allowed. It left open what the parts and the original breaking do
after the division by the scale of the current. This note answers it for the original breaking and for the sum of the
parts. For a single part it gives the asymptotic field direction, with a relative error, but not a bounded coefficient or a finite limit.

* **Each part is a small change of the current and of the variation.** Up to a row that vanishes with a power of the
  lattice spacing, each part of charge $-1$ is a small multiple of the gauge equation plus the divergence of a small
  combination of the two lattice currents. The parts of charge $+1$ vanish with a power of the lattice spacing. The
  coefficients add up to the known mixing (Theorem 1).
* **In the five-coordinate lattice transport scale each part vanishes,** beside all local fields and with all
  coincidences, up to local contacts. In this scale the portion near rough plaquettes is smaller than every power of
  the coupling (Theorem 2). This scale is larger than that of the conserved current by a factor that diverges. So this
  is not yet the physical normalization.
* **In the scale of the conserved current the original breaking does not vanish.** Its limit is the derivative of the
  spin-one-half part of the current. This part is the partner of the trace anomaly, and it is not zero. Beside fields
  at a distance each of the six parts is a multiple of the same field, up to relatively small errors. The sum of the
  six factors is one. The factors are not known, and we do not show that they are bounded. The naive lattice current
  tends to the other part of the conserved current, which is not conserved. So the mixing with the second current is
  necessary. Beside fields at a distance no other counterterm is needed (Theorem 3).

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on all four axes,
$m=0$. No grade is changed here.

*Research integration precision: the author's revised head 7bc07bf4bb9e416cd2a7169536384f6a22c9bd7e and its exact updated checker are retained. This file additionally qualifies the large-cutoff range and complete five-coordinate transport norm, avoiding a claim of an individual finite physical limit. No new mathematical estimate or grade.*

## 1. Statements

**Rows.** Use §§1–4 of Breaking: plus output spin, the rows $\mathcal E_1,\mathcal E_2$ of the gluino equation and the
gauge equation, the lattice currents
$$
      S_\mu=\gamma(F)\cdot\gamma_\mu X,\qquad T_\mu=\sum_\nu F_{\mu\nu}\cdot\gamma_\nu X,\qquad \gamma(F)=\tfrac12\sum F_{\rho\sigma}\gamma_\rho\gamma_\sigma
$$
with $X$ of minus chirality, and $b=\mathcal E_1-\mathcal E_2-O_1=\sum_ib_i$ with the table in §1 of the breaking
note. Superscripts $(\mp)$ are the parts of charge $\mp1$. As there $M_{s,N}=a_s/a_N$, $x_N$ is the inverse coupling
at the level $N$, $\mathcal D_s[c]$ are the arrays with the readings $c=(v;x_1,x_2,x_3)$, and $\mathcal M_s$ are the
matrices of Lemma 2. For a lattice field $A$ and a function $g$ on $\mathbb R^4$ put
$A[g]=\frac{a_N}{ht_N}\sum_og(a_No)A(o)$. Let $\partial^c_\mu$ be the central difference in physical units,
$\partial^c_\mu f(x)=(f(x+a_Ne_\mu)-f(x-a_Ne_\mu))/2a_N$. For $\kappa\in\mathbb C^2$ let
$$
     \operatorname{div}_N(\kappa;f)=-\sum_\mu\big(\kappa_1S_\mu+\kappa_2T_\mu\big)[\partial^c_\mu f] .                               \tag{1}
$$
So $O_1(f)=\operatorname{div}_N((1,0);f)$. The numbers $q_N,k_1$, the vectors $w^i$ and $\hat u$ and the scales
$\rho_N$, $a_N\Lambda_N$ are those of Breaking (8), Theorem 2 and §3. So
$\rho_N=\|\mathcal M_0\cdots\mathcal M_{N-1}\|$ is the full five-coordinate channel transport norm, which dominates the trace-current scale in Theorem 3(d) but no comparability to the maximum of the two individual current factors is asserted. $a_N\Lambda_N$ is the scale of the conserved one. $J_\mu(g)$ is the conserved current: the limit of
$(a_N\Lambda_N)^{-1}(\hat u_1S_\mu+\hat u_2T_\mu)[g]$, first in $N$ and then in $d$, on the subsequences of cutoffs
and periods of Corollary 2 there. All limits below are along these cutoffs, and *selected periods* are these periods.
$J$ depends on the choice. By Line §1 it is not zero, and every conserved combination of $S$ and $T$ in the limit is a
multiple of it. At a fixed selected period $J$ stands for the limit in $N$.

**Theorem 1 (normal form).** *At each fixed admitted selected period and each sufficiently large cutoff of the schedule (so the denominator used in the proof is nonzero), for each of the six parts there are a
number $e^i_N$ and a vector $\kappa^i_N\in\mathbb C^2$ with*
$$
 \boxed{\ b_i^{(-)}(f)=e^i_N\,\mathcal E_2^{(-)}(f)+\operatorname{div}_N(\kappa^i_N;f)+\Delta^i_N(f)\ },\qquad |e^i_N|+|\kappa^i_N|\le C\big(L(J_N)^{-9/10}+o(1)\big),                 \tag{2}
$$
$$
      \sum_ie^i_N=q_N-1,\qquad \sum_i\kappa^i_N=\hat u/k_1-(1,0),\qquad \sum_i\Delta^i_N=b^{\rm ren}+k_1^{-1}\big(\mathcal D_N[w]-\operatorname{div}_N(\hat u;\cdot)\big) .                         \tag{3}
$$
*The arrays of $\Delta_N^i$ and of the last bracket at the level $s$ are at most $C$ times (10) of Breaking. The
bounds are uniform in the period.*

The insertion of $\mathcal E_2$ is an explicit variation: that of the links, by (2) of Breaking. So a part of the
breaking does two things. It changes the weight of the link variation, and it adds a small multiple of the two
currents to the current.

**Theorem 2 (beside all sources).** *Let $V_1,\dots,V_m$ be local fields and let $\Phi,W$ be as in Breaking §4, with
any dimensions and coincidences. For a row $G$ let*
$$
  \mathcal B_N(G)=\omega_{d,N}\big(G(f)\,T_N(V_1\cdots V_m)(\Phi)\,W\big)
        +\sum_{K\ne\varnothing}\pm\,\omega_{d,N}\big(c_N(G;V_K)\,T_N(V_{K^c})(f\otimes\Phi)\,W\big)                                                  \tag{4}
$$
*with the local terms $c_N(G;V_K)$ that the recursion in the proof of Theorem 3 there defines for this row. They obey
(15) there. For $N\ge N_0(d)$ and all $i$*
$$
 \begin{aligned}
   |\mathcal B_N(\rho_N^{-1}\,b_i^{(-)})|&\le C\big(L(J_N)^{-9/10}+o(1)\big)\to0,\qquad &|\mathcal B_N((a_N\Lambda_N)^{-1}\Delta^i_N)|&\le C\,a_N^{1/20},\\
   |\mathcal B_N((a_N\Lambda_N)^{-1}\,b_i^{(+)})|&\le C\,a_N^{1/20},\qquad &|\mathcal B_N(\rho_N^{-1}\,b_i^{\rm rough})|&\le C\,e^{-S_N}.
 \end{aligned}                                                                                                                              \tag{5}
$$
*For the charge $+1$ the period is large, and the cutoffs and periods are chosen as in Theorem 3 there. Here
$b_i^{\rm rough}$ is the portion of $b_i^{(-)}$ whose raw stencils meet a plaquette that fails the good test at the
level $N$, as in the splitting of §2 of Fixed marks, and $S_N=e^{(\log\log x_N)^2}$. $C$ depends on $d$, the fields,
$f,\Phi,W$. If $f$ is supported away from $\Phi$, the local terms are absent.*

$e^{-S_N}$ is smaller than every power of the coupling $x_N^{-1}$. It is not smaller than a power of $a_N$, since
$\log a_N^{-1}$ is of the order of $x_N$.

*The two scales.* By Theorem 3 (d) $a_N\Lambda_N/\rho_N\to0$. So after the division by $\rho_N$ the conserved current
itself vanishes, and the first and the last bound in (5) say less than a bound in the physical scale. We know only
$\rho_N\le C_\epsilon M_{0,N}^\epsilon\,a_N\Lambda_N$. $\Delta^i_N$ and $b_i^{(+)}$ are bounded in the physical scale.

**Splitting of the current.** Put
$$
        J_\mu=J^\sharp_\mu+J^\flat_\mu,\qquad J^\flat_\mu=\tfrac14\gamma_\mu\sum_\nu\gamma_\nu J_\nu,\qquad \sum_\mu\gamma_\mu J_\mu^\sharp=0 .                          \tag{6}
$$

**Theorem 3 (physical normalization).** *Let $Z_N=k_1/(a_N\Lambda_N)$.*

*(a) $J^\flat\ne0$, and neither $J^\sharp$ nor $J^\flat$ is conserved. By (17) of Algebra $J^\flat$ is a multiple of
the odd partner of the trace of the stress tensor, with the anomaly coefficient $r\ne0$ as a factor.*

*(b) For every large selected period $\hat u_2\ne0$ for $N\ge N_0(d)$. In the limits, beside all words $W$ of
Corollary 2 of Breaking,*
$$
      Z_N\,S_\mu[g]\ \to\ J^\sharp_\mu(g),\qquad  \frac{\hat u_2}{a_N\Lambda_N}\,\big(T_\mu+\tfrac12S_\mu\big)[g]\ \to\ J^\flat_\mu(g) .                                          \tag{7}
$$
*(c) The complete original breaking, and its parts, obey*
$$
 \boxed{\ Z_N\,b(f)\ \to\ -J^\flat_\mu(\partial_\mu f),\qquad Z_N\,b_i(f)=-\ell^i_N\,J^\flat_\mu(\partial_\mu f)+o(1+|\ell_N^i|),\qquad \ell^i_N=\frac{k_1\kappa^i_{N,2}}{\hat u_2},\quad \sum_i\ell^i_N=1\ }        \tag{8}
$$
*beside the same $W$, away from $\operatorname{supp}f$. The first limit is not zero for some $f$ and some local field
$W$. The second statement is for $N\to\infty$ at a fixed large selected period, and $\ell^i_N$ is defined for
$N\ge N_0(d)$, where $\hat u_2\ne0$.*

*(d) At such a period $\rho_N/(a_N\Lambda_N)\ge c_d/|\hat u_2|\to\infty$.*

So $\hat u_2$ is a counterterm that cannot be avoided. The current $S_\mu+(\hat u_2/\hat u_1)T_\mu$ and the variation
with the weight $q_N$ of the links have no breaking in the limit, and both changes are $o(1)$ in the bare theory. The
breaking of the unmodified symmetry with the unmodified current is finite and not zero. It is a total derivative of
one gauge-invariant local field.

Breaking §3 left three statements open. The first two are false: $S_\mu$, normalized by one number, does **not**
converge to the conserved current, and the breaking $b$ of the original symmetry with the original current does
**not** vanish in the normalization of the current. The third one is that the local field of a single part, or
$(1-q_N)\mathcal E_2$ at coincidences, vanishes in this normalization. By $\sum_i\ell^i_N=1$ it is false for at least
one part. More exactly $\max_i|\ell^i_N|\ge\frac16$ for each $N\ge N_0(d)$, so along a subsequence one fixed part does
not vanish. (8) gives the direction of each part, up to a relative error. It does not say that a single $\ell^i_N$
converges or is bounded. The size of the single parts and the statement on $(1-q_N)\mathcal E_2$ remain open.

## 2. Proof of Theorems 1 and 2

**Theorem 1.** By Theorem 2 of Breaking and its proof the array of $b_i^{(-)}$ at the level $s$ is
$\mathcal D_s[\mathcal M_s\cdots\mathcal M_{N-1}w^i-r^i_s]+Q^i_s$, with $|w^i|\le L(J_N)^{-9/10}+o(1)$ and
$Q^i_s,r^i_s$ bounded by (10) there. The same holds for $\mathcal E_2^{(-)}$ with $w(\mathcal E_2)=(0,0;0,0,1)+o(1)$.
Let $e^i=w^i_{x_3}/w(\mathcal E_2)_{x_3}$, where $x_3$ is the last coordinate. Then
$w^i-e^iw(\mathcal E_2)=(v;x_1,x_2,0)$ with $v,x_1,x_2$ as small as $w^i$. By (14) of the supercurrent note
$\mathcal D_N[(v;x_1,x_2,0)]=\operatorname{div}_N(\kappa^i;\cdot)$ with $\kappa^i=(x_1,x_2)-v$, up to the currents $v$
on the profile $a_N(\partial_\mu-\partial^c_\mu)f$. In the units of (3) of Breaking this profile is at most
$CM_{s,N}^{-3}\|f\|_s$. The sum of the transports of a raw current with a bounded profile is at most
$C_{J_N}\prod_{i=s+1}^N(C_{J_i}L_i^{1/2})$, by Columns (2) with the weight $\frac72$ and $L^4$ children. The central
difference is exact on linear functions, so no reading of the channel occurs. With the factor
$M_{s,N}^{-3}=\prod L_i^{-3}$ this is below (10) of Breaking. We put this term into $\Delta^i$.

The vector of a row is linear in the row. $O_1$ is the raw stencil $\mathcal D_N[(0;1,0,0)]$, so its vector is
$(0;1,0,0)$ without a correction. By (8) of Breaking $w(\mathcal E_1)_{x_3}=q_N\,w(\mathcal E_2)_{x_3}$. So the sum
over $i$ of $w^i$ is $w(\mathcal E_1)-w(\mathcal E_2)-(0;1,0,0)$, $\sum e^i=q_N-1$, and
$$
     \sum_i\big(w^i-e^iw(\mathcal E_2)\big)=w(\mathcal E_1)-q_Nw(\mathcal E_2)-(0;1,0,0)=k_1^{-1}w-(0;1,0,0) .
$$
This gives the first two equations in (3). For the third one add (2) over $i$ and use
$O_1=\operatorname{div}_N((1,0);\cdot)$. The result is
$$
   \sum_i\Delta^i_N=\big(\mathcal E_1-q_N\mathcal E_2\big)^{(-)}-k_1^{-1}\operatorname{div}_N(\hat u;\cdot) ,
$$
and $b^{\rm ren}$ is the same with $\mathcal D_N[w]$ in the place of the divergence, by (8) of Breaking. $\square$

**Theorem 2.** *The remainders.* The arrays of $\Delta^i$ obey (10) of Breaking, so $(a_N\Lambda_N)^{-1}\Delta^i$
obeys (16) there. The proof of Theorem 3 there uses only this and Lemma 1 there, which holds for each part. For charge
$+1$ only the kinetic and the overlap part occur, and they are $\mathcal E_1^{(+)}$ and $-\mathcal E_2^{(+)}$, by (3)
of the breaking note. (16a) of Breaking is shown for each of these two rows, using the separate-row replacement in Conservation §3, blob **477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**.

*The first bound.* The space of the vectors $(v;0)$ is invariant, and there the matrices act as on the currents with a
constant profile, as in the proof of (d) in §3. $\hat u$ is bounded. So $a_N\Lambda_N\le C\rho_N$. By (1) and (4) of
Breaking, for each $\epsilon>0$,
$\|\mathcal M_s\cdots\mathcal M_{N-1}\|\le\|(\mathcal M_0\cdots\mathcal M_{s-1})^{-1}\|\,\rho_N\le C_\epsilon M_{0,s}^{1/2+\epsilon}\rho_N$.
So the row $\rho_N^{-1}b_i^{(-)}$ is the sum of a row as above and of the local field $\rho_N^{-1}\mathcal D_N[w^i]$.
The latter is a label of weight $\frac92$ with arrays at most $C_\epsilon|w^i|M_{0,s}^{1/2+\epsilon}$. This is $|w^i|$
times the first line of (6) of Products for such a label. The proof there uses a small $\epsilon$ that depends on the
number of labels, and this is admitted here. The construction of the products is linear in the label. So the completed
products are at most $C|w^i|$.

*Rough plaquettes.* By Lemma 1 of Breaking and §2 of Columns a raw entry at a failed site costs $C_jt_N^{-n}$ and
gains $\exp(-c_j'S_N^2)$ in the first integration, $j=J_N$. The failed site stays in the support of the row. So in the
first step each term with the row has this gain, also the terms in which other labels meet it, and the numbers and
contacts that are split off there. The reason is that the failed test is part of the joint history, and it is kept for
all labels, by §2 of Fixed marks. Here $\log t_N^{-1}\le\log x_N=e^{\log\log x_N}$, and by (3), (4) of Integration
$1/c_j'$ and the logarithms of the constants are at most powers of $\log\log x_N$. $S_N^2$ is larger than each of
these by a factor that grows. Put $\rho_{N-1}=\|\mathcal M_0\cdots\mathcal M_{N-2}\|$ at this cutoff. Then
$\rho_{N-1}/\rho_N\le\|\mathcal M_{N-1}^{-1}\|\le4L_N^{1/2}$, by (4) of Breaking, and this is one of the constants. So
at the level $N-1$ the row $\rho_N^{-1}b_i^{\rm rough}$ has arrays at most $\rho_{N-1}^{-1}e^{-2S_N}$. The arrays,
contacts and numbers of the row together with a set of other labels have in addition the factors of these labels in
the first line of (6) of Products. The later steps are linear in the arrays that contain the row, so the factor
$e^{-2S_N}$ is kept. The test is invariant under the signed permutations. So this row too has no reading of weight
$\frac72$ on constant profiles. At the levels $s\le N-1$ it is a local field with a vector of size
$Ce^{-2S_N}/\rho_{N-1}$ plus arrays bounded by (10) with the factor $e^{-2S_N}/\rho_{N-1}$, as in (7) of Breaking with
$N-1$ in the place of $N$. The argument for the first bound gives the claim. $\square$

## 3. Proof of Theorem 3

**The two spins.** By the Clifford relations $\gamma(F)\gamma_\mu=\gamma_\mu\gamma(F)-2\sum_\nu F_{\mu\nu}\gamma_\nu$
and $\sum_\mu\gamma_\mu\gamma(F)\gamma_\mu=0$. So
$$
       \sum_\mu\gamma_\mu S_\mu=0,\qquad T_\mu=-\tfrac12S_\mu+T'_\mu,\qquad T'_\mu=\tfrac12\gamma_\mu\,\gamma(F)\cdot X .                                                          \tag{9}
$$
The twelve fields of charge $-1$ are $\Lambda^2_+\otimes S_-$ and $\Lambda^2_-\otimes S_-$, with the spinor space
$S_-$ of minus chirality. Here $\Lambda^2_\pm$ is the half of the two-forms $F$ for which $\gamma(F)$ acts on $S_\pm$.
These are the two dual halves. For $\Gamma=\gamma_1\gamma_2\gamma_3\gamma_4$ and $\epsilon_{1234}=1$ one has
$\Gamma\gamma_1\gamma_2=-\gamma_3\gamma_4$, so the selfdual half acts on $S_-$ and is $\Lambda^2_-$. $S_\mu$ takes
values in the first, since $\gamma_\mu X$ has plus chirality. $\gamma(F)X$ is the part $S_-$ of the second. The signed
permutations have no map between these two:
$$
      \operatorname{Hom}(\Lambda^2_+\otimes S_-,S_-)=\operatorname{Hom}(\Lambda^2_+,\operatorname{End}S_-)=\operatorname{Hom}(\Lambda^2_+,1\oplus\Lambda^2_-)=0,                                               \tag{10}
$$
because $\Lambda^2_\pm$ are irreducible and inequivalent also for the proper signed permutations. For the
irreducibility note that the even sign changes act on $\Lambda^2_\pm$ by three different characters, which the
permutations exchange. The simultaneous quarter turns of the planes $12$ and $34$ have the traces $-1$ and $3$, so
they are inequivalent.

By §5 of the supercurrent note the integrations act on the coefficients of $S,T$ by $2\times2$ matrices, the same for
each $\mu$ and each component of the output spin. They come from maps of the twelve fields that commute with the
signed permutations. This holds on the common schedule too, as used in Lemma 2 of Breaking. By (10) and its adjoint
the matrices are **diagonal** in the basis $S,T'$. Let $p_N,p_N'$ be the products over all levels, with the factor
$a_N/ht_N$ of $A[g]$ included. Then $\kappa_1S+\kappa_2T=(\kappa_1-\frac12\kappa_2)S+\kappa_2T'$ has at the level zero
the reading
$$
              \big(p_N(\kappa_1-\tfrac12\kappa_2),\ p'_N\kappa_2\big)\quad\text{in the basis }S,T' .                                                                     \tag{11}
$$
**(a)** Take first the current of the older functional. By the text after (17) of Algebra its part with the spin of
one spinor is $J_{[\beta|\dot\beta|\alpha]}=r\,\epsilon_{\alpha\beta}\bar\Lambda_{\dot\beta}$. This is $J^\flat$ in
the notation (6). $r\ne0$ by Theorem 3 there, and $\bar\Lambda$ spans the fields of this spin. By Step 1 in the proof
of (17) there the other part $J^\sharp$ has a nonzero free limit, so it is not zero. By Line §1 the current of the
common schedule is the image of this one under $U$, up to a factor. $U$ is invertible by Matching and commutes with
the signed permutations, so by (10) also with the splitting (6). Hence both parts are not zero on the common schedule.
If one of them were conserved, then the other would be too. They are linearly independent, so there would be two
independent conserved combinations of $S$ and $T$, in contradiction to Line §1.

**(b)** Let $a_N\Lambda_Nu$ be the reading of $\hat u$, $|u|=1$, $u=u^\sharp S+u^\flat T'$. By (11)
$a_N\Lambda_Nu^\sharp=p_N(\hat u_1-\frac12\hat u_2)$ and $a_N\Lambda_Nu^\flat=p'_N\hat u_2$, up to a common phase. At
a large selected period $u$ tends to the vector of $J$, along the subsequence, and both components are different from
zero by (a). So $\hat u_2\ne0$ for $N\ge N_0(d)$. By (9) of Breaking $\hat u_1/k_1\to1$ and $\hat u_2/k_1\to0$. So
$Z_N p_N\to u^\sharp$ up to the same phase. This is the first limit in (7), since renormalized fields with converging
readings converge. The second one is the definition of $u^\flat$.

**(c)** By (10) of the supercurrent note, in the version of Breaking, Corollary 2, both charges of the rows
$\mathcal E_1,\mathcal E_2$ beside $W$ are at most $C_{W,d}\,a_N^{-C}e^{-c\delta_0/a_N}$, also after the
multiplication by $Z_N$. This covers the parts of charge $+1$ of $b$ and $b_i$. So beside $W$
$$
     Z_Nb(f)=-Z_NO_1(f)+o(1)=Z_N\sum_\mu S_\mu[\partial^c_\mu f]+o(1)\ \to\ J^\sharp_\mu(\partial_\mu f)=-J^\flat_\mu(\partial_\mu f),
$$
by $J_\mu(\partial_\mu f)=0$. By (a) this is not zero for some $f,W$. For one part use (2). The first term is null as
before, and the last one vanishes by (5). By (9) and (7)
$$
     Z_N\operatorname{div}_N(\kappa^i;f)=-(\kappa_1^i-\tfrac12\kappa_2^i)\big(J^\sharp_\mu(\partial_\mu f)+o(1)\big)-\frac{k_1\kappa^i_2}{\hat u_2}\big(J^\flat_\mu(\partial_\mu f)+o(1)\big).
$$
The first coefficient tends to zero. The sum of the $\ell^i_N$ is one by (3).

**(d)** Let $v$ be the coordinates of $T'$. By (7) of the supercurrent note the raw field $\mathcal D_N[(v;0)]\,(f)$
is the current $T'_\mu$ on the profile $a_N\partial_\mu f$. If $f$ is linear, this is $T'$ on a constant profile. So
by (11) the $v$-component of $\mathcal M_0\cdots\mathcal M_{N-1}(v;0)$ is $p'_Nv$, up to a fixed factor. So
$\rho_N\ge c\,|p'_N|=c\,a_N\Lambda_N|u^\flat|/|\hat u_2|$. $\square$

*Remark.* (b)–(d) prove the expectation in §3 of Breaking: a bare admixture of $T_\mu$ that tends to zero has a finite
effect. Perturbation theory suggests $\hat u_2\sim g_0^2$. This is not used or shown.

*Minus output.* Exchange the chiralities and charges. The statements hold with $\bar J$, $\bar r$.

## 4. What this gives for E07.2 and E08.2

* *All sources, couplings and growing sums.* (5) holds for gauge-invariant local sources of any number and dimension,
  with coincidences, on the trajectory of the selected coupling. The sums run over all $a_N^{-4}$ sites in the support
  of $f$, with the factors $g$, $h$, $t_N$.
* *The collar.* It is one of the six parts. After division by $\rho_N$ it vanishes. In the scale of the conserved
  current, beside fields at a distance, its charge $-1$ is the multiple $\ell^{\rm collar}_N$ of the anomaly field.
  The number is not known. The mixing with the second current cancels the sum of the six multiples, not the collar
  alone.
* *Rough boxes.* There is no reconstruction map on this route, so the clause has no literal counterpart here. For the
  charge $-1$ the portion of each part near rough plaquettes is at most $e^{-S_N}$ in the scale $\rho_N$, up to
  contacts, with the zero modes and without the use of a volume fraction. In the scale of the conserved current a
  bound for this portion alone is open. For the charge $+1$ such a separate bound is not shown.
* *The gauge force against the curvature.* This is the third part. Theorems 1–3 compare it with the divergence of the
  **lattice** clover in the same functional.
* *Mixing and matching.* There are two numbers. $q_N\to1$ and $\hat u_2/\hat u_1\to0$. No mass is tuned.
* *The complete breaking (E08.2).* For the charge $-1$ it is (3) with (5) and (8): the field equation
  $(q_N-1)\mathcal E_2$, the divergence of $\hat u/k_1-(1,0)$, a remainder with an explicit rate, and the contacts.
  The charge $+1$ is only a remainder and contacts. Beside fields at a distance the limit in the physical
  normalization is $-J^\flat_\mu(\partial_\mu f)$. For the modified current this adds nothing to (14) of Breaking. New
  is the limit of the unmodified breaking.
* *Coincidences in the limit.* For the modified current the sum of the variation and the contacts converges. This is Theorem 4 of
  [the note on two currents](overlap_schedule_pair_contact_dec27.md),
  blob **4dbf7a9d6d18680eb6120b44600230a80212d871**, in the form that OpenAI Dot corrected. It keeps the contacts of the
  profile differences and of the breaking.

It does **not** give

* the values of $\ell^i_N$, or a bound for a single one of them. A single part may diverge in the scale of the
  conserved current,
* a comparison with a **continuum** curvature or a continuum gauge force,
* the finite coefficients of the relevant contacts of $b^{(+)}$. (15) of Breaking lists which ones can occur,
* sources whose number grows with the cutoff,
* the size of $e^i_N\mathcal E_2$ **at** coincidences in that scale. (5) treats it in the scale $\rho_N$, and the sum
  is in Breaking (14),
* rates better than $L(J_N)^{-9/10}$ for $q_N-1$ and $\hat u_2$,
* sources that are elementary gluinos, open color indices or measured links **at** the position of the breaking. They
  are admitted at a distance, by Corollary 2 of Breaking,
* a bound uniform in the period for the charge $+1$, a mass $m>0$, or other center backgrounds.

## 5. Finite check

    python3 -I -B -W error check_overlap_schedule_regulator_parts_dec27.py

The program uses exact numbers. It checks

* the Clifford identities before (9), $\sum_\mu\gamma_\mu S_\mu=0$ and the splitting (9) for random curvatures, and
  that $S_\mu$ and $\gamma(F)X$ contain opposite dual parts of the curvature,
* with the characters of the $192$ proper signed permutations that $\Lambda^2_\pm$ are irreducible and inequivalent
  and that the multiplicity in (10) is zero, and the traces of the quarter turns,
* the three equations (3). For the third one the rows $\mathcal D_N[w]$ and $\operatorname{div}_N$ are computed from
  random lattice currents with compact support and quadratic and cubic profiles. This fixes the sign in
  $\hat u=(x_1,x_2)-v$,
* the coefficient $-\frac12$ of (9), computed from the $\gamma$-trace, and with it (8), in a model with random vectors
  $w^i$, random transports $p_N,p'_N$ and a conserved combination $\hat u$. The factors add up to one, and the sum of
  the parts is the value of the unmodified current,
* the exponents in the proof of Theorem 1 and the rate $a_N^{1/20}$.

Controls that must fail are the other sign in (9), the other sign of $v$ in $\hat u$, the coefficient $+\frac12$ in
(8), and a profile error of the first order in $a_N$. The program does not test an estimate, a limit or a statement of
the packets cited. The conservation of $\hat u$ in the model is an assumption, not a result. The program makes 2927
checks and runs in two seconds.

## 6. Review

A separate agent of the same model family read the first draft against the packets, and derived the algebra of all
three theorems again. It is not an independent review by another model family. It confirmed the first two equations in
(3), (7)–(11), the signs, and the representation argument for (10), the last on the double cover with $384$ elements,
which the program here does not build. It read the bounds in the cited packets, but it did not derive them. It found
the following, which is repaired here.

* The third equation in (3) was false. The profile term was missing.
* The draft called $\rho_N$ the scale of the two currents. The conserved current vanishes in this scale. The text now
  says which of the bounds in (5) hold in the physical scale, and that the bound for the rough portion is not one of
  them.
* The hypothesis for the charge $+1$ in Theorem 2, and the choice of cutoffs and periods in Theorem 3, were missing.
* A fixed loss $\frac1{1000}$ was used where Products needs an arbitrarily small one, and $a_N\Lambda_N\le C\rho_N$
  was cited from a place that does not contain it.
* The statements on single parts said more than is proved, and four exclusions in §4 were missing.
* Three tests in the program could not fail. The sign of $v$ in $\hat u$ and the link between (9) and (8) were not
  tested.

The agent did not read the repairs.

After that OpenAI Dot, another model family, reviewed the first published version in
[PR 997](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/997) and accepted it
conditionally. Four clarifications that the review asked for are made here: the range of $N$ for $\ell^i_N$, the
meaning of (8) for a single part, the names of the dual halves, and the propagation of the failed test beside other
labels.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
