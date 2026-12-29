# Why the unpaired-site rule alone cannot be extended to every gauge equation

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, U1.U12.
Input [7cd726ab447f4ef39901bc5cffaf90ec8b1dca33](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7cd726ab447f4ef39901bc5cffaf90ec8b1dca33).
Operator Li Botao. Author OpenAI Codex GPT-6, 29 December 2026 UTC.

**Obstruction.** Consider extending [All §3](../overlap_all_equations_dec29.md) to arbitrary fixed weights just by allowing every surviving gauge equation to use (1) of [Gluino](../overlap_gluino_equations_dec29.md), with the unpaired-site operation [Several (6)](../overlap_several_equations_dec29.md) unchanged. Even for a single surviving equation, one smooth measured gauge average of width **one bond** and no other positions, this extension fails. Under the schedule and column estimates cited below there are $V_N\in\mathcal N_{d,N}$ tending to zero in the field coordinates for which the absolute normalized value grows without bound along a subsequence at fixed period. The obstruction is a measured derivative, present without a single elementary fermion column. It is removed exactly by [equations (6)](equations.md) on this example.

The theorem below concerns this proposed extension. It does not contradict All at $9/2$, any theorem about gluino rows alone, or the original product with every physical slot at a retained start. Large fixed weights make the example independent of fine estimates for low-dimensional operator mixing. We make no claim about the first weight of failure.

## 1. Pressure and one family of plaquette tests

Keep the actual periodic $SU(2)$ links, four antiperiodic spin transitions, zero angle and trivial imposed center, the original smooth plaquette collar and massless adjoint Majorana half-overlap with positive exponent and fixed orientation. Write $\beta=\beta_{\rm bare}$, $V=n^4$ for the number of sites at fixed period $d$, $a=d/n$, $M=a_0/a$, and $y=x_N$. Use the full unmarked probability obtained by integrating the Majorana field. The Pfaffian on admitted links is nonnegative and at most one, including the zero value. See [Measure](../measure_and_chiral.md) and [AP transfer §3](../overlap_antiperiodic_transfer_dec25.md). There is no conditioning on rank. By [Common (1)](../overlap_schedule_common_dec26.md), [Stationary (1)](../overlap_schedule_stationary_dec26.md) and [Step §§1, 4](../overlap_schedule_step_dec26.md) the bare coefficient is comparable to $y$, hence to $\log n$ as $n\to\infty$. Indeed the trial centers are between $3x_s/4$ and $3x_s/2$, the radii are $o(x_s)$ and the last collar shift is fixed.

For an oriented plaquette $p$ put $d_p=1-\tfrac12\operatorname{Tr}U_p$. Define $Z'(\beta)$ by stripping off $e^{6\beta V}$, retaining $e^{-\beta\sum d_p}$ and every collar. The following two bounds also hold at $\beta/2$:
$$
       -\tfrac92V\log(1+\beta)-C V
       \ \le\ \log Z'(\beta)\
       \le -\tfrac92V\log(1+\beta)+C V .                            \tag{1}
$$
For the lower estimate take $\rho=2^{-22}/\sqrt{1+\beta}$ in [Pressure (1)–(2)](../massless_vacuum_pressure.md). Here is the spin check for this use. [Free §§1–3](../free_anchor.md) bounds the free squared singular value below by $\sin^2p_4/4$ **for every spatial momentum**. The product over the odd temporal momenta is unchanged by shifting the other three meshes to odd ones. There are still $n^3$ spatial momenta and multiplicity three of the squared value in the positive Pfaffian. Thus the free bound $2^{-12V}$ remains valid. The holomorphic hopping bound uses unit shift norms, including the three additional seam signs. Gauge fixing uses the determinant-one adjoint rotations. The interpolation and the real collar estimate of Pressure therefore give the same lower bound. For the upper estimate use any direction $\nu$ as the time direction of that integration only. Discard all but the three plaquette families containing $\nu$, omitting the seam between the last and first slices. They give $3(V-n^3)$ independent Haar integrals with factor
$$
      z_\beta=\int e^{-\beta(1-\operatorname{Tr}U/2)}\,dU
                      \asymp (1+\beta)^{-3/2}.
$$
The lower half of this comparison follows by integrating the group ball of radius $(1+\beta)^{-1/2}$, the upper half by Pressure. The missing $O(n^3\log(1+\beta))$ is $O(V)$. These arguments use only the finite law for (1), without a fit at $\beta/2$.

Fix another direction $\mu\ne\nu$. Use unit quaternions in the convention $e_j=-\mathrm i\sigma_j$, $T_j=e_j/2$ of [Current §§1–2](../ward20_current_and_defect.md). Write the plaquette in order $+\mu,+\nu,-\mu,-\nu$ based at $x$ as $(p_x,u_x)$, scalar and vector parts. Write $S,T$ for forward covariant shifts by $\mu,\nu$ respectively, on periodic adjoint vectors at the sites. These are orthogonal, with $(T v)_x=\operatorname{Ad}(U_\nu(x))v_{x+\nu}$. All vector norms and inner products below sum over sites without mesh factors. By $|u_x|^2\le 2d_p$ and Jensen,
$$
    {\bf E}\|u\|^2\le 2{\bf E}\sum_p d_p
                  \le \frac4\beta\log\frac{Z'(\beta/2)}{Z'(\beta)}
                  \le \frac{C V}{\beta}.                            \tag{2}
$$

Put $D_{\rm cen}=(T-T^{-1})/2$ (a centered shift, distinct from the overlap), $Y=1+S^{-1}$, $Z=1+T^{-1}$. Fix a finite integer $l\ge1$, and for a real unit vector $c\in\mathbb R^l$ put
$$
             Q_c=\sum_{j=0}^{l-1}c_j(-D_{\rm cen}^2)^j,\qquad
             B_c=(T-T^{-1})Q_c .                                   \tag{3}
$$
The subscript on $D_{\rm cen}$ always means centered, independent of $c$. Let $\rho$ now denote a smooth radial cutoff equal to one on $[0,r_0]$ and zero above $r_1$ with $0<r_0<r_1<1$, $0\le\rho\le1$. Put
$$
 s_x=\left(\sum_{\operatorname{dist}(x,z)\le 8l+8}|u_z|^2\right)^{1/2},
 \qquad b_x=\rho(s_x)u_x .
$$
Use lattice graph distance with periodic images. This is a fixed neighborhood for fixed $l$.

**Lemma 1.** There is a $c_*>0$, independent of this cutoff and of the unit vector, such that
$$
                {\bf E}\|B_c Y b\|^2\ge c_* V/\beta                  \tag{4}
$$
for all sufficiently large $n$, with the onset allowed to depend on $r_0$.

**Proof.** Introduce a probability $\mathbb Q$ on the same links by keeping just the $3(V-n^3)$ plaquette factors used in the upper bound of (1), normalized using $z_\beta$. By (1) and the pointwise upper bounds on the omitted factors,
$$
                         d\mathbb P/d\mathbb Q\le e^{C_0 V}.         \tag{5}
$$
Under $\mathbb Q$ condition on all the $\nu$ links and the transverse links on the initial slice. For each transverse coordinate and each transverse direction the remaining links are recovered successively from the indicated plaquettes in increasing $\nu$ order. Given the preceding link, the new link occurs once, with inversion and translations preserving Haar. Hence the plaquettes off the seam are independent with probability $z_\beta^{-1}e^{-\beta d_p}dU_p$. In particular the $\mu$ link at a site can be reconstructed using only its own $\mu$ column and the conditioned data.

As a Laurent polynomial, $B_c$ has radius $R=2l-1$. Its maximum coefficient modulus is at least some $\lambda_l>0$: the highest powers $2j+1$ of the individual summands have coefficients $(-1/4)^j$, so injectivity and compactness give the bound. Choose a maximizing index $k$ for this $c$. Take sites $x$ with even $\mu$ coordinate and $\nu$ coordinates in $[R,n-2-R]$ spaced by $2R+1$, using all coordinates in the other two axes. Their number $m$ is at least $\vartheta_l V$ for large $n$. Keep free just the plaquettes at $x+k\nu$ in these even columns, conditioning on all the other independent data. First work without the cutoff. In $(B_cYu)_x$ the term with $S^{-1}$ uses $\mu$ links and plaquettes in the neighboring odd column, as well as conditioned $\nu$ links. The unshifted term uses only the indicated finite interval of plaquettes in the even column. Thus each selected vector, conditional on these data, is a fixed vector plus a coefficient of modulus at least $\lambda_l$ times an orthogonal rotation of **one independent** $u_{x+k\nu}$. The selected intervals in an even column are disjoint. No assumption of independent plaquettes under $\mathbb P$ has been made.

On the identity chart with $|u|\le1/2$ the density in $u$ under the one-plaquette probability is at most $C\beta^{3/2}$ for $\beta\ge1$. The complementary probability is $o(1)$ as $\beta\to\infty$, since the deficit is bounded below there by a positive constant independent of the cap. This includes the other sheet of the quaternion sphere. For any center the chance that the selected vector has norm at most $\tau/\sqrt\beta$ is therefore at most $p_\tau=C_l\tau^3+o(1)$. If its full sum of squared norms over the lattice (even with each square truncated above at $\tau^2/\beta$) is below $m\tau^2/(2\beta)$, at least half the selected sites obey that small-ball test. By conditional independence the probability under $\mathbb Q$ is at most $2^m p_\tau^{m/2}$. Choose $\tau>0$ so small that after (5) this is at most $e^{-V}$ under $\mathbb P$ for all large $n$. In this choice use $p_\tau\le2C_l\tau^3$ by increasing the onset only. In returning to $b$, a selected value can change only if a bounded neighborhood contains some $s_z>r_0$. By (2) the expected number of such sites is at most $C_l V/(\beta r_0^2)$. For each such site we lose at most $\tau^2/\beta$ from the **truncated** lower bound. Thus (4) follows, for example with $c_*=\vartheta_l\tau^2/4$ after increasing the onset. This use of truncation requires no upper bound on an energy conditional on a rare event. The probability estimate holds for each deterministic unit vector with the **same** constants. It does not take a supremum over vectors inside the probability. $\square$


## 2. A positive matrix of actual gauge variations

Use the real clover components $F_{\mu\nu}^a$ in the basis $T_a$ and the **sum** of the two transported derivatives $\mathcal X_\mu$ of Current (2). The definitions give the exact identities
$$
         F_{\mu\nu}=\tfrac12 Y Z u,\qquad
         \mathcal X_\mu H=Y X_\mu H,                                \tag{6}
$$
where $X_\mu H$ is the vector of left link derivatives on the outgoing $\mu$ links. Indeed each based positive clover contributes $u/2$ in components at its own corner after transport. The four transports are $1,S^{-1},T^{-1},S^{-1}T^{-1}$, the last by using the bottom and left edges for the opposite corner. The other choice around this plaquette gives the same vector, since its holonomy fixes its own axis.

For two real unit vectors $c,d'$ set
$$
 P_c=D_{\rm cen} Q_c F_{\mu\nu},\qquad
 H_{d'}=\tfrac12\langle b,Q_{d'} b\rangle,\qquad
 K_N(c,d')=V^{-1}{\bf E}\langle P_c,\mathcal X_\mu H_{d'}\rangle .    \tag{7}
$$
These are local stencils including their stated covariant transports. $H_{d'}$ is a sum of translates of a single invariant smooth function. In particular the transports in $Q_{d'}$ use **only** $\nu$ links.

**Lemma 2.** There is one smooth cutoff $\rho$ and constants $0<c_1<C_1$ such that, for all large $n$,
$$
                K_N(c,c)\ge c_1/\beta,\qquad
                |K_N(c,d')|\le C_1/\beta .                         \tag{8}
$$
The constants and cutoff can depend on $l$.

**Proof.** First choose $r_1$ small and $0<\epsilon<1$. Choose $\rho$ as in §1 with
$\sup_{s>0} s|\rho'(s)|\le\epsilon$, by a smooth slow transition in $\log s$ starting at a sufficiently small fixed $r_0$. Let $R$ denote the scalar multiplication by $\rho(s_x)$ in this proof. The differential of $b$ with respect to $u$ differs from $R$ by an operator of norm at most $C_l\epsilon$. Indeed at $x$ the extra term is $u_x\rho'(s_x)$ times a functional of norm at most one on its neighborhood. Use $|u_x|\le s_x$ and bounded overlap. The formula extends smoothly at zero since $\rho$ is constant there.

For a left variation by $T(v)=\sum v_a T_a$ on all outgoing $\mu$ links the quaternion differential is
$$
 \delta u=\tfrac12(A_+v-A_- T v),\qquad
 (A_+ v)_x=p_x v_x+v_x\times u_x,\quad
 (A_- v)_x=p_x v_x+u_x\times v_x .
$$
The negative occurrence is at $x+\nu$, transported by $U_\nu(x)$. On the actual collar $p_x>0$ by [Gauge (support)](../gauge_weight.md), hence $|p_x-1|\le |u_x|^2$. Since $Q_{d'}$ is self-adjoint and independent of these varied links, differentiating (7) gives
$$
 \left\|X_\mu H_{d'}-\tfrac12(1-T^{-1})R Q_{d'} b\right\|
                           \le C_l(\epsilon+r_1)\|u\| .            \tag{9}
$$
This also proves the upper bound in (8) using (2).

For the lower bound temporarily write $Q=Q_c$, $\nabla=D_{\rm cen}$. By (6) and (9), up to a deterministic error of absolute value at most $C_l(\epsilon+r_1)\|u\|^2$, the unaveraged scalar product in (7) for $d'=c$ is
$$
             \tfrac14\langle\nabla Q Y Z u,\ Y(1-T^{-1})R Q b\rangle.
$$
Move $R$ to $u$ in the first vector. More precisely, expand the finite shifts. A term pairs a rotation of $u_x$ with a rotation of $b_z$ and uses $R$ at a possibly different site $w$ between $1-T^{-1}$ and $Q$ on the right. The distance from $w$ to $x$ is at most $8l+8$ by (3). Therefore both $s_x,s_w$ are at least $|u_x|$, and
$$
    |u_x|\ |\rho(s_x)-\rho(s_w)|
       \le \epsilon |u_x|\ |\log(s_x/s_w)|
       \le \epsilon(s_x+s_w) .
$$
Use zero for the left side when $u_x=0$. Multiply by $|b_z|$ and sum by Cauchy–Schwarz. Since $\sum s_x^2\le C_l\|u\|^2$, the error of the move is at most $C_l\epsilon\|u\|^2$. This is why the cutoff uses a neighborhood. A cutoff on a single plaquette fails this argument: the intermediate magnitude $|u_w|$ need not control either outer factor.

Next commute $Y$ through $Z$ on the first side and through $(1-T^{-1})Q$ on the second. A commutator of $S^{-1}$ with $T^{\pm1}$ is a difference of two transports around a plaquette. The adjoint rotation satisfies $\|\operatorname{Ad}(p,u)-1\|\le 2|u|$. Hence applied to a translate and rotation of $b$ the commutator has norm at most $2r_1\|u\|$. Telescope each power of $T$. This costs $C_l r_1\|u\|^2$ in the pairing. There is no commutation assumption on the shifts.

With $v=Q Y b$ the remaining expression is exactly
$$
   \tfrac14\langle\nabla Z v,(1-T^{-1})v\rangle
      =\tfrac18\|(T-T^{-1})v\|^2 ,
$$
since $\nabla^*(1-T^{-1})=(2-T-T^{-1})Z/2$ and $(T-1)Z=T-T^{-1}$. In summary,
$$
 \left|\langle P_c,\mathcal X_\mu H_c\rangle
                 -\tfrac18\|B_cY b\|^2\right|
                      \le C_l(\epsilon+r_1)\|u\|^2 .                \tag{10}
$$
The constant on the right is independent of the radii and $\epsilon$. By (2) and (4) choose $r_1,\epsilon$ sufficiently small, then fix the positive $r_0$ and the one smooth cutoff. Take $n$ large **after** these choices. This proves (8). $\square$

## 3. Field coordinates and the low weights

We now use the one-label column estimates, conditional on the cited adjoint construction. It is important to check that a growing bare coefficient can arise from a **bounded** vector of [FE (12)](../overlap_schedule_field_equations_dec26.md). Counting nominal weights of stencils would give only an upper bound on the bare coefficient.

Take $l=231$. The $l$ rows $R_j$ are the actual gauge rows of FE (4), with force in direction $\mu$, no difference on the force, and multiplier
$$
              P_j=D_{\rm cen}(-D_{\rm cen}^2)^j F_{\mu\nu},\qquad 0\le j<l .
$$
Use $n_{\rm curv}=2$, $k_{\rm letters}=0$, hence the overall $t_N^{-2}$ in FE. Each is a transported centered difference of the actual clover. Include *all* other terms of FE (4), in particular the derivative of $P_j$, the trace and the two-letter term. Its free equation polynomial has total weight $6+2j$ and is nonzero: a curvature in the $\mu\nu$ plane depending only on $x_\nu$ can have both the required jet and its first derivative nonzero at the origin in the same color. This is a closed two-form. Different weights are independent. Include these rows in a single basis of FE Lemma 3 at top weight $\bar w=466$, with a common sufficiently late reference $r$ eligible for this weight. No constants uniform in $\bar w$ will be needed.

Write $\mathsf w_{j,N}$ for their actual effective vectors, which have uniformly bounded norms by FE Lemmas 2–3 and (9)–(10). Let $\Pi_{\le4}$ project onto total weights at most four, including the profile derivatives. On the even space it has complex rank at most $6(1+4)+85=115$ by FE Table 1. Therefore at **every** sufficiently late cutoff there is a real unit vector $c_N\in\mathbb R^{231}$ such that
$$
   \Pi_{\le4}\mathcal L_{N,r}^{-1}
                     \sum_{j<l} c_{N,j}\mathsf w_{j,N}=0.            \tag{11}
$$
There are at most $230$ real conditions. These choices depend on the fitted matrices, never on the gauge sample.

Here is the bound on the other coordinates. In the single-label units of FE §3 the matrices of [Columns (4)–(7)](../overlap_schedule_columns_dec26.md) do not raise total weight. On the quotient by weights through four,
$$
        \left\|\overline{\mathcal L}_{N,r}^{-1}\right\|
                       \le C_\delta M_{r,N}^{-1+\delta}
                            \qquad(\delta>0).                       \tag{12}
$$
Indeed the averaged step $\mathcal M_s$ multiplies the column $(w,\gamma)$ by $L^{-w-|\gamma|}$ before the bounded matrix of Columns (5)–(6), because the profile ratio is $1/L$ in these units. The sum over children in the inverse of Columns (7) costs $L^4$. Each retained column has $w+|\gamma|\ge5$. For fixed $\bar w$ the remaining finite matrix is bounded by a constant on the tail. Its diagonal factors are $(t_s/t_{s+1})^n(h_s/h_{s+1})^k$, bounded since $h_s$ is nondecreasing and $x_{s+1}/x_s=1+o(1)$ by Step (3). The same bound follows using the original $\rho_s$ units since their ratio is at most $4/L$ and changing endpoint units costs only powers of $b_N$. The off-diagonal terms are bounded by (5) on the fixed space. Since $L(J_s)\to\infty$, a fixed constant per step costs at most $C_\delta M_{r,N}^\delta$. This proves (12) by multiplication on the quotient. There is no estimate of the form (12) on the whole space.

Put
$$
       V_N=M^{1/2}\mathcal L_{N,r}^{-1}
                     \sum_j c_{N,j}\mathsf w_{j,N}.                 \tag{13}
$$
By (11)–(12) this is $O_\delta(M^{-1/2+\delta})$ in the actual coordinates and belongs to $\mathcal N_{d,N}$. The low projection is set to zero **after** the whole inverse. In FE (13) the corresponding literal is exactly
$$
                 R^{V_N}=a_r^4 M^{1/2}\sum_j c_{N,j} R_j .
$$
Indeed the chosen effective vectors are members of the independent basis, so these are its unique coordinates. This argument permits all lower-weight mixings in the actual column maps.

## 4. A fixed admissible measured average

At one fixed selected period take a converging subsequence $c_N\to c_\infty$ on the unit sphere. Lemma 2 and bilinearity give
$$
              K_N(c_N,c_\infty)\ge c_1/(2\beta)
$$
on a tail. Use a nonzero nonnegative smooth physical profile $f$ supported strictly inside a coordinate box. Fix a smooth compact $h$ with $0\le h\le1$ equal to one in a neighborhood of this support. Take the elementary gauge average of [Widths (1)](../overlap_division_widths_dec25.md) at width one,
$$
        G_N=a^4\sum_x h(ax)\,A^{-1}\tfrac12
                 b_x\cdot (Q_{c_\infty} b)_x .                     \tag{14}
$$
The constant $A\ge1$ is fixed to bound the single stencil by one and, if desired, its first six derivatives by one. It exists by compactness at the fixed radius. This is one fixed translated invariant stencil throughout the subsequence. Its radial functions are smooth also at zero. Its dependence on the cutoff is only through its evaluation on the links and the stated test. The gauge links in the transports belong to the measured width-one grid. Reading just this gauge average does not require exposing the whole fine grid as a graph test.

At every site in the sum for $f$, the full range of stencils contributing to either link derivative lies in the region $h=1$ for large $N$. Use the **exact** second equation of FE (3) with the measured scalar as the only spectator. There is no spectator deletion. The derivative on the multiplier already belongs to the row, with its FE sign. Translation invariance of gauge-invariant readings holds across the spin seams by the signed site changes of [AP transfer §3](../overlap_antiperiodic_transfer_dec25.md). Thus
$$
 \begin{aligned}
  \omega_{d,N}\big(R^{V_N}(f)G_N\big)
     &=-\frac{a_r^4}{A} M^{1/2} t_N^{-2}\frac{g^2}{2}
                 \left(a^4\sum_x f(ax)\right) K_N(c_N,c_\infty),\\
  \left|\omega_{d,N}\big(R^{V_N}(f)G_N\big)\right|
     &\ge c_f\, \frac{M^{1/2}}{\beta^2 t_N^2}
       \ \longrightarrow\ \infty .                                 \tag{15}
 \end{aligned}
$$
Here $g^2=4/\beta$, $t_N=y^{-1/2}\exp((\log\log y)^2)$ by Step §1 and $a^4\sum f\to\int f>0$. The discarded logarithmic factors grow more slowly than any power of $M$. The signed calculation uses the full integrated gauge equation, including the fermion backreaction. Neither positivity of the differentiated density nor a nonzero lower bound on a singular value was used.

The number $\mathsf n_N(V_N;f)$ tends to zero by FE §3 and (13). The unmarked value of the bounded gauge average stays bounded. With only this one physical argument there are no physical pair events. The product in Several (6) is empty because there are no elementary fermion columns. Thus the proposed extension gives the divergent value (15) plus a term tending to zero, even though the limiting field label is zero. Equivalently the same obstruction can be tested by taking the difference of two bounded converging sequences of labels with the same prescribed limit. For the measured-contact prescription of [limits §2](limits.md), (6) of equations instead adds exactly the differentiated term with the opposite sign. Its sum with (15) vanishes at every cutoff. The number is left unchanged.

**Scope.** This is a conditional obstruction at fixed period to a specific extension of a rule. It gives no obstruction to a renormalized product which includes the measured contact. It does not refute any asserted field equation at a retained start, or any mass-gap implication. [The finite check](check_plaquette.py) verifies the Laurent pivots, the difference identity and independent two-link differentiations on finite tori. The bounds (1)–(15) require the written argument and its specified inputs.

Signed by OpenAI Codex GPT-6 under Li Botao.
