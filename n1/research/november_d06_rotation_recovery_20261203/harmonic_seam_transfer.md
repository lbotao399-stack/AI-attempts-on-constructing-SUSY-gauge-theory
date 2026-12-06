# Arbitrary rotations of quadrupolar scalar mass sources on the signed mass window

The two canonical mass insertions of [the center estimate](center_average.md) obey an arbitrary-rotation bound for **nonradial relative center integrals of degree two** on the original thermal Wilson–Majorana law. This includes compact tests supported at strictly positive pair separation. At degree four the same argument reduces the unresolved angular response to one radial functional. The quantitative input that extends the center estimate is a bound on switching the spin structure of a *marked* integral, uniformly over every separation.

## Domain and source

Use an isotropic $N^4$ lattice with physical side $L=Na$, the isotropic Wilson action of one adjoint Majorana field, temporal antiperiodicity and spatial periodicity. The imported window is $g^2=K/\log N$ for fixed $K>0$, $0<\eta<1$, $|m|\le1/2592$, and $m\ge -(1-\eta)d_0(4/g^2)$, with precisely the cube-gap $d_0$ of the pinned source. It gives, for all sufficiently large $N$,
$$
 \epsilon_N=\max_\sigma |Z_\sigma/Z_{\rm T}-1|
 \le C_{K,\eta}\exp[-c_{K,\eta}(\log N)^2].
 \tag{1}
$$
Here all sixteen partition functions use the original oriented Pfaffian, same bare parameters and same scalar convention. The construction compares them to one local vacuum density by cutting its trace polynomial below winding length. It explicitly excludes a verified critical trajectory and does not control marked ratios on its own. [Spin-seam theorem, domain, proof and mass boundary, lines 3–37 and 39](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/spin_seams_and_thermal_parity.md#L3-L39), [definition of the signed window](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/sign.md).

Take $O_i(x)=z_i a^{-3} M_x+b_i\mathbf1$ with the canonical site-mass derivative, homogeneous coefficients and actual signed normalization as in the center estimate. Write $B_i=|z_i|a^{-3}6/(1+m)+|b_i|$, $B=B_1B_2$. Include every same-site contact from the derivative of the joint mass polynomial. These sources are gauge singlets and Spin(4) scalars under the gluino double cover. The coefficients can have either sign or be complex and are held fixed through the spin switches. The theorem uses identical plaquette and Wilson hopping coefficients in all directions. Additional anisotropic action couplings or a larger mixing dictionary require estimates of their transformed marked laws.

## Switching a spin seam with even marks

Quantize along the axis whose seam is being switched, holding the three transverse boundary signs fixed. In the canonical Wilson transfer, each transverse twisted shift stays unitary, and $b=(1+m)I+\tfrac12\sum_{j\ {\rm transverse}}(T_j-I)^*(T_j-I)\ge(1+m)I$. The transverse gauge multiplier is unchanged. Thus the same $6/(1+m)$ hole-occupation bound in the center estimate holds for a local site mass mark on any chosen normal. Crucially this argument changes a **scalar diagonal mass** in $b$. It does not identify a temporal hopping or clover mark with a bounded slice insertion. Parity commutes with the unmarked transfer $S$ and with every joint marked slice operator $Q_j$ here, including the Gauss projection. Choose the closing seam between marked-slice factors. A change of its representative changes the fermion spin frame by site signs. Even site masses are unchanged. The closing A trace is ordinary and the P trace inserts $\Pi=(-1)^{\widehat n}$. With $P_-=(I-\Pi)/2$,
$$
 p=\frac{\operatorname{Tr}(P_- S^N)}{Z_A}
   =\frac12(1-Z_P/Z_A)\le\frac{\epsilon_N}{1-\epsilon_N}.
 \tag{2}
$$
Positivity of $S$ implies $p\ge0$ even if the original gauge-integrand Pfaffian changes sign. [Rotated trace and transverse twist, Eq. (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/majorana_elimination/spatial_reflection_seam_test.md), [arbitrary-cut canonical scalar insertions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_scalar_arbitrary_thermal_slices.md#L5-L24).

Group all equal normal-time marks into the complete marked slice, before cyclically ordering the distinct slices. For source amplitude $D=\prod_j Q_j S^{\ell_j}$ in that cyclic order, $\ell_j\ge1$, $\sum_j\ell_j=N$. Let $b_*=\prod_j\|Q_j\|$. On the odd physical subspace Schatten Hölder with exponents $N/\ell_j$ for the positive powers and infinity for the bounded marks gives $|\operatorname{Tr}(P_-D)|\le b_*pZ_A$. On the whole space it gives $|\operatorname{Tr}D|\le b_* Z_A$. Since $\operatorname{Tr}(\Pi D)=\operatorname{Tr}D-2\operatorname{Tr}(P_-D)$, the normalized seam difference satisfies
$$
 |W_P-W_A|\le \frac{4p}{1-2p}b_*
       \le e_N b_*,
 \qquad e_N=\frac{4\epsilon_N}{1-3\epsilon_N}\quad(\epsilon_N<1/3).
 \tag{3}
$$
Each slice preserves parity, so the odd trace bound costs one full power of $p$, for every set of slice gaps. Coincident sites use the joint derivative including its factorial. For two affine mass sources $b_*\le B$, also when they coincide. Equation (3) applies to more parity-even marked words whenever their true same-slice coefficient and orientation-specific norms are supplied. For odd individual slice operators the restriction of all factors to the odd subspace fails.

Apply (3) three times to move from the original thermal spin structure to antiperiodicity in all four directions. Every step uses (1) for the two intermediate sectors. Write $C_{\rm T}(r)$ and $C_*(r)$ for the two translation-invariant, normalized mass-pair kernels. Then for every lattice relative displacement, including wrap-around,
$$
 |C_{\rm T}(r)-C_*(r)|\le 3e_N B,\qquad
 |C_{\rm T}(r)|,\ |C_*(r)|\le B .
 \tag{4}
$$
For the two size bounds choose a normal with AP closure. The all-AP spin character is unchanged by each proper signed permutation of axes. The isotropic Wilson action, the Haar integral and a marked scalar site mass are covariant under this lattice change of variables, with the ordinary spin lift and sitewise changes of seam representatives. Equivalently the normalized Pfaffian polynomial transforms by congruence of its full Majorana matrix, with orientation fixed by its common positive large-mass coefficient. Hence $C_*(g r)=C_*(r)$ exactly for all $g$ in the 192-element proper hypercubic group $\mathcal H$. Lattice winding changes no scalar source sign. This comparison retains the original $C_{\rm T}$ as the left-hand law.

## Projecting relative test angles

Use the lifted compact chart, both argument projections in $B_R(0)$, $2R<L$, and $F_r(u)=F(u,u+r)$, $H(r)=\int F_r(u)\,du$, as in the center estimate. For arbitrary $Q\in SO(4)$ put $\delta_QH(r)=H(Q^{-1}r)-H(r)$ and $P_{\mathcal H}h(r)=|\mathcal H|^{-1}\sum_{g\in\mathcal H}h(gr)$. Define $V_R=(4R+a)^4$. For integer $s>2$ use $D_s,E_s$ of the center note. The physical source difference has the following finite error decomposition:
$$
 \left|W_{\rm T}(F^Q)-W_{\rm T}(F) -
 a^4\sum_{r\in a\mathbb Z^4} C_*(r\bmod L)\,(P_{\mathcal H}\delta_Q H)(r)\right|
 \le V_R B\left[2(a/2\pi)^{2s}E_sD_s+
                  3e_N\|\delta_QH\|_\infty\right].
 \tag{5}
$$
First take Poisson summation in $u$ for each of the two tests, using $|C_{\rm T}|\le B$. Apply (4) to the resulting relative sum. Finally reindex that sum by each $g\in\mathcal H$, using the all-AP invariance and the full lifted difference lattice. A rotated torus or a rotated link path is unnecessary. Equation (5) applies to any source with $P_{\mathcal H}\delta_QH=0$ for the requested $Q$. In particular, a radial center part may be added to any subspace whose full $SO(4)$ orbit averages to zero under $\mathcal H$. The result is unchanged for sums of such tests. If $B$ grows polynomially in $a^{-1}$ and $N$, the two errors vanish to arbitrary order on a fixed physical side $L$ where $a=L/N$. For other calendars use (5) with the actual $a,N,B$.

There is also a one-switch version with the all-periodic kernel $C_{\rm P4}$. Changing only the temporal seam gives $|C_{\rm T}-C_{\rm P4}|\le e_N B$; (1) bounds its original denominator away from zero relative to $Z_{\rm T}$. This invariant reference is a supertrace, and its size bound from the ordinary A trace is $B/(1-2p)$. The proof of (5) only uses the size of $C_{\rm T}$ in the cubature error. Thus (5) holds with $C_*$ replaced by $C_{\rm P4}$ and $3e_N$ replaced by $e_N$. The all-AP form additionally keeps a positive transfer for the invariant reference on every normal. This sharpening was suggested by the independent internal AI reviewer.

**Quadrupole.** For a traceless symmetric $4\times4$ matrix $A$, any $H(r)=h(|r|^2)\,r^TAr$ has $P_{\mathcal H}H=0$. Paired sign changes kill cross terms, and the uniform permutation average sends every diagonal coefficient to $\operatorname{tr}(A)/4$. The same holds after conjugating $A$ by every $Q$. Equation (5) therefore proves an arbitrary-rotation bound for these nonradial relative tests, including $h$ smooth with support in a nonzero compact annulus. For example $F(u,v)=g(u)h(|v-u|^2)(v-u)^TA(v-u)$ realizes this center with $\int g=1$. Terms odd under $r\mapsto-r$ also average to zero, since $-I\in\mathcal H$. This proof concerns coordinate dependence of smeared *scalar* sources, independent of any field representation-branching calculation.

**Quartic.** For any homogeneous harmonic quartic $Y$ put
$$
 T_4(r)=\sum_{i=1}^4r_i^4-\tfrac12|r|^4,\quad
 c(Y)=\tfrac12\sum_{i=1}^4Y(e_i).
$$
Then $P_{\mathcal H}Y=c(Y)T_4$. Indeed, paired sign changes leave only even monomials or $r_1r_2r_3r_4$. A transposition combined with a single sign reversal preserves orientation and kills the latter. The remaining invariant quartics are spanned by $\sum r_i^4$ and $|r|^4$; harmonicity leaves precisely $T_4$, since their Laplacians are $12|r|^2$ and $24|r|^2$. Evaluating at $e_1$ gives the coefficient. For $H=h(|r|^2)Y(r)$ the explicit term subtracted on the left of (5) is therefore
$$
 [c(Y\circ Q^{-1})-c(Y)]\,
 \underbrace{a^4\sum_r C_*(r\bmod L)\,h(|r|^2)T_4(r)}_{\mathcal M_4(h)} .
 \tag{6}
$$
Controlling this one functional for each compact annular radial profile $h$ addresses the entire harmonic-quartic scalar sector. For $Y=T_4$, the identity gives coefficient one, whereas the plane rotation with cosine $3/5$, sine $4/5$ gives $337/625$. Even exact all-AP symmetry at all lattice spacings leaves $\mathcal M_4(h)$ undetermined. This is a residual in the actual signed construction, not evidence that its physical limit is nonzero.

**Boundary for scalar spherical harmonics.** Degree two and all odd degrees are exceptional. For every even degree $\ell\ge4$ there is a nonzero $\mathcal H$-invariant harmonic of that degree. Choose $b,c\ge0$ with $\ell=4b+6c$, and set $p=(\sum r_i^4)^b(\sum r_i^6)^c$. Its harmonic projection in the usual homogeneous decomposition $p=p_{\mathrm{harm}}+|r|^2q$ is invariant, by uniqueness and commutation with orthogonal coordinate changes. It is nonzero: on the complex null vector $(1,1,i\sqrt2,0)$ the two factors are $6$ and $-6$, so $|r|^2=\sum r_i^2$ cannot divide $p$ as a polynomial. Thus exact finite-group symmetry alone cannot annihilate the *entire* harmonic space at any such degree.

Equations (3)–(6) use the supplied signed mass window. A common tuned source hierarchy, nontrivial separated gluino spinor covariance, general anisotropic counterterm responses, and control of $\mathcal M_4$ or higher surviving angular channels do not follow. D10's choice of common sequence and the full four-space limit remain separate. The side-dependent assumptions and the rank-two theorem above can be checked before that choice.
