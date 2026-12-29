# The microscopic SUSY and translation rows on the Higgs trajectory

The field limit by itself would not determine how the microscopic Ward marks behave. This note takes the variations of the actual density **before** either limit. A link hit in a squark hop and the Yukawa derivative in a spin equation now have leading terms. Sending every explicit factor of $g$ to zero would miss both. We use the prescribed contact convention with unvaried algebraic spin partners.

## 1. Domain and table

Use [Higgs fields (1)](higgs_fields.md#1-trajectory-and-physical-source-fields), the optional sector or drift choices of [Selection](higgs_selection.md), and the profile lift of [Profiles (1)](profiles_bv.md#1-the-lift). Use smooth compactly supported spinor and vector profiles $\zeta,T$ in the testing chart, with
$$
             z_x=\zeta(ax)/\sqrt{2a},\qquad \tau_x=T(ax)/a
$$
for the lattice ghosts. For translations we read the coefficient of the independent odd mark. Take arbitrary joint smooth compact tests of elementary fields and differences, allowing coincidences under the smearing. Any fixed finite ordered list of SUSY or translation variations of such fields and transports is included. We allow **one** additional action mark, equation or closure row as specified below, with its internal fields on the indicated stencils. A later product prescription can be applied to several unsplit composite labels. We do not claim unrenormalized convergence for products of several composite rows at a common point.

Use the constant $q$ of the first-limit flat frame in [Fields section 3](higgs_fields.md#3-derivation-from-the-finite-gaussian-on-the-regular-cone), equal to $z_0/a$ above threshold and zero otherwise. In this section we describe the slots after $g\to0$ at fixed $N$. A bar on $F$ is the four-leaf average. Write $A_\mu^\pm$ for the average of identity and a one-step shift in the indicated direction, $\partial^+,\partial^c$ for forward and central differences including $a^{-1}$ and $X^c_\mu=A_\mu^- X_\mu$. Use the actual spin cuts when shifting a spinor, and the product rule for boundary signs.

For either variation $\delta$ define the following two columns. $L_\mu$ is a link variation before the endpoint averaging, and $U_\sigma$ the normalized variation of the original scalar.
$$
 \begin{array}{c|cc}
  &L_\mu & U_\sigma\\ \hline
 Q &\ell_\mu=\zeta^T C\gamma_\mu\chi
                       & b_\sigma\zeta^T C\xi_\sigma\\
 P_T & T^\nu\bar F_{\nu\mu} & T^\nu X_\nu^{c,\sigma}
 \end{array}                                                            \tag{1}
$$
In lattice variables $U_\sigma$ denotes $\delta\phi_\sigma/a$. Take $q_+=q$, $q_-=\bar q$. The remaining rows after the first limit are
$$
 \begin{aligned}
 \delta q_\sigma&=0,&
 \delta F_{\mu\nu}&=\partial_\mu^+ A_\nu^+L_\nu-\partial_\nu^+ A_\mu^+ L_\mu,\\
 \delta X^\sigma_\mu&=\partial_\mu^+ U_\sigma+t_{A_\mu^+ L_\mu}q_\sigma,&
 \delta D&=d\mu_q U,\\
 Q\chi&=\gamma(\bar F)\zeta-i\Gamma\zeta D,&
 Q\xi_\sigma&=b_\sigma P_\sigma\gamma_\mu\zeta X_\mu^{c,\sigma},\\
 P_T\Psi&=T^\nu\partial_\nu^c\Psi,\qquad \Psi=(\chi,\xi).
 \end{aligned}                                                          \tag{2}
$$
There is no summation of a free direction index on the right sides.

Indeed in the link frame $(\delta U_e)U_e^{-1}/g$ is $a$ times the transported endpoint average of $L_\mu$ at the flat background. In the scalar gradient (1) of Fields the link derivative therefore gives
$$
    \frac{g a}{a^2}\,t_{A_\mu^+L_\mu}W(U_e)\phi_y
             =t_{A_\mu^+L_\mu}W(U_e)q_y ,
$$
where $q_y=g\phi_y/a$ before the limit, with the exact transported average understood at finite links. This cancellation holds **before** invoking the bounds. Similarly $\delta D=d\mu_{q_x}U$ exactly and $\delta q_\sigma=g U_\sigma$. The latter vanishes at fixed $N$. In $Q\chi$ the coefficient of the moment is $-2ig/(\sqrt{2a}\sqrt2 a^{3/2})$ multiplying the bare moment, which gives the displayed $-i$. The other coefficients follow as in [Ward limit (3)](ward_limit.md#3-elementary-variations).

In all further variations of analytic link factors there is a factor of $g$. The exceptions from the explicit inverse powers in $F,X,D$ have already been treated by passing to the bounded slots as above. Thus the induction for further variations closes with polynomial bounds in the variables of [Stability](sqcd_stability.md) at fixed $N$. A hit on an ordinary external path vanishes. Its endpoints in (1) of Fields are already bounded slots. Ordered words therefore give the iterates of (1)–(2). In the second limit the averages tend to identity and the differences to the corresponding derivatives. One can move the shifted differences through the smooth joint test using discrete product rules, with a bounded number of derivatives of the profiles. The justification then follows from Fields sections 3–4, including the extra constant columns below and at threshold.

The continuum $Q$ is precisely (2) of [Charges](higgs_charges.md#1-linearized-bv-with-the-background-retained), localized before differentiating. For $P_T$ one obtains
$$
     P_T F=d(\iota_T F),\qquad
     (P_T X)_\mu=T^\nu\partial_\nu X_\mu+
                                      (\partial_\mu T^\nu)X_\nu,\qquad
     P_T D=T^\nu\partial_\nu D,\qquad P_T\Psi=T^\nu\partial_\nu\Psi .
                                                                        \tag{3}
$$
The scalar-gradient identity uses $dX=t_F q$, and the scalar-moment identity uses $d\mu_q(t_b q)=0$.

## 2. The action derivative, including the actual Yukawa and auxiliary terms

Use $\int_a=a^4\sum_x$. First consider $Q$. The following list gives separate first-limit contributions to the exponent variation against any stated external tests.

1. The Wilson term is $-\int_a\sum_{\mu<\nu} F_{\mu\nu}\delta F_{\mu\nu}$ by [Ward limit (2)](ward_limit.md#2-a-common-finite-selection).
2. The scalar terms are
$$
                 -\int_a \left\{\sum_{\mu,\sigma}
                         (X_\mu^{-\sigma})^T\delta X_\mu^\sigma+
                                          D^T\delta D\right\}.          \tag{4}
$$
   One can separate the two gradient parts in (2) and the two Wirtinger derivatives in the moment variation.
3. The spin derivative term is $\int_a (Q\Psi)^T E^\mathrm{lat}$ where, writing $X'$ for the two spin auxiliaries in the same physical normalization,
$$
 \begin{aligned}
 E^\mathrm{lat}
   &= C\left[\frac2a D_{\rm ov}\Psi+
                  \mathcal M_{\rm ch}(q) R_\alpha (\Psi+X')\right],\\
 \mathcal M_{\rm ch}(q)&=P_+\mathcal M(q)+P_-\overline{\mathcal M(q)} .
 \end{aligned}                                                          \tag{5}
$$
   Use the block diagonal free overlap, and the filter of [Matching (1)](sqcd_matching.md#1-what-to-put-in-the-integrand) on the flat AP grid. Before the first limit its transpose occurs in the gluino derivative, and the filter acts on the summed gluino in the matter derivative. After that limit the constant matrix intertwines the shifts and (5) follows for **both** blocks. The coefficient is $2/a$ times the off-diagonal lattice mass $a\mathcal M/2$. The kinetic, summed-mass, principal and algebraic pieces in (5) have separate readings.
4. Differentiating a gauge collar gives a factor of $g$ times a bounded differentiated product on the closed support, with no division by the collar. The response of the polar kinetic term to a link hit, and that of the filter itself, each has an extra $g$. The direct scalar derivative in the Yukawa vertex has $\delta q=g U$. So does the variation of the added local counterterm and the optional pin. At each fixed $N$ these pieces all vanish **separately**, including the two principal and auxiliary members of every varied summed term.

For this reduction use the majorants of Limits section 6 and the actual unnormalized skew minors. The estimates apply to every listed piece, since after the indicated exact cancellations all coefficients have at most polynomial growth in the bounded slots. A differentiated gauge collar can use the majorant without its collar factor because the Wilson price, the closed support and the same fixed charts suffice. Every overlap derivative used here is bounded on that support at fixed $N$. In particular there is no expansion around an invertible skew matrix on the full supported lattice.

After the first limit each nonzero $Q$ row has one linear bosonic and one linear fermionic leg, with zero internal contraction. In the second limit the bosonic legs and all finite differences obey the bounds of Fields. On spinors the factor $2D_{\rm ov}(ap)/a$ has norm bounded by $C|p|$ and tends to $i\gamma\cdot p$. The filter is uniformly bounded and tends to one, the mass has norm at most $C\|q\|$ and the auxiliary mixed contraction tends to zero by (6) of Fields. For an internal row leg one can use the rapid external test decay on the momentum of its partner. Each such momentum is assigned to a distinct external slot. This works for joint smooth tests and yields a polynomial envelope in $q$ uniformly over the position of the marked row. The constant extras below and at threshold contribute $O(L_a^{-2})$ or smaller in these tests. Therefore each piece above has the indicated continuum limit, with
$$
                   E^\mathrm{lat}\longrightarrow
                            C(\slashed\partial+\mathcal M_{\rm ch}(q))\Psi .
                                                                        \tag{6}
$$
In particular the finite order-one Yukawa equation term survives but its algebraic partner contribution disappears on these elementary smears. The sum of the $Q$ pieces converges to (6)–(7) of Charges with the differentiated profile. This conclusion was obtained by inspecting the marked action contributions, without using an external-hit identity to define them.


## 3. The translation action mark and its possible vacuum contraction

For $P_T$ also include its reference divergence in [Profiles (2)](profiles_bv.md#2-two-extra-terms). At a flat link the trace there is constant, and the coefficient differences sum to zero. Its weighted insertion therefore tends to zero at fixed $N$. The $P_T$ derivative of the action has the same first three formulas of section 2 with $\delta=P_T$, including (5) paired with $P_T\Psi$. The positive-$g$ pieces vanish by the same argument. This time same-statistics fields occur in a row. We use the **summed** translation derivative in the following statement.

The internal contraction of this sum is exactly zero after the first limit, conditionally on the scalar background. Here is the trace argument on the finite torus. Each coefficient in the internal expectation multiplying $T^\nu_x$ is constant in $x$ by translation invariance, with the spin boundary signs canceling. Thus it suffices to test constant $T$. Above threshold the bosonic exponent is the quadratic exponent of [Limits (6)](sqcd_limits.md#3-above-the-threshold) in a transverse slice. Equivalently allow all periodic $A,R$ with action depending on their linear slots $F,\mathcal R X,D$ of Fields, with $ip$ replaced by the forward difference. Its null space consists of gauge variations and constant scalars in $\ker H^T$. This follows momentum by momentum from $dA=0$, $d_0R+JA=0$, $H^TR=0$ and $M>0$. Taking independent normal scalar means and a divergence-free $A$ gives a complement. The infinitesimal linear operation on potentials,
$$
             \delta A_\mu=A_\mu^+(T^\nu\bar F_{\nu\mu}),\qquad
                    \delta R=T^\nu\mathcal R X^c_\nu ,
$$
kills that null space. It induces exactly (2). The trace on the quotient equals the trace on the original finite potential space regardless of which complement is used. The trace on $R$ is zero by the central difference, and on a link direction $\mu$ its diagonal Fourier multiplier is
$$
        \sum_{\nu\ne\mu} T^\nu
                   \cos^2(ap_\mu/2)\,i\sin(ap_\nu)/a ,
$$
with zero sum. Thus the normalized bosonic Gaussian has zero mean variation of its exponent, by ordinary integration by parts on the complement.

The spin variation has zero trace on the full principal plus auxiliary space by the AP central difference and zero operation on the auxiliary block. Finite Berezin integration by parts therefore gives the same conclusion for the spin contraction, including its mass term. Below and at threshold condition also on the extra constant columns of Limits. The nonconstant potentials give the massless calculation with the harmonic link modes removed, the omitted null constant modes being killed by the homogeneous linear part. For constant $T$ all terms involving just the extra constants vanish after differencing and $D$ is unchanged. Linear terms in centered fluctuations have zero expectation. This proves the cancellation there too.

We can consequently evaluate the translation mark by contracting its two legs only to external slots, with the same momentum argument as in section 2. This proof does not discard a possibly divergent separate self-contraction on an individual kinetic or mass term. For the sum it gives
$$
        \big\langle P_T\mathcal A\big\rangle
           =-\left\langle \int\partial_\mu T^\nu\,
                              :\!\mathcal T_{\mu\nu}\!:_q\
                                                   \mathcal A\right\rangle ,
                                                                        \tag{7}
$$
where, writing $\mathcal L_q$ for the entire exponent density in (1) of Charges,
$$
  \mathcal T_{\mu\nu}=-\delta_{\mu\nu}\mathcal L_q
           -\sum_\rho F_{\mu\rho}^T F_{\nu\rho}
           -(\mathcal R X_\mu)^T\mathcal R X_\nu
           +\tfrac12\Psi^T C\gamma_\mu\partial_\nu\Psi .
$$
To check this formula, (3) gives transport of the entire density by $T^\nu\partial_\nu$ and the extra terms exhibited after $-\delta_{\mu\nu}\mathcal L_q$. Integrate the transport by parts. The Wick prescription in (7) just expresses the absence of the internal contraction proved above. No symmetric improvement of the spin stress has been assumed. This is the translation convention of the prescribed lattice profile.

## 4. The corrected square and its contacts

Read the principal spin equation on a product of elementary slots, including the exact derivative of the summed Yukawa action. The contraction of (5) with $\Psi^T$ is $-a^{-4}\delta_{xy}$ times the full identity after normalization. The other elementary pairings of this equation vanish. Equivalently this is the **weighted** Berezin removal identity even before reaching a flat background, using the interacting equation in place of (5). In the spin-pair variables a principal derivative removes principal slots, with the sign for their ordering, and has no derivative on a purely bosonic slot. This justifies the distributional contact in (6), including the mixed channels.

For the localized ghost write $h=\Gamma\zeta$, $v_\mu=\zeta^T C\gamma_\mu\zeta$, $B_\zeta=\zeta_+\zeta_-^T+\zeta_-\zeta_+^T$, and $E=(E_\chi,E_\xi)$ for (6). In the limit
$$
 \begin{aligned}
  (Q^2+P_v)(F,X,D,q)&=0,\\
  (Q^2+P_v)\chi
          &=-hh^T E_\chi+
                \gamma^{\mu\nu}\zeta\,(\partial_\mu\zeta)^T C\gamma_\nu\chi,\\
  (Q^2+P_v)\xi_\sigma
          &=2P_\sigma B_\zeta E_\xi
                 -2P_\sigma\gamma_\mu\zeta\,(\partial_\mu\zeta)^T C\xi_\sigma .
 \end{aligned}                                                          \tag{8}
$$
Indeed for undifferentiated profiles use (2)–(3) of Charges. $Q^2 F$ differentiates $Q\ell=-\iota_v F$, and $Q^2 X^\sigma$ differentiates $-v^\nu X_\nu^\sigma$ and includes the link square $-t_{\iota_v F}q_\sigma$. This is precisely $-P_v$ with the profile derivatives of (3). The scalar-moment square uses $H^T J=0$. In the spin rows the differentiated profile comes only from the variation of $F$ or the derivative part of $X$. The added mass and moment terms contain no derivative of $\zeta$. This gives the two explicit extra terms as in [Ward limit (7)](ward_limit.md#6-closure-and-equation-contacts).

In the physical units of (1) the lattice BV Hessians contribute $+hh^T E_\chi$ and $-2B_\zeta E_\xi$ to the corrected rows inside the overall sign of Profiles (4). This follows from the same two ghost and field scale factors as in [Ward limit (8)](ward_limit.md#6-closure-and-equation-contacts), now with (5). Thus the raw spinor-square contacts are exactly (5) of Charges and are canceled with their full order signs. The extra nonlinear endpoint bracket in the finite link square has two powers of $g$ and at most one is consumed in either $F$ or $X$. It vanishes here. The differentiated-profile terms of (8) remain and vanish on a constant plateau. Polarizing $\zeta$ gives all ten symmetric coefficients. In particular the constant rigid master equation and the local profile identities have different contact content.

## 5. Selection and scope

Include the marked slots and their components up to length $N$ in the finite tests of [Fields section 5](higgs_fields.md#5-a-single-sequence-of-actual-compact-integrals), including each differentiated link choice, scalar, kinetic, equation and filter part in section 2 and the total translation row. Require the same normalized coordinate error. The polynomial bounds of sections 1–2 and the support bounds prove existence of the simultaneous small-$g$ tail even with (1) of Selection. The number of coefficients used in any fixed continuum smearing and their scaling obey the same estimates as there. This completes the passage to (7)–(8) for **microscopic** marks on this trajectory.

This proof covers an actual source-weighted SUSY variation of the matched regulator, a summed translation variation and the corrected square. The actions and rates are different from the selected logarithmic interacting $SU(2)$ construction. The nonvanishing Yukawa term here is a limiting mass vertex on a random or selected background, with zero scattering coupling.


[The symbol tests](check_higgs_ward.py) compute the trace on the full and positive-mode bosonic spaces of a $4^4$ box, including the extra nullity at zero momentum. They also use the two by two physical and algebraic spin matrix with the actual overlap and filter symbols, averaged link endpoints, clover leaves and central scalar differences. At fixed input momenta for $U(1)$, $SU(2)$ and $SU(3)$ the current and square tests compare the nonzero finite errors at four spacings. The exact contact test uses the whole inverse against the principal equation. The convergence proof above uses joint tests and is independent of these numerical checks.
