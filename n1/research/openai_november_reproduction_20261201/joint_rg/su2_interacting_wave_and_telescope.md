# Actual initial-shell thermal wave margin and exact stationary endpoint bridge

Same pinned Wilson–Majorana contact and physical normalized body as in su2_thermal_wave_anchor.md, with one literal outer gauge block at a fixed \(L=3^d\), all site/frame and bond tags, and #157 collapsed **fermion** contact. This note reuses the audited logarithmically-growing finite whitening degree/#186 one-copy argument in reset_analytic_recentered_pressure.md. No later generated density is assumed positive or bare. The following wave is the complete retained degree-two coefficient in the true conditional representation at coarse \(V=1\), not the integrated **physical** two-current Ward mass.

## 1. Normalized interacting first-shell wave

Let \(D'(U;m)\) be the actual Schur two-leg coefficient from the full source-preserving normalized Gaussian push. At real \(m\) in the bare interval use the actual **positive conditional** Haar and tag law \(\nu_F\) at \(V=1\). The normalized log in retained \(\chi\) has exact degree two \(-\chi^T C_c\overline D'\chi/2\), where
\[
 \overline D'=E_{\nu_F}D'(U;m).
\]
Indeed the coefficient at retained degree zero was normalized by the same true \(Z_F(1)\), and nonlinear terms in the logarithm start at degree four. Explicitly, with the positive original conditional block kernel from October RG/Block.lean lines 26–72 (pin b379615f559643d30b49fb2e05e1efb83d755fc8),
\[
 \begin{split}
 K_\beta(U,V)&=\mathrm{penaltyZ}(\beta)^{-4V_c}
 \sum_t\mathrm{likelihood}(U,t)\,
  \exp[-\beta\lambda\sum_e\operatorname{price}(V_eQ_e(U,t)^{-1})],\\
 Z_F(1)&=\int e^{-\beta S_f(U)}W(U;m)K_\beta(U,1)\,d\mathrm{Haar}(U),\\
 R_{xy}&=\int e^{-\beta S_f(U)}W(U;m)K_\beta(U,1)
           [D'(U;m)-D'(1;m)]_{xy}\,d\mathrm{Haar}(U).
 \end{split}
\]
Thus the bound below is the explicit **relative** bound \(\sup_x\sum_y(1+\operatorname{dist}(x,y))\|R_{xy}\|/|Z_F(1)|\le C_Lg(1+|\log g|)^{30}\) for this same denominator (positive at real parameters and interpreted by its local zero-free disk when complex). The matched good comparison is used only through connected logarithms with an insertion: its normalization ratio to the exact total partition need not be close to 1 uniformly in \(V_c\). Gauge fixing by the exact forest transformation fixes all coarse roots, hence does not rotate retained legs. This argument uses the actual normalized law. It does not get \(\overline D'\) by an averaged inverse, by deleting the source/contact factor, or from the signed physical expectation after remaining fields are integrated.

There is a weighted row bound for this coefficient difference. With \(g=\beta^{-1/2}\) and \(K=O_{L,p}(1+\log(1/g))\), for real sufficiently small \(g\), uniformly in the even coarse period and throughout a fixed complex disk near an admissible real bare mass,
\[
 \sup_x\sum_y (1+\operatorname{dist}(x,y))
    \|(\overline D'-D'(1;m))_{xy}\|
   \le C_L g(1+|\log g|)^{30}. \tag{1}
\]
Here the θ=0 physical thermal twist is included in rows and Fourier symbols; the mass disk is that from the actual \(\gamma/8\) tube. Here are the inputs and normalization for (1).

- The exact #157 Schur expression consists of the finite-range \(c_L,Q_L\) and the grouped-power \(M^{-1}\), with the same path-wise reversed legs as the source polynomial. The original compact link tube and uniform \(\rho<1\) give exponentially summable connected row atoms in declared size before whitening, by fixed-power grouping: each grouped factor lives in a fixed box with row sum made small, then product supports concatenate. This applies to the true \(D'(U;m)\), not to a truncation of its inverse or to an inverse of \(D'\).
- Mark the **difference** \(D'(U;m)-D'(1;m)\) at retained degree two, keeping the source sector up to degree two as a nilpotent algebra. On every good support at \(V=1\), the common pure-gauge saddle is exactly 0 by stationarity and uniqueness. One short mark costs \(O_L(gR)\) times its support size in the bounded good variables \(U=\exp(i gT_K\phi)\). The short support inflation and anchor counts are the same polynomial \(O_L(K^4)\) from the audited scalar proof. A long mark receives the same exponentially small absolute tail as the unmarked grouped inverse. A mark on a bad collar costs at most its true compact absolute row norm times the collar size \(O_L(K^4|B|)\); enlarge the coefficient of \(R^2\) to absorb that polynomial in the already arbitrarily small \(\exp[-c_LR^2|B|+C_LK^4|B|]\). There is at most one mark in the degree-two sector, so no exponential in an amplified bad mark is used.
- Apply the exact connected logarithm with one marked factor. Its rooted coefficient bound is linear in the rooted mark norm: all other factors obey the same weak/bad smallness budgets and the rooted expansion is absolutely summable. The coefficient without any mark, including its true conditional denominator, disappears by source normalization. The scalar partition has the local zero-free mass disk supplied by the connected expansion, so the same mass continuation controls this coefficient and its first bare-mass derivative with an additional \(8/\gamma\) factor. This uses the actual complex mass series, not a derivative of a source-dependent collar correction.
- The marked two-leg support is connected on the lift. Weighted support exponent \(b_K\asymp(1+K)^{-4}\) pays the first displacement moment \(\operatorname{dist}(x,y)\le |X|\), since \(s e^{-b_Ks}\le b_K^{-1}\). For a wrap, choosing a minimum displacement changes both AP Fourier phases by the same sign; the row norm still bounds it and the thermal sign stays in the physical symbol. Even if one uses a polynomial bound \(g(1+K)^{20}\) before the extra moment, the displayed power 30 is conservative. Cauchy in the already established relative-\(\beta\) body disk \(c_L b_K/R^2\) would similarly add the factor \(O_L((1+K)^8/\beta)\) to the genuine tied incoming-coupling response of this first-step difference with sources fixed.

For a finite physical \(\pm q_f\), \(|q_f|\le1/2\), the quotient \(|\sin(q_f r)|/|\sin q_f|\) is at most \(2|r|\) (indeed the Chebyshev inequality gives \(|r|\) for integers). Hence (1) controls the projected odd wave quotient uniformly even for \(q_f\to0\). \(D'\) and its actual real average have \(\gamma_5\) hermiticity (Wilson has it, \(Q_L,c_L\) are spin-trivial, and the Schur complement preserves it); the \(\gamma_0\)-trace is pure imaginary, so the wave quotient is real. The exact free \(W_{q_f}(0)=1\) now yields
\[
 \boxed{W^{\rm int}_{q_f}(0)=1+O_L(g(1+|\log g|)^{30}).}
\]
The free anchored mass-disk row bound also gives a finite uniform-in-\(q_f\) \(|\partial_m W_{q_f}(m)|\le C_L\) near \(m=0\). Consequently there is a fixed-width (stage-dependent) real initial interval inside the bare cap on which \(W^{\rm int}_{q_f}(m)>1/2\) for all large \(\beta\). A positive post-push wave coordinate exists there without a formal expansion in \(q_f\). This real interval is not asserted to contain the B08 critical mass; nor does a correctly normalized temporal wave by itself prove the spatial wave anisotropy is an acceptable residual.

## 2. Exact finite-q stationary interpolant, not a Nyquist proxy

Use the periodic gauge partner \(q=q_g\), direction-1 link polarization with temporal dependence \(e^{iqx_0}\). In positive rooted gauge coordinates the response solves \(m_q=\lambda H^{-1}P^*B_q\), with \(H=d^*d+\lambda P^*P\). Coarse temporal momentum may be nonzero, but the two frame terms in the **active** direction 1 cancel because its Fourier component is zero, and the straight sum kills \(p_1\ne0\). The two other passive nonzero aliases are killed by the centered convolution. Reflection of \(x_1\) makes the active transverse sector independent of the other three coarse components; this is the finite lattice symmetry of the actual anchored frame, with phase factor one since \(q_1=0\). Thus only temporal aliases \(p_\alpha=(q+2\pi\alpha)/L\), \(0\le\alpha<L\), enter. Set
\[
 w_\alpha=\left[\frac{\sin(q/2)}{L\sin(p_\alpha/2)}\right]^J
 \quad\hbox{up to the centered Dirichlet sign},\qquad
 d_\alpha=4\sin^2(p_\alpha/2),
\]
\[
 r_\alpha=\frac{\overline w_\alpha}{L^3d_\alpha},\quad
 s=L^{-2}\sum_\alpha |w_\alpha|^2/d_\alpha,\quad
 a_\alpha=\lambda r_\alpha/(1+\lambda s).
\]
Here \(L^{-3}\) is the exact unit-amplitude coarse/fine adjoint convention \(L(V_c/V_f)=L^{-3}\). These are literal amplitudes of the stationary linear profile, not just a trial form. They give a quantitative small-q proof. For \(0<q\le\min(1/2,\sqrt{12/J})\), the principal \(w_0\ge1-Jq^2/24\ge1/2\). The nonprincipal sine denominators are at least \(1/L\), so \(d_\alpha\ge4/L^2\) and \(|w_\alpha|\le(q/2)^J\). Therefore \(s_0=L^{-2}|w_0|^2/d_0\ge1/(4q^2)\), and \(s_\perp\le (L-1)(q/2)^{2J}/4\). Elementary substitution gives
\[
 |a_0-1/L|\le L^{-1}q^2[J/12+8/\lambda+2(L-1)(q/2)^{2J}],\qquad
 |a_\alpha|\le L^{-1}q^2(q/2)^J\quad(\alpha\ne0).
\]
At the actual paired probe family \(q\to0\) geometrically. This is stronger than a bare \(O(q^2)\) bound on nonprincipal aliases. The centered row sign has no bearing on these sizes or on the diagonal alias polarization identity.

## 3. Exact determinant factorization, plus the endpoint estimate still needed

For the true oriented Gaussian at a fixed gauge background, normalized Grassmann integration gives the exact identity
\[
 \frac{\operatorname{Pf}(C_f D_f)}{\operatorname{Pf}(C_f)}
 =
 W\,
 \frac{\operatorname{Pf}(C_c D'_c)}{\operatorname{Pf}(C_c)} .
 \tag{2}
\]
It follows by integrating both sides of the source-preserving blocking identity over the complete retained field. The normalized conditional block kernel integrates to one, so there is no undetermined scalar; equivalently the squared determinant identity is the finite Schur complement with the factor \(\det c_L\), and the original charge/Gaussian orientation fixes the sign. Identity (2) is valid algebraically even if some factors vanish. Logarithmic derivatives use the actual nonzero stationary neighborhood, not a substitution on zero configurations. The retained determinant is that of the **generated** \(D'_c\), never a freshly substituted Wilson comparator.

Along the same stationary map \(I_s\), let \(F_{s+1}=-\log\operatorname{Pf}(C_f D_f)/\operatorname{Pf}(C_f)\) on the actual branch and \(F_s=-\log\operatorname{Pf}(C_c D'_c)/\operatorname{Pf}(C_c)\). Equation (2) gives
\[
 F_{s+1}(I_s(V))=-\log W_s(I_s(V))+F_s(V).
\]
All first derivatives in link fields at identity vanish by constant color conjugation, so the second derivative chain rule needs only the actual linear interpolant above. Fine translations separate the aliases exactly in the translation-invariant endpoint Gaussian. Therefore the cosine-plus-sine Hessian identity includes the **exact** principal amplitude and all nonprincipal terms:
\[
 \Pi_s(q_s)+\Pi_{\rm shell,s}(q_s)
     =\sum_{\alpha=0}^{L-1}|a_\alpha(q_s)|^2\,\Pi_{s+1}(p_\alpha).
\]
If the physical stationary effective action contains additional induced interactions, this Gaussian identity is the comparison reference, not the whole determinant/insertion equation for that action. Let \(J_s=\Pi_s(q_s)/(V_s\widehat q_s^2)\), \(\widehat q=2\sin(q/2)\). The principal prefactor is \(L^4|a_0|^2\widehat q_{s+1}^2/\widehat q_s^2=1+O_L(q_s^2)\) with \(q_{s+1}=q_s/L\). Thus the original actual symmetrized shell match would telescope as soon as the same generated reference endpoints give
\[
 J_s=a_f\log n_s+O_L(1),\quad
 \sup_{\alpha\ne0}|\Pi_{s+1}(p_\alpha)|/V_{s+1}\le C_Ln_{s+1},\quad
 V_s^{-1}\widehat q_s^{-2}|\mathcal E_s|\le C_L n_s^{-\epsilon},\quad \epsilon>0.
\]
Here \(\mathcal E_s\) is the mismatch from non-Gaussian stationary transport and from using the actual finite reference fit normalization; if the normalization multiplies the shell coefficient by \(\kappa_s\), retain its summable defect as well. On a geometrically increasing sequence the exact alias bounds pay the principal and nonprincipal errors summably. One gets an \(O(1)\) whole-window defect for any length, provided the quoted uniform endpoint data belong to the same tested mass/wave history. The expected one adjoint Majorana coefficient is the index \(a_f=C_A/(12\pi^2)\) in this convention, yielding \(2/11\) screening ratio, but its identification at the **generated** signed/critical endpoints is the smallest remaining polarization task here, not a consequence of (2) or of the proved initial positive body pressure estimate.
