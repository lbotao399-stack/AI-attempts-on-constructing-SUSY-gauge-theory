# Actual ordinary A0 regular-to-meromorphic rebind and full joint stationarity

Primary November 6ca21, (8.15)–(8.19), actual native `ActualOrdinaryRegularDualColumnSymbol432` definitions histOneStepNumerator/Remainder, histSh, histVregular, actualA0PrincipalSymbol, actualA0NonprincipalSymbol. Original physical alias normalization absorbed L^-4 into A0_l; unlike normalized wave coefficient, coarse Q1 is sum over aliases F1_l A0_l, and its actual physical adjoint has L^-4 per alias because fine cell norm L⁴. This proof uses exactly actual diagonal history S, O=actualOrdinaryPoleStep S step, no arbitrary projected A0. Applies to author ordinary-only bare history and separately hard2 inherited variant once respective analytic suppliers paid.

## 1. Actual meromorphic variables and precision
For real nonzero p in fundamental coarse cube, k_l=(p+2πl)/L, l centered odd alias, k0=p/L. Write b_l=histLocalBoxPower step k_l, e_{l,i}=histLine L k_l i, F_l=diag(b_l e_{l,i}) actual histF1Diag. Analytic star is reverse momentum plus transpose (on real ordinary actual conjugation), with negative alias reindex when needed. G_l=diag(S.Gmer(k_l)), G'=diag(O.Gmer(p)), q_l=(histQ k_l i), q'=histQ p. The actual finite line chain q'_i=q_{l,i} e_{l,i} follows geometric telescoping at k_l, e^{iLk_l}=e^{ip}; same analytic-star identity. Consequently F_l q_l=b_l q'. Fine/coarse positive meromorphic G are literal on this safe puncture domain, and O.Gmer satisfies exact covariance recursion
  G'=κ^-1 I+L^-4 Σ_l F_l G_l F_l^*.
This is native donor actualOrdinaryPoleStepFullCovariance432, not an unweighted alias sum.

For any actual split at safe q, let g_i=Gmer_i=Ghat_i/s, ρ=Σ_i q_i^* q_i/g_i, h=actualRegularHscalar. Actual principal chain + pole bridge (actualRegularHscalarFromPole432, actualRegularHSeamDenominator432) give ρ=s² h and H_{ij}=1/(g_i g_j ρ)=1/(Ghat_i Ghat_j h). Actual cochain d1 row i<j sends v↦q_i v_j−q_j v_i. Therefore the literal K=d1^* H d1 has entries
  K_{ii}=1/g_i−q_i q_i^*/(g_i²ρ), K_{ij}=−q_i q_j^*/(g_i g_j ρ) (i≠j).
Diagonal identity uses sum over j≠i and definition of ρ. Offdiagonal only true face {i,j} contributes, sign from the actual sorted exterior incidence, no orientation multiplicity. Thus
  K=G^-1−G^-1 q ρ^-1 q^* G^-1,
  Kq=0, q^*K=0, KG=I−G^-1 qρ^-1 q^*,
  GK=I−qρ^-1 q^*G^-1.
No use of Hermitian positive at nonreal; algebra valid on safe real then analytic physical symbol continuation. K' is same coarse formula.

## 2. Actual E_l, Cl quotient and regular A0 exactly
Define Gbar_l=histMeanGmer S k_l, Hhatbar_0=histMeanGhat S k0, Sh=Σ_{l≠0} b_l b_l^*Gbar_l (actual histSh). Let s'=O.s p=L² S.s(k0), a_step,i=histOneStepNumerator S step p i, R_i=histOneStepRemainder S step p i so O.Ghat_i=a_step,i+s'R_i (actual histOneStepGhatIdentity). Literal v=histVregular=b0 b0^*Hhatbar_0+(s'/L²)Sh.

Set D_E=Σ_l b_l b_l^*Gbar_l, E_l=b_l^*Gbar_l/D_E. Principal splitting gives
  D_E=L² v/s',  Σ_l b_l E_l=1.
D_E>0 for real nonzero p because each term nonnegative and principal nonzero. On the safe complex box v separately screened by actual uniform source. At principal E0=b0^-1(1−s'Sh/(L²v)), since Gbar0=L²Hhatbar0/s'. At l≠0 E_l=s' b_l^*Gbar_l/(L²v). Define actual C_l,i=L^-4 b_l^*G_l,i e_{l,i}e_{l,i}^*/G'_i. Principal C0,i=b0^-1 a_step,i/O.Ghat_i=b0^-1(1−s'R_i/O.Ghat_i), nonprincipal C_l,i=s' b_l^*G_l,i e e*/(L⁴ O.Ghat_i). Hence exact original (8.18):
  (E0−C0,i)/s'=b0^-1(R_i/O.Ghat_i−Sh/(L² v)),
  (E_l−C_l,i)/s'=b_l^*(Gbar_l/(L²v)−G_l,i e e*/(L⁴O.Ghat_i)), l≠0.

For coarse c let ζ=K'c, λ=q'^*G'^-1 c/ρ'=Σ_j q_j'^* c_j/(s' O.Ghat_j h'). Define meromorphic A_l c=L^-4 G_l F_l^* ζ+q_l E_l λ (actual (8.15)). Expand ζ=G'^-1(c−q'λ) and F_l^* q'=diag(b_l^* e e*)q_l. Thus A_l entries exactly
  1[i=j] L^-4 G_l,i F_l,i^*/G'_i
   + q_l,i ((E_l−C_l,i)/s') q_j'^*/(O.Ghat_j h').
Using the two quotient formulas above, diagonal term principal =L^-2 S.Ghat(k0,i) F0,i^*/O.Ghat_i; diagonal nonprincipal =L^-4 S.Gmer(k_l,i) F_l,i^* s'/O.Ghat_i. These are **literally** actualA0PrincipalSymbol and actualA0NonprincipalSymbol in the native code. Thus regular A0 equals actual (8.15) on real puncture, and its regular analytic continuation is the unique extension; no meromorphic evaluation at s'=0. Every nonprincipal denominator uses actual safe inherited W=L or prior cumulative total; the author's normalized alias denominator proof supplies it for any admitted history, ordinary or hard2 separately. At harmonic p=0 native actualA0PrincipalAtZero=L^-1 I, actualNonprincipalHarmonicZero=0 and actual K,K'=0.

## 3. Actual stationarity, physical transfer and finite full joint tangent
For any c, q'^*ζ=0, so q_l^* F_l^* ζ=b_l^* q'^*ζ=0. Using KG identity and K_l q_l=0,
  K_l A_l = L^-4 F_l^* K'.
Summing actual physical coarse linear map on amplitudes,
  Σ_l F_l A_l c = (G'−κ^-1 I)K'c + q'(Σ_l b_l E_l)λ(c)
                 = c−q'λ(c)−κ^-1 K'c+q'λ(c)
                 = c−κ^-1 K'c.
Thus Σ_l F_l A_l=I−κ^-1K' as an exact operator identity. Also d0'^*K'=q'^*K'=0. Identities valid through harmonic by actual regular values and then analytic local seam continuation, on periodic finite grid by true alias reindex and normalized counting.

The fine physical Fourier norm is L⁴Σ_l |a_l|² relative to coarse norm because true fine cell has L⁴ residues. Thus physical adjoint of Q1 is the alias column L^-4 F_l^*, and actual first equation is K A0=Q1^* K', not an extra L⁴ factor in A_l. Actual centered joint P2 at χ=0 has derivative K A0c−κ Q1^*(c−Q1 A0c)=0 and coarse frame derivative κd0'^*(c−Q1 A0c)=d0'^*K'c=0. So v_B=(A0B,0) is stationary in the **full** actual joint tangent, including harmonic and gauge components. Combined with exact true fine gauge mixed coefficient of centered physical P3, this supplies the stationary condition for cubic-force Ward; no arbitrary Ward projection or selected-window precision. Native remaining actual matrix cochain entries, regular-meromorphic scalar rebind and finite physical Fourier operator reading (not mere flat matrix diagonalization) explicitly separate. No full uniform coercivity from finite solve.
