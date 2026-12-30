# Actual clipped dimension-three composite: Fejér polynomial local split and soft determinant absorption

Signed /root/d01_low. Research-only proof receiver for B7 fc603b77 undivided clipped composite and exact #1787 PowerProfile. Actual original admitted Wilson overlap charge-skew A=C D_m (constant unitary charge C, actual overlap fixed collar), actual dimension3 true site composite coefficients B_i and ordinary prescribed scalar d_i of source37. The pointwise argument applies at massless A including kernel. Uniform actual selected row coefficient bound ||B_i^loc||<=La, fixed L, and actual source supports of uniformly bounded physical volume and pairwise physical separation >=d0>0 are explicit hypotheses (if a given UnitWord provides only a positive word-dependent margin, resulting constants depend on that margin until a common d0 is supplied). No changed physical measure or inverse of singular A. This pays the intercell HS exponential in fc603b and the spectral residual part of the local trace by ONE further fixed clip enlargement. Same-chirality massless scalar refinement below. No score.

## 1. Explicit polynomial inverse approximation on original microscopic A

Use actual unitary skew Takagi A=U diag(σ_j J_2) U^T as fc603b, actual clipped inverse K_a=A_a^-1, 0<a<1. For physical m∈[0,1] actual half-overlap ||A||<=1. Choose integer p>=1 fixed later, n=floor(κ/a)>=2 with κ small fixed for separation. For h∈[0,1], put θ∈[0,π] with h=sin²(θ/2) and define
 F_n(h)=[sin(nθ/2)/(n sin(θ/2))]²,  F_n(0)=1,
 R_n(h)=F_n(h)^p,   P_n(h)=(1-R_n(h))/h (polynomial extension at0).
The exact Fejér identity F_n=1/n+(2/n²)Σ_{k=1}^{n-1}(n-k)T_k(1-2h) shows degree n-1 and nonnegative Chebyshev coefficients totaling1. Elementary |sin nα|<=n|sinα| gives 0<=F_n<=min(1,1/(n²h)). Also 1-cos(kθ)<=k²(1-cosθ)=2k²h, so 1-F_n<=C n²h and 1-R_n<=p(1-F_n). Thus
 0<=R_n(h)<=min(1,(n²h)^-p),   0<=P_n(h)<=C_p n².
P_n is an ordinary polynomial of degree at most p(n-1)-1, since R_n(0)=1. No inverse at h=0.

Define actual algebraic local approximation
 K_poly=A† P_n(AA†).
In the same skew Takagi basis, it has inverse-oriented singular coefficients σ_j P_n(σ_j²) and zero on σ_j=0. For σ>=a, true K_a coefficient1/σ, so their difference magnitude R_n(σ²)/σ. For σ<a, true K_a coefficient1/a even at zero in its chosen paired frame, while a σ P_n<=C_p a²n²<=C. Consequently pointwise
 a||K_a-K_poly||_1 <= C_{p,κ} Σ_j min(1,(a/σ_j)^(2p+1)),
 a²||K_a-K_poly||_HS² <= C_{p,κ} Σ_j min(1,(a/σ_j)^(4p+2)).   (1)
Sum over true skew pairs; factor2 absorbed, zero singular counts1. K_poly uses actual A, not proof matrix or newly chosen flat phase. Bounds uniform over the kernel clip orientation. Norm estimates require no actual rank, no physical inverse or vacuum denominator.

## 2. Actual weighted locality gives deterministic negligible cross-cell polynomial

Actual original Wilson sign contour gives exponential weighted row/column operator bound for A and A† at fixed microscopic rate α>0 (same actual collar; any physical m in allowed interval). Products AA† have uniform weighted bound. For ANY distance weight on native torus with Lipschitz constant α (periodic distance) the conjugated H=AA† has bounded operator norm C_α. Chebyshev recurrence yields a uniform exponential coefficient/operator bound ||T_k(1-2H_weight)||<=C_0^k. More explicitly the polynomial coefficient sum of T_k(1-2h), with variable h evaluated with absolute weight max(1,C_α), is <=C_0^k by recurrence; subtracting constant1 and dividing by h only removes the zero constant coefficient, at fixed C_α cost. Because T_i T_j=(T_{i+j}+T_{|i-j|})/2, R_n has nonnegative Chebyshev coefficients totaling1 and degree <=p(n-1). Thus ||P_n(H_weight)||<=C_1^(pn), and the same weighted norm bound exp(C p n) for K_poly, with constants independent of volume n_N and true gauge field. This argument does not assume A finite-range; actual fixed exponential contour moments suffice.

Choose κ>0 so C p κ<α d0/2. If x belongs to one physical cell support S_i and y to another S_j, true native distance >=d0/a. Center weight at x and use row l² bound of the weighted operator:
 Σ_{y: d(x,y)>=d0/a} ||(K_poly)_{xy}||²
   <= C exp(2Cpn-2α d0/a) <= C e^-c/a.
Here fixed spin-color block constants and actual torus metric, no union over all distant cells. Summation over actual disjoint cell microscopic slots, count <=C V a^-4 for V physical cells of bounded fixed physical support volume, gives
 a² Σ_{i≠j} ||(K_poly)_{S_i,S_j}||_HS² <= C V a^-2 e^-c/a <= C V.             (2)
No assumption conditional low modes are localized. No volume² factor; row sum over all distant y already taken. Supports may overlap with proof low spectral vectors, irrelevant; physical cells themselves disjoint and positively separated by actual unit-word requirement.

Let E=K_a-K_poly. Since disjoint cell blocks, sum over their offdiagonal restriction <=||E||_HS². Thus true B7 clipped cross term satisfies
 a² Σ_{i≠j} ||(K_a)_{S_i,S_j}||_HS²
    <= C V + C Σ_j min(1,(a/σ_j)^(4p+2)).                  (3)
Further local trace residual: for arbitrary disjoint actual B_i with ||B_i||<=La, choose phase at each block aligning its trace; direct-sum operator norm still <=La. Trace duality then gives
 Σ_i |Tr(E B_i)| <= La ||E||_1
    <= C Σ_j min(1,(a/σ_j)^(2p+1)).                       (4)
This is an actual pointwise deterministic spectral receiver for the absolute local residual traces, not subtraction of separately averaged means. It avoids a sqrt(number microscopic sites) loss.

## 3. Absorb both spectral costs into one higher soft clip

Let s=p0>=1 be the original #1787 soft PowerProfile exponent and rho_b=det((A†A)^s+b^(2s)I)^(1/(4s)). For b'>b and any singular coordinate σ,
 (1/(4s))log[(σ^(2s)+b'^(2s))/(σ^(2s)+b^(2s))]
   >= (log(b'/b)/4) min(1,(b/σ)^(2s)).
Indeed x=b^(2s)/(σ^(2s)+b^(2s)) >= min(1,(b/σ)^(2s))/2, and concavity of log(1+C x) lies above its chord x log(1+C). Repeated Takagi pairs only improve constants if sum over pairs. Choose p>=s. Then both spectral costs in (3),(4) bounded by fixed coefficient times Σ min(1,(a/σ)^(2s)). B7 fc603b has already a fixed clip enlargement b=a exp(c(r,L)) absorbing its explicit low labelled combinatorial factor in |Pf A_a|. Enlarge this SAME clip once more by a fixed multiplier b'/b large enough to absorb (3),(4), using b>=a. This is an actual deterministic bound by rho_b' times exp(CV) (with true r,L,p,κ,d0 fixed); no independent determinant divided away or replacement of bare physical sea.

Substitute into fc603b(B). Resulting undivided true original composite word numerator satisfies
 |N(U)| <= rho_b'(U) r^-V exp(C V)
              exp( r Σ_i |(1/2)Tr(K_poly B_i)-d_i| ).        (5)
No cross-cell HS exponential remains to be assumed. If original actual PowerProfile holds at this enlarged fixed multiple b' of a with original bound Z_b'<=exp(C'V)Z0, the only remaining analytical input for the general dimension3 bilinear receiver is the local polynomial trace exponential under that SAME one clipped measure (or an actual deterministic bound). Uniform fixed L is an essential extra quantitative premise (source37 itself only gives selected ||Z||<=Cε a^-ε); if L_N grows, threshold/envelope constants may grow and cannot be hidden in PowerProfile at fixed clip. Likewise if physical separations shrink, constants depend on d0. No claim higher-degree fields or arbitrary filled word. Same original actual d_i including prescribed contact/mean, not automatically its configuration-wise bound.

## 4. Massless same-chirality scalar selected class

At actual m=0, A=C D and J=C^-1 is unitary charge. Exact GW D+D†=2H with H=D†D=DD† and ΓDΓ=D†. Raw K_poly=D† P_n(H) J decomposes
 K_poly=J + (D†-H) P_n(H) J - R_n(H) J.
Replace K_poly in (5) by L_poly=J+(D†-H)P_n(H)J. The added R_n(H)J term is supported in spectrum with singular coeff R_n(σ²); its a-times trace norm and a²-times HS² satisfy the same clip absorption bounds with powers2p,4p, since a<=1. It is also polynomial local of same degree bound if needed. On actual held field, D†-H is Γ-odd and H commutes Γ, J intertwines Γ transpose correctly. Hence centered L_poly-J is exactly charge exchanging. For actual same-chirality skew bilinear B_i (or sum of the two same-chirality signs; charge2 modulo4), Tr[(L_poly-J)B_i]=0 POINTWISE. No signed average or global index assumption. Unit term Tr(JB_i)/2 is precisely the raw unit contact with original Berezin sign convention. If actual original scalar prescription d_i equals this contact (same-charge centered scalar subtraction force zero by exact residual Z4, or exact center using same original massless mean=0), then local trace in (5) vanishes identically for this class. Verify actual source37 scalar dictionary sign and that actual selected coefficient preserves charge2 under its numerical matrices; no assumption all six spin components are same chirality.

For this literal same-charge dimension3 filled word with true uniform L, d0 and correct contact, the pointwise bound becomes
                  |N(U)| <= rho_b'(U) exp(C'' V).
Thus conditional solely on original actual PowerProfile at that fixed enlarged clipping threshold, integration in original gauge measure and division by true Z0 bounds these separated massless chiral scalar words, including singular topological sectors, with no additional local trace or intercell HS exponential hypothesis. Opposite-chirality dimension3 components (axial vector etc.), actual general prescribed scalar/mean if not contact, uniform selected coefficient bound, other weight4/5 mixed fields and full U04 remain unpaid. No U04 grade.
