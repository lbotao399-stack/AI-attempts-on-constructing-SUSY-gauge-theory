# Native centered Fock bound cut from 128 to 104 nats

Original N6 beta8 AP zero bare mass, same S1=∫v_W F00, exact common normalization. The earlier scalar true lower log C6>108 blocked the 128-nat envelope. Here the conservative all-field Fock upper becomes 104, leaving new sufficient scalar log C6<120.501326048. Actual C6 still has no such upper; this reopens an interval, does not establish endpoint pressure or G1.

## Native covariant trace bound of genuine Q

Set H_s=Σ(T_j+T_j†), M=(4−H_s/2)^−1, P the real-gauge complex skew Wilson pair, L=M^1/2 P M^1/2, Z=(1+L†L)^−1 L†, Q=M^1/2 Z M^1/2. Native 1/7≤M≤1. As proved from actual derivative geometry, ||L||²≤3/2. Let r_k(x) be the original free N6 matrix element of M^k at displacement x; positive Neumann coefficients compare covariant diagonal trace ≤1296 r_k(0).

Real orthogonal eigenbasis of real spin-scalar M preserves P skew, i.e. |P_ij|=|P_ji|. AM–GM of eigenweights gives
   Tr L†L=Σ m_i m_j |P_ij|² ≤ Tr M² P P†.
In this last trace all different spatial-spin directions cancel exactly because Tr spin σ_iσ_j=2δ_ij and M is spin scalar. Thus it is (1/4)Σ_j Tr M² (2−T_j²−T_j†²). The closed covariant paths in Tr(M² T_j^±2) have positive non-coupling coefficients and each adjoint SU2 transporter trace≥−1, rather than the trivial absolute bound3. Dividing by 1296 it follows both signs each ≥−r_2(2 e_j)/3. Hence per-mode Tr L†L/q ≤ b=(3/2)r_2(0)+(1/2)r_2(2e)≈.1444080562. Function x/(1+x)^2 concave on [0,1.5] (second derivative (2x−4)/(1+x)^4) and increasing on [0,1]. Therefore Tr ZZ†/q=Tr Z†Z/q ≤ u=b/(1+b)^2≈.1102629505, with both operators ≤I/4. Keep actual u trace instead of pretending all singular values attain 1/2.

In M eigenbasis another AM–GM gives ||Q||²_F≤(Tr M² ZZ†+Tr M² Z†Z)/2. For either R=ZZ† or Z†Z, threshold τ=1/16 gives
  Tr M² R ≤ (1/4) Tr (M²−τ)_+ + τTr R.
The actual N6 bipartite H_s spectrum is symmetric; Tr H_s²=6q by six distinct neighbor hops and exact backtracking, not random field. Thus
  Tr(τ−M²)_+/q = (1/2) E[τ−(4+|h|/2)^−2]
                  ≤ (1/2)[τ−(4/21)^2].
Indeed bracket is increasing concave in |h|/2, whose mean ≤sqrt(3/2)<5/4. The checker combines these with r_2(0) to prove ||Q||²_F≤23.1714227739... (exact rational), vs previous ~30.244 crude. This uses no spatial integration or homogeneous gauge approximation.

## AP diagonal-resolvent factor lowers fourth remainder

Reuse exact native Nambu AP determinant product from prior f8398ff5b packet. H^-1=[[Y,Q],[Q†,−W]], 0<Y,W≤M (both from true block Schur positive factors). Each λ⁶=−1 then has
  det(I−H^-1 D_λ) = det(I−λY)det(I−λ^-1 W)det(I+R_W Q† R_Y Q),
where D_λ=diag(λ,−λ^-1), R_Y=(I−λY)^−1, R_W=(I−λ^-1W)^−1. The exact product of all diagonal factors gives kinetic log ≤Tr M^6 for half AP logdet; no loose Tr M^4 charged here.

For remaining determinant take cyclic similarity with R_W^1/2, use log|det(I+C)|≤||C||_1 (via exterior traces and singular values), then Schatten Hölder. In mixed eigenbasis for positive Y,W this gives per λ ≤Σ_ij |Q_ij|² |r_λ(y_i)| |r_λ(w_j)|. Both resolvent phases drop only inside Frobenius norms, not from the actual determinant identity. AM–GM and exact six-root averaging give
  (1/6)Σ_{λ⁶=−1}|1−λ t|^-2 = (1+t²+t⁴)/(1+t⁶) ≤1+(5/4)t²
for t∈[0,1], including endpoint limit. Last bound follows from 1+x−x²≤5/4 with x=t². Thus half AP pair log is ≤3||Q||²_F+(15/8)(||YQ||²_F+||QW||²_F). For either product, Q=M^1/2 Z M^1/2 with ||Z||≤1/2; use Schatten Hölder with exponents 4 for Y/W and 8 for both M^1/2, Loewner eigen bound Y/W≤M, yielding squared ≤(1/4)Tr M^4. Therefore true fieldwise
  log Tr_F(F/F00)^6 ≤3||Q||²_F+(15/16)Tr M^4+Tr M^6 <104.
Exact N6 return cosine table yields stronger rational display 103.7346111471. All comparison numbers checked without floating tolerance.

## What is and is not closed

True K0 AP compressed physical pressure uses π1=v_WF00/S1: Schatten convexity immediately preserves this all-field bound after full Haar and onsite singlet compression, so log Z_total(K0,P1)/S1^6<104. Also the same original holonomy six-slice Hölder gives Z_AP(K8)/S1^6≤exp(104) C6, for actual normalized scalar C6, not a replacement field. Sufficient heat or scalar budget is now 224.501326−104=120.501326 nats. Known lower C6>108 no longer excludes the method, but NO upper ≤120.501 obtained. A future successful bound can also exploit correlations in native Fock and gauge contributions rather than multiplying worst-case. No chain, GPU or publishing.

Replay python -B -W error check.py (exact Fraction free returns and inequalities).
