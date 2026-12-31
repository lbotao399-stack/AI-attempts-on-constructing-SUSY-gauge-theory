# Actual weak discrete curvature commutator energy and improved Hodge error, December 31

Strengthens U13-actual-weak-covariant-shift-discrete-Hodge-commutator-Bianchi-receiver-dec31.md and independent B1 discrete Hodge note. Actual SU(2) adjoint shifts T_i on original physical raw links over torus, true principal plaquette F_ij, uniform ||F||∞≤η small; counting norms. This removes the crude η²||F||² error in the integrated cubic-curvature identity. Not yet actual nonlinear predictor global energy comparison.

## 1. Genuine curvature commutator controlled by true discrete derivative energy with small coefficient

Fix orientations ij,kl. Write G=F_ij, ψ=F_kl, C=[G,ψ] pointwise. Exact actual plaquette and shift relation
 [T_i,T_j]ψ=(e^{adG}−I)T_jT_i ψ.
This follows from U_ij(x)=U_i(x)U_j(x+i)U_i(x+j)^−1U_j(x)^−1, with both paths ending at x+i+j. Thus [T_i,T_j]=[d_i,d_j] for d_i=T_i−1. Let W=T_jT_iψ. Because ||G||∞≤η, analytic adjoint exponential and ||W−ψ||₂≤||d_iψ||₂+||d_jψ||₂ give
 ||[T_i,T_j]ψ−C||₂
 ≤ C_0 η ||C||₂ + C_0 η (||d_iψ||₂+||d_jψ||₂).
Indeed split (exp(adG)−1−adG)ψ (bounded by Cη||adG ψ||) and (exp(adG)−1)(W−ψ) (operator norm≤Cη).

Pair with C in actual counting L² and integrate by parts:
 <C,[T_i,T_j]ψ>=<d_i* C,d_jψ>−<d_j* C,d_iψ>.
Exact covariant bracket Leibniz, because T_i inverse is adjoint group automorphism,
 d_i*[G,ψ]=[d_i*G,T_i^-1ψ]+[G,d_i*ψ].
Hence ||d_i*C||₂≤C_1 η(||d_iG||₂+||d_iψ||₂), using unitarity and actual pointwise cap, and similarly j. Thus absolute pairing ≤C_2 η(||∇G||²+||∇ψ||²). Consequently
 ||C||²≤C_2η (||∇G||²+||∇ψ||²)+C_0η||C||²+C_0η||C||||∇ψ||.
For small fixed η, absorb middle and use Young last term ≤¼||C||²+Cη²||∇ψ||². Summing finitely many orientations gives
 Σ_{ij,kl} ||[F_ij,F_kl]||₂² ≤ C η ||∇_A F||₂².
No continuum Bianchi, inverse Laplacian, gauge choice, volume factor or global ||F|| term. This enforces true curvature integrability quantitatively.

## 2. Improved actual integrated Hodge curvature comparison

Prior exact Hodge identity:
 ||dF||²+||d*F||²=||∇F||²+Σ_ij <F,c_j†c_i[T_j,T_i^-1]F>.
Actual [T_j,T_i^-1]=(e^{adG'}−1)T_i^-1T_j with G'=T_i^-1 F_ij. Fix a component pairing X=F_jk, ψ=F_ik, F0=F_ij and W=T_i^-1T_jψ. Then
 (e^{adG'}−1)W−[F0,ψ]
 = (e^{adG'}−1−adG')W+[G'−F0,ψ]+[G',W−ψ].
For shift-G term, move the bracket by invariant inner product:
 |<X,[G'−F0,ψ]>|=|<[ψ,X],G'−F0>|
 ≤C√η ||∇F||² by §1 and ||G'−F0||≤||d_i F0||.
For shifted-argument term similarly,
 |<X,[G',W−ψ]>|≤||[G',X]||·||W−ψ||
 ≤C√η||∇F||²,
since [G',X]=[F0,X]+[G'−F0,X], second norm≤Cη||∇F||, and ||W−ψ||≤||d_iψ||+||d_jψ||.
For exponential remainder use exact integral
 e^{adG'}−1−adG'=∫_0^1 (1−t)(adG')² e^{t adG'} dt.
Move one adG' to external X using skew adjointness and e^{t adG'} unitary. Absolute pairing ≤(1/2)||[G',X]||·||[G',W]||. The latter bounded by C√η||∇F|| using [F0,ψ] plus shifted F and ψ error O(η)||∇F||. Hence remainder pairing ≤Cη||∇F||². Finite orientation sum retains order C√η.

The ad F0 pairing is exactly −2Σ_{x,i<j}<F_ij,K_ij>, K_ij=Σ_k[F_ik,F_kj], as in prior note. Therefore actual integrated identity with improved error:
 2Σ_{x,i<j}<F_ij,K_ij>
 =||∇_A F||²−||dF||²−||d*F||²+E,
 |E|≤C√η ||∇_A F||².
In particular 2Σ<F,K> ≤(1+C√η)||∇F||²−||d*F||² (dropping nonnegative ||dF||²).
The crude η||F||||∇F|| and η²||F||² terms are removed by actual curvature commutator energy, not summability of weak η.

## 3. Scope and remaining actual predictor issue

This is a true non-Abelian weak lattice integrated identity using literal raw link transport and all actual plaquettes, suitable for a globally summed cubic curvature defect. It does not yet prove that general actual nonlinear minimizing predictor's total energy cubic remainder equals exactly the affine coefficient times Σ<F,K>, nor that all non-affine/path/transport remainders are paid by true Q2 Jensen deficit or covariant gradient energy with a sufficiently small coefficient. Actual local affine counterexample shows orientation-local variance alone fails; cross-root sum is essential. Also true selected physical law/rough histories have failed patches and stochastic noise; none inferred here. No score. Parent and B1 notified for independent peer.