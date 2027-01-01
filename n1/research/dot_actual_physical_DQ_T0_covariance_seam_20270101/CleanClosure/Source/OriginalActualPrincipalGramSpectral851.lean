import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual principal-window Gram coercivity and spectral contraction.
The underlying selected Gram floor is the original physical local gap.
Every actual selected window compresses this SAME full Gram, retaining
crossing-row contributions; a new window-specific gap is not assumed. -/
namespace XuGap.ActualPrincipalGramSpectral851
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {I J:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def actualWindow (A:Matrix I I ℝ)(e:J↪I):Matrix J J ℝ:=A.submatrix e e

omit [Fintype I] [Fintype J] in
theorem actualPrincipalBounds (A:Matrix I I ℝ)(e:J↪I)(m M:ℝ)
    (hl:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hu:(M•(1:Matrix I I ℝ)-A).PosSemidef):
    (actualWindow A e-m•(1:Matrix J J ℝ)).PosSemidef ∧
    (M•(1:Matrix J J ℝ)-actualWindow A e).PosSemidef:=by
  have h1:((A-m•(1:Matrix I I ℝ)).submatrix e e)=actualWindow A e-m•(1:Matrix J J ℝ):=by
    change actualWindow A e - m • ((1:Matrix I I ℝ).submatrix e e) = _
    rw [Matrix.submatrix_one e e.injective]
  have h2:((M•(1:Matrix I I ℝ)-A).submatrix e e)=M•(1:Matrix J J ℝ)-actualWindow A e:=by
    change M • ((1:Matrix I I ℝ).submatrix e e) - actualWindow A e = _
    rw [Matrix.submatrix_one e e.injective]
  exact ⟨h1 ▸ hl.submatrix e,h2 ▸ hu.submatrix e⟩

theorem actualPositiveMatrixNorm (T:Matrix I I ℝ)(q:ℝ)(hq:0≤q)
    (hT:T.PosSemidef)(hU:(q•(1:Matrix I I ℝ)-T).PosSemidef):‖T‖≤q:=by
  classical
  have hE:∀ i:I,hT.1.eigenvalues i≤q:=by
    intro i
    let v:=hT.1.eigenvectorBasis i
    have hv:star (⇑v) ⬝ᵥ (⇑v)=1:=by
      rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct]
      simp [inner_self_eq_norm_sq_to_K,v,hT.1.eigenvectorBasis.orthonormal.1 i]
    have hk:=hU.dotProduct_mulVec_nonneg (⇑v)
    have hTv:T *ᵥ ⇑v=(hT.1.eigenvalues i)•⇑v:=hT.1.mulVec_eigenvectorBasis i
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hTv,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,hv] at hk
    simp only [smul_eq_mul,mul_one] at hk
    linarith
  calc
    ‖T‖=‖diagonal hT.1.eigenvalues‖:=by
      conv_lhs => rw [hT.1.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply,←Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul,RCLike.ofReal_real_eq_id,Function.id_comp]
    _=‖hT.1.eigenvalues‖:=Matrix.l2_opNorm_diagonal _
    _≤q:=(pi_norm_le_iff_of_nonneg hq).mpr (fun i=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hT.eigenvalues_nonneg i)]
      exact hE i)

def actualResolventDefect (A:Matrix I I ℝ)(M u:ℝ):Matrix I I ℝ:=
   (M+u)⁻¹ • (M•(1:Matrix I I ℝ)-A)

theorem actualResolventPowerContraction [Nonempty I] (A:Matrix I I ℝ)(m M u:ℝ)
    (hm:0<m)(hM:m<M)(hu:0≤u)
    (hL:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hU:(M•(1:Matrix I I ℝ)-A).PosSemidef)
    (n:ℕ):‖actualResolventDefect A M u ^ n‖≤((M-m)/M)^n:=by
  have hMp:0<M:=hm.trans hM
  have hc:0<M+u:=by linarith
  have hT:(actualResolventDefect A M u).PosSemidef:=hU.smul (inv_nonneg.mpr hc.le)
  have hUpper:(((M-m)/(M+u))•(1:Matrix I I ℝ)-actualResolventDefect A M u).PosSemidef:=by
    convert hL.smul (inv_nonneg.mpr hc.le) using 1
    ext i j
    simp only [actualResolventDefect,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hcap:‖actualResolventDefect A M u‖≤(M-m)/(M+u):=
     actualPositiveMatrixNorm _ _ (div_nonneg (by linarith) hc.le) hT hUpper
  have hle:(M-m)/(M+u)≤(M-m)/M:=div_le_div_of_nonneg_left (by linarith) hMp (by linarith)
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hcap.trans hle) _)

omit [Fintype I] in
theorem actualPrincipalSpectralPowers [Nonempty J] (A:Matrix I I ℝ)(e:J↪I)(m M u:ℝ)
    (hm:0<m)(hM:m<M)(hu:0≤u)
    (hL:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hU:(M•(1:Matrix I I ℝ)-A).PosSemidef)(n:ℕ):
    ‖actualResolventDefect (actualWindow A e) M u ^ n‖≤((M-m)/M)^n:=by
  have h:=actualPrincipalBounds A e m M hL hU
  exact actualResolventPowerContraction _ m M u hm hM hu h.1 h.2 n

end
end XuGap.ActualPrincipalGramSpectral851
#print axioms XuGap.ActualPrincipalGramSpectral851.actualPrincipalBounds
#print axioms XuGap.ActualPrincipalGramSpectral851.actualPositiveMatrixNorm
#print axioms XuGap.ActualPrincipalGramSpectral851.actualResolventPowerContraction
#print axioms XuGap.ActualPrincipalGramSpectral851.actualPrincipalSpectralPowers
