import XuGap.ActualProductWardLocality
import XuGap.ActualOriginalPositiveColumn
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H}

theorem actualCenteredSquare_symmetric (F G : Module.End ℂ D)
    (hFG : ∀ u v:D,⟪(F u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ) (c : ℝ) :
    (F*G-(↑c:ℂ) • 1).IsSymmetric := by
  intro u v
  change ⟪((F (G u)-(↑c:ℂ) • u:D):H),(v:H)⟫_ℂ=⟪(u:H),((F (G v)-(↑c:ℂ) • v:D):H)⟫_ℂ
  simp only [Submodule.coe_sub,Submodule.coe_smul,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]
  have h := congrArg (starRingEnd ℂ) (hFG (G v) u)
  rw [inner_conj_symm,inner_conj_symm] at h
  rw [hFG (G u) v,h]

theorem actualScaledOddDiff_centeredProduct (Q F G : Module.End ℂ D)
    (par : Bool) (r c : ℂ) :
    r • oddDiff Q (F*G-c • 1)=
      (r • gradedDiff Q F par)*G+(if par then -1 else 1:ℂ) • (F*(r • gradedDiff Q G par)) := by
  have he : oddDiff Q (F*G-c • 1)=oddDiff Q (F*G) := by
    unfold oddDiff
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    abel
  rw [he,actualOddDiff_product Q F G par,smul_add,smul_mul_assoc,mul_smul_comm]
  rw [smul_comm r (if par then -1 else 1:ℂ)]

variable (S : JointSpectrum H) (e r : ℕ→ℝ)
variable (F G : ℕ→Module.End ℂ S.resolution.smooth)
variable (Q : Module.End ℂ S.resolution.smooth) (par : Bool) (c : ℕ→ℝ)

theorem actualOriginalVariation_bound_fromProducts (m : ℕ) (C₁ C₂ : ℝ) (h₁ : 0≤C₁) (h₂ : 0≤C₂)
    (hF : ∀ i v,‖originalUncutColumn S e (fun i=>
      ((↑(Real.sqrt (r i)):ℂ) • gradedDiff Q (F i) par)*G i) m i v‖≤C₁*‖v‖)
    (hG : ∀ i v,‖originalUncutColumn S e (fun i=>
      F i*((↑(Real.sqrt (r i)):ℂ) • gradedDiff Q (G i) par)) m i v‖≤C₂*‖v‖) :
    ∃ K:ℝ,0≤K ∧ ∀ i (v:H),‖originalUncutColumn S e (fun i=>
      (↑(Real.sqrt (r i)):ℂ) • oddDiff Q (F i*G i-(↑(c i):ℂ) • 1)) m i v‖≤K*‖v‖ := by
  refine ⟨C₁+C₂,by positivity,fun i v=>?_⟩
  change ‖(((↑(Real.sqrt (r i)):ℂ) • oddDiff Q (F i*G i-(↑(c i):ℂ) • 1))
    (originalSmoothCut S (e i*m) v):H)‖≤_
  rw [actualScaledOddDiff_centeredProduct]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have hphase : ‖(if par then -1 else 1:ℂ)‖=1 := by cases par <;> simp
  rw [hphase,one_mul,add_mul]
  exact add_le_add (hF i v) (hG i v)

#print axioms XuGap.ActualUltraPreHilbert.actualCenteredSquare_symmetric
#print axioms XuGap.ActualUltraPreHilbert.actualScaledOddDiff_centeredProduct
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalVariation_bound_fromProducts
end ActualUltraPreHilbert
end XuGap