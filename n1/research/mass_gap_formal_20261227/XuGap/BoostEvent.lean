import XuGap.PhysicalSpectrum

/-!
# Exact preimage of the boosted timelike cutoff

Rescaling changes both the temporal and spatial coordinates before
applying the boost. In particular the null part stays excluded.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}

theorem interior_iff (k : Momentum) (E : ℝ) :
    k ∈ timelikeCut E ↔ 0 ≤ k 0 ∧ k 0 ≤ E ∧ ‖(splitPosition k).2‖^2 < (k 0)^2 := by
  rw [spatial_sq]
  rfl

theorem interior_rescale (p : FourMomentum) (e : GapScale) (E : ℝ) :
    jointVector (rescaledMomentum e p) ∈ timelikeCut E ↔
    jointVector p ∈ timelikeCut (E*e) := by
  rw [interior_iff,interior_iff,split_joint,split_joint]
  change (0 ≤ p.1 / (e:ℝ) ∧ p.1/(e:ℝ) ≤ E ∧ ‖(e:ℝ)⁻¹ • p.2‖^2 < (p.1/(e:ℝ))^2) ↔
    0 ≤ p.1 ∧ p.1 ≤ E*e ∧ ‖p.2‖^2 < p.1^2
  have he := e.property.1
  rw [le_div_iff₀ he,zero_mul,div_le_iff₀ he,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr he).le,div_eq_inv_mul,mul_pow,mul_pow,mul_lt_mul_iff_of_pos_left (by positivity)]

theorem forward_scale (p : Momentum) (a E : ℝ) :
    forwardBoost E (a • p) = a • forwardBoost E p := by
  apply Prod.ext
  · change boostTime _ _ = a * boostTime _ _
    simp only [boostTime,PiLp.smul_apply,smul_eq_mul]
    ring
  · change boostSpace _ _ = a • boostSpace _ _
    ext i
    fin_cases i
    · rfl
    · rfl
    change ((a*p 0+a*p 3)/E-E*(a*p 0-a*p 3))/2 =
      a * (((p 0+p 3)/E-E*(p 0-p 3))/2)
    ring

theorem rescale_eq (p : FourMomentum) (e : GapScale) :
    rescaledMomentum e p = (e:ℝ)⁻¹ • p := by
  apply Prod.ext
  · exact div_eq_inv_mul _ _
  · rfl

variable (B : AdaptedBoost A E)

theorem AdaptedBoost.exact_event (he : 0 < E) (e : GapScale) (p : FourMomentum) :
    rescaledMomentum e (A.momentum B.g p) ∈ boostedInterior E ↔
    jointVector p ∈ timelikeCut (E*e) := by
  let k := jointVector (rescaledMomentum e p)
  have hx : rescaledMomentum e (A.momentum B.g p) = forwardBoost E (B.axes k) := by
    have h := B.map (jointVector p)
    rw [split_joint] at h
    simp only [k,rescale_eq,map_smul,forward_scale,h]
  have hy : B.axes k ∈ timelikeCut E ↔ k ∈ timelikeCut E := by
    rw [interior_iff,interior_iff,B.time,B.spatial]
  rw [hx,← interior_rescale p e,← hy]
  constructor
  · rintro ⟨l,hl,h⟩
    have ho := congrArg (backwardBoost E) h
    rw [backward_forward he,backward_forward he] at ho
    rwa [← ho]
  exact fun h => ⟨_,h,rfl⟩

#print axioms XuGap.interior_iff
#print axioms XuGap.interior_rescale
#print axioms XuGap.forward_scale
#print axioms XuGap.rescale_eq
#print axioms XuGap.AdaptedBoost.exact_event

end XuGap
