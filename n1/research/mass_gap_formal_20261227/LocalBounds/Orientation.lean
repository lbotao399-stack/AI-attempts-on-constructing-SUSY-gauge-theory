import LocalBounds.Joint

/-!
# Axial orientation in Appendices D.1 and E.1

Hook uses one oriented epsilon tensor. For the same raised axial current,
D1's orientation multiplies the improvement once more. Below the current
is rescaled when passing through the earlier arbitrary-current API.
-/
noncomputable section
namespace XuGap
open Hook Compose

set_option maxHeartbeats 500000

variable {E : Type*} [Ring E] [Algebra ℝ E]
  {T : I → I → Read E} {J : I → Read E} {π : I → E}

def Compose.improvement (o : Bool) (κ : ℝ) := D1.sign o * D1.coeff o κ

theorem Compose.improvement_eq (o : Bool) (κ : ℝ) :
    improvement o κ = -3 / (4 * κ) := by
  cases o <;> simp [improvement,D1.coeff,D1.sign]
  ring

theorem Compose.axial_scale (a c : ℝ) (f : Tensor) :
    field T (fun i => a • J i) c f = field T J (a*c) f := by
  have duality (i j : I) (g : S) : dual (fun k => a • J k) i j g = a • dual J i j g := by
    simp only [dual,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.smul_apply,smul_neg,Finset.smul_sum,smul_comm a]
  simp only [field,duality,← Finset.smul_sum,smul_smul,mul_comm c a]

theorem Compose.ordinary_scale {A : E} {r : ℝ} (a : ℝ) (h : ordinary T J π A r) :
    ordinary T (fun i => a • J i) π A r := by
  obtain ⟨hr,ρ,hρ,ht,hj,hp⟩ := h
  refine ⟨hr,ρ,hρ,ht,?_,hp⟩
  intro i f hf ha
  have z : bracket A (J i f) = 0 := hj i f hf ha
  rw [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,z,smul_zero]

theorem Compose.smears_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {tr : ℝ → Translations H} {P : ℝ → Op H} {D : Index → ℝ → Op H}
    {ex : ∀ d : ℝ, 0 < d → External E H} (o : Bool) (κ : ℝ)
    (h : smears tr P D ex T J (improvement o κ)) :
    smears tr P D ex T (fun i => D1.sign o • J i) (D1.coeff o κ) := by
  intro d hd b hdb Q hq f hf
  rw [axial_scale]
  exact h d hd b hdb Q hq f hf

#print axioms XuGap.Compose.improvement_eq
#print axioms XuGap.Compose.axial_scale
#print axioms XuGap.Compose.ordinary_scale
#print axioms XuGap.Compose.smears_scale
end XuGap
