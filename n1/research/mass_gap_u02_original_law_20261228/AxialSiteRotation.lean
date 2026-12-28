import XuGap.AxialReadout

/-!
# Site-dependent onsite axial tests on the literal finite lattice

The test multiplies the output of the doubled generator. This order
is what makes the source variation strictly local in the tested row.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {n : ℕ}

def siteMultiplier (f : Site n → ℂ) : Op n := diagonal (fun a => f a.1)

theorem siteMultiplier_apply (B : Matrix (Fin k) (Slot n) ℂ) (f : Site n → ℂ)
    (i : Fin k) (a : Slot n) : (B * siteMultiplier f) i a = B i a * f a.1 := by
  rw [siteMultiplier,mul_diagonal]

theorem jointRows_site (B : Matrix (Fin k) (Slot n) ℂ) (f : Site n → ℂ) :
    jointRows B B * jointForm (siteMultiplier f) (siteMultiplier f) =
      jointRows (B * siteMultiplier f) (B * siteMultiplier f) := by
  ext i a
  change (jointRows B B i ᵥ* jointForm (siteMultiplier f) (siteMultiplier f)) a = _
  have hl : jointRows B B i ∘ Sum.inl = B i := rfl
  have hr : jointRows B B i ∘ Sum.inr = B i := rfl
  rw [jointForm,vecMul_fromBlocks,hl,hr,vecMul_zero,add_zero,zero_add]
  rfl

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

def axialLocal (f : Site r.geometry.n → ℂ) : CBlock (r.slots ⊕ r.slots) :=
  jointForm (siteMultiplier f) (siteMultiplier f) * jointAxial r U

def axialDensity (x : Site r.geometry.n) : ℂ :=
  ∑ i : Fin 4 × Fin 3, originalAxial r U (x,i) (x,i)

theorem axialLocal_trace (f : Site r.geometry.n → ℂ) :
    (axialLocal r U f).trace = ∑ x, f x * axialDensity r U x := by
  rw [axialLocal,jointForm,jointAxial,fromBlocks_multiply]
  simp only [zero_mul,mul_zero,add_zero,trace,diag_apply,Fintype.sum_sum_type,
    fromBlocks_apply₁₁,fromBlocks_apply₂₂,zero_apply,Finset.sum_const_zero]
  rw [Fintype.sum_prod_type]
  simp only [siteMultiplier,diagonal_mul,axialDensity,Finset.mul_sum]

theorem axialDensity_total (h : originalActive r U) :
    (∑ x, axialDensity r U x) = (originalIndex r U : ℂ) := by
  conv_rhs => rw [← originalAxial_trace h,trace,Fintype.sum_prod_type]
  rfl

theorem axialLocal_global : axialLocal r U (fun _ => 1) = jointAxial r U := by
  have he : siteMultiplier (n := r.geometry.n) (fun _ => 1) = 1 := by
    simp [siteMultiplier]
  have hf : jointForm (1:Op r.geometry.n) 1 = 1 := by
    ext i j
    cases i <;> cases j <;> simp [jointForm,Matrix.one_apply]
  rw [axialLocal,he,hf,one_mul]

theorem axialLocal_action (B : Matrix (Fin k) r.slots ℂ) (f : Site r.geometry.n → ℂ) (i : Fin k) :
    (jointRows B B * axialLocal r U f) i =
    jointRows (B * siteMultiplier f * (chir (n := r.geometry.n))) (B * siteMultiplier f * (chir (n := r.geometry.n))) i := by
  rw [axialLocal,← Matrix.mul_assoc,jointRows_site,jointAxial_rows]

theorem axialLocal_off (B : Matrix (Fin k) r.slots ℂ) (f : Site r.geometry.n → ℂ)
    (i : Fin k) (hi : ∀ a, B i a ≠ 0 → f a.1 = 0) :
    (B * siteMultiplier f * (chir (n := r.geometry.n))) i = (0 : r.slots → ℂ) := by
  have he : (B * siteMultiplier f) i = 0 := by
    funext a
    rw [siteMultiplier_apply,Pi.zero_apply]
    by_cases h : B i a = 0
    · rw [h,zero_mul]
    rw [hi a h,mul_zero]
  change (B * siteMultiplier f) i ᵥ* (chir (n := r.geometry.n)) = 0
  rw [he,zero_vecMul]

end XuGap

#print axioms XuGap.siteMultiplier_apply
#print axioms XuGap.jointRows_site
#print axioms XuGap.axialLocal_trace
#print axioms XuGap.axialDensity_total
#print axioms XuGap.axialLocal_global
#print axioms XuGap.axialLocal_action
#print axioms XuGap.axialLocal_off
