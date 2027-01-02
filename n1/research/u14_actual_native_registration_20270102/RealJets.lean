import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Exact real-coordinate coefficient transfer for the original
quaternionic matrix equality A J = J conjugate(A). The assertion is
on the full raw register, before spin averaging. -/
noncomputable section
open Filter Topology Matrix
open scoped Matrix
namespace U14NativeRealJets
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def jReal (J A : M) : Prop := A*J = J*A.map star

omit [DecidableEq I] in
theorem jReal_sub (J A B : M) (ha : jReal J A) (hb : jReal J B) :
    jReal J (A-B) := by
  unfold jReal at *
  have he : (A-B).map star = A.map star-B.map star := by
    ext i j
    exact star_sub _ _
  rw [sub_mul,he,mul_sub,ha,hb]

omit [DecidableEq I] in
theorem jReal_smul (J A : M) (r : ℝ) (h : jReal J A) : jReal J ((r:ℂ) • A) := by
  unfold jReal at *
  have he : (((r:ℂ) • A).map star) = (r:ℂ) • A.map star := by
    ext i j
    change star ((r:ℂ)*A i j)=(r:ℂ)*star (A i j)
    simp [star_mul, mul_comm]
  rw [smul_mul_assoc,he,mul_smul_comm,h]

omit [DecidableEq I] in
theorem jReal_closed (J : M) : IsClosed {A : M | jReal J A} := by
  unfold jReal
  apply isClosed_eq
  · fun_prop
  · have h : Continuous (fun A : M => A.map star) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact continuous_star.comp (continuous_apply j |>.comp (continuous_apply i))
    exact continuous_const.mul h

omit [DecidableEq I] in
theorem jReal_limit {α : Type*} (l : Filter α) [l.NeBot] (J : M)
    (F : α → M) (A : M) (ht : Tendsto F l (𝓝 A))
    (h : ∀ᶠ t in l, jReal J (F t)) : jReal J A :=
  (jReal_closed J).mem_of_tendsto ht h

omit [DecidableEq I] in
theorem real_first_second (J : M) (F : ℝ → M) (c₀ c₁ c₂ : M)
    (h₀ : jReal J c₀)
    (hF : ∀ᶠ t in 𝓝[≠] (0:ℝ), jReal J (F t))
    (h₁ : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ):ℂ) • (F t-c₀))
      (𝓝[≠] (0:ℝ)) (𝓝 c₁))
    (h₂ : Tendsto (fun t : ℝ => (((t^2)⁻¹ : ℝ):ℂ) • (F t-c₀-(t:ℂ) • c₁))
      (𝓝[≠] (0:ℝ)) (𝓝 c₂)) :
    jReal J c₀ ∧ jReal J c₁ ∧ jReal J c₂ := by
  have hc₁ : jReal J c₁ := by
    apply jReal_limit (𝓝[≠] (0:ℝ)) J _ _ h₁
    filter_upwards [hF] with t ht
    exact jReal_smul J _ t⁻¹ (jReal_sub J _ _ ht h₀)
  refine ⟨h₀,hc₁,?_⟩
  apply jReal_limit (𝓝[≠] (0:ℝ)) J _ _ h₂
  filter_upwards [hF] with t ht
  exact jReal_smul J _ (t^2)⁻¹
    (jReal_sub J _ _ (jReal_sub J _ _ ht h₀) (jReal_smul J _ t hc₁))

/-! Rectangular quaternionic intertwining in the literal full-space
compression, including the empty-slot row and its physical projection. -/
variable {K L : Type*} [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L]

def rectReal (J₁ : Matrix I I ℂ) (J₂ : Matrix K K ℂ)
    (A : Matrix I K ℂ) : Prop := A*J₂ = J₁*A.map star

omit [DecidableEq I] [DecidableEq K] [DecidableEq L] [Fintype I] [Fintype L] in
theorem star_map_mul (A : Matrix I K ℂ) (B : Matrix K L ℂ) :
    (A*B).map star = A.map star*B.map star := by
  ext i j
  simp [Matrix.mul_apply]

omit [DecidableEq I] [DecidableEq K] [DecidableEq L] in
theorem rect_mul (J₁ : Matrix I I ℂ) (J₂ : Matrix K K ℂ)
    (J₃ : Matrix L L ℂ) (A : Matrix I K ℂ) (B : Matrix K L ℂ)
    (ha : rectReal J₁ J₂ A) (hb : rectReal J₂ J₃ B) :
    rectReal J₁ J₃ (A*B) := by
  unfold rectReal at *
  rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc A J₂,ha,Matrix.mul_assoc,star_map_mul]

omit [DecidableEq I] [DecidableEq K] in
theorem rect_adjoint (J₁ : Matrix I I ℂ) (J₂ : Matrix K K ℂ)
    (A : Matrix I K ℂ) (h₁ : J₁ᵀ = -J₁) (h₂ : J₂ᵀ = -J₂)
    (ha : rectReal J₁ J₂ A) : rectReal J₂ J₁ Aᴴ := by
  unfold rectReal at *
  have hh := congrArg Matrix.transpose ha
  rw [Matrix.transpose_mul, Matrix.transpose_mul, h₁, h₂] at hh
  have hA : (A.map star)ᵀ = Aᴴ := rfl
  have hA' : (Aᴴ).map star = Aᵀ := by ext i j; exact star_star _
  rw [hA,Matrix.neg_mul,Matrix.mul_neg,neg_inj] at hh
  rw [hA']
  exact hh.symm

theorem jReal_inverse (J A B : M) (hA : jReal J A)
    (hAB : A*B=1) (hBA : B*A=1) : jReal J B := by
  unfold jReal at *
  have he : A.map star*B.map star=1 := by
    rw [←star_map_mul,hAB]
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  calc
    _ = B*J*(A.map star*B.map star) := by rw [he,mul_one]
    _ = B*(J*A.map star)*B.map star := by simp [Matrix.mul_assoc]
    _ = B*(A*J)*B.map star := by rw [hA]
    _ = (B*A)*J*B.map star := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hBA,one_mul]

omit [DecidableEq I] [DecidableEq L] in
/-- Curved (4): R is the full row (A_F B, A_G), Π the full
P ⊕ (1-H), E the empty-slot extraction. The occupied output is
the literal -E Π R† (R Π R†)⁻¹ A_G H, before averaging. -/
theorem occupied_output_real (J₁ : M) (J₂ : Matrix K K ℂ)
    (J₃ : Matrix L L ℂ)
    (R : Matrix K I ℂ) (Pi : M) (Q : Matrix K K ℂ)
    (E : Matrix L I ℂ) (AG : Matrix K L ℂ) (H : Matrix L L ℂ)
    (hJ₁ : J₁ᵀ = -J₁) (hJ₂ : J₂ᵀ = -J₂)
    (hR : rectReal J₂ J₁ R) (hPi : jReal J₁ Pi)
    (hE : rectReal J₃ J₁ E) (hAG : rectReal J₂ J₃ AG) (hH : jReal J₃ H)
    (hQ : R*Pi*Rᴴ*Q=1) (hQ' : Q*(R*Pi*Rᴴ)=1) :
    jReal J₃ (-(E*Pi*Rᴴ*Q*AG*H)) := by
  have hPi' : rectReal J₁ J₁ Pi := hPi
  have hH' : rectReal J₃ J₃ H := hH
  have hRd := rect_adjoint J₂ J₁ R hJ₂ hJ₁ hR
  have hZ : jReal J₂ (R*Pi*Rᴴ) :=
    rect_mul J₂ J₁ J₂ _ _ (rect_mul J₂ J₁ J₁ R Pi hR hPi') hRd
  have hQr : rectReal J₂ J₂ Q := jReal_inverse J₂ _ Q hZ hQ hQ'
  have hOut : jReal J₃ (E*Pi*Rᴴ*Q*AG*H) :=
    rect_mul J₃ J₃ J₃ _ H (rect_mul J₃ J₂ J₃ _ AG
      (rect_mul J₃ J₂ J₂ _ Q
        (rect_mul J₃ J₁ J₂ _ Rᴴ (rect_mul J₃ J₁ J₁ E Pi hE hPi') hRd) hQr)
      hAG) hH'
  have hEq : (-1:ℂ) • (E*Pi*Rᴴ*Q*AG*H) = -(E*Pi*Rᴴ*Q*AG*H) := neg_one_smul ℂ _
  rw [←hEq]
  simpa using jReal_smul J₃ _ (-1) hOut

#print axioms U14NativeRealJets.jReal_sub
#print axioms U14NativeRealJets.jReal_smul
#print axioms U14NativeRealJets.jReal_closed
#print axioms U14NativeRealJets.jReal_limit
#print axioms U14NativeRealJets.real_first_second
#print axioms U14NativeRealJets.star_map_mul
#print axioms U14NativeRealJets.rect_mul
#print axioms U14NativeRealJets.rect_adjoint
#print axioms U14NativeRealJets.jReal_inverse
#print axioms U14NativeRealJets.occupied_output_real
end U14NativeRealJets
