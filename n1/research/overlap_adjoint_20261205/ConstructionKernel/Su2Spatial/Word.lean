import Su2Spatial.Bounded

/-! Actual source polynomials on a finite set of link labels, with signed
spin labels on the integer cover. The link placement can vary with the box. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

variable {k : ℕ} {I : Type}

def patchWord (r : FixedRegulator) (v : Fin k → CoverSlot)
    (f : I → Link r.geometry.n) (c : (I → SU2) → ℂ) : SourcePolynomial r :=
  insertion r (fun U => c (U ∘ f)) (fun _ j => boxRow r.geometry.n (v j))

theorem basis_length (n : Shape) (i : CoverSlot) : len (boxRow n i) = 1 := by
  rw [boxRow_single,len_smul,slot_length,sign_abs,one_mul]

variable (r : FixedRegulator) (m : ℝ) (v : Fin k → CoverSlot) (f : I → Link r.geometry.n)

theorem patch_cost {c : (I → SU2) → ℂ} {M : ℝ} (hc : Measurable c)
    (hp : 0 ≤ M) (hb : ∀ x, ‖c x‖ ≤ M) :
    finiteTest r m (patchWord r v f c) ∧
    testNorm r m (patchWord r v f c) ≤ M*(Real.sqrt m⁻¹)^k := by
  have h := Presentation.word (r:=r) (μ:=m) (fun U => c (U ∘ f))
    (fun _ j => boxRow r.geometry.n (v j)) M (fun _ => 1)
    (hc.comp (measurable_pi_lambda _ fun j => measurable_pi_apply (f j)))
    measurable_const hp (fun _ => zero_le_one) (fun _ _ => hb _)
    (fun _ _ _ => (basis_length _ _).le)
  refine ⟨⟨_,h⟩,(presentation_bounds h).trans_eq ?_⟩
  simp

theorem patch_difference (hm : 0 < m) (ht : m ≤ 1) {η M : ℝ} (hη : 0 < η)
    {c d : (I → SU2) → ℂ} (hc : Measurable c) (hd : Measurable d)
    (bc : ∀ x, ‖c x‖ ≤ M) (bd : ∀ x, ‖d x‖ ≤ M) :
    ‖testIntegral r m (patchWord r v f c) Set.univ -
        testIntegral r m (patchWord r v f d) Set.univ‖ ≤
      (η + (2*M) * (∫ U in (fun U => U ∘ f) ⁻¹' {y | η ≤ ‖c y - d y‖},
        massWeight r m U / massZ r m ∂linkMeasure r.geometry.n)) * (Real.sqrt m⁻¹)^k := by
  let b := fun j => boxRow r.geometry.n (v j)
  let z := fun U : r.gaugeConfig => testDensity r m (insertion r (fun _ => 1) (fun _ => b)) U /
    denominator (n:=r.geometry.n) r.beta m
  have hi : Integrable z (linkMeasure r.geometry.n) :=
    (word_integrable m (fun _ => 1) (fun _ => b) 1 (fun _ => 1)
      measurable_const measurable_const zero_le_one (fun _ _ => norm_one.le)
      (fun _ _ _ => (basis_length _ _).le)).div_const _
  have hb (U : r.gaugeConfig) : ‖z U‖ ≤
      massWeight r m U / massZ r m * (Real.sqrt m⁻¹)^k := by
    unfold z
    rw [norm_div,density_word,← massZ_cast,Complex.norm_of_nonneg (massZ_pos r m hm).le,
      div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (massZ_pos r m hm).le
    apply gram_dominate r m m hm ht le_rfl
    intro _
    simp [b,basis_length]
  have hx (a : (I → SU2) → ℂ) :
      testIntegral r m (patchWord r v f a) Set.univ =
        ∫ U, a (U ∘ f) * z U ∂linkMeasure r.geometry.n := by
    simp only [testIntegral,patchWord,density_word,Measure.restrict_univ,z,b,one_mul,mul_div_assoc]
  rw [hx,hx]
  apply coefficient_bound ((mass_integrable r m).div_const (massZ r m)) _
    (fun U => div_nonneg (nonnegative_mass_weight r m hm U) (massZ_pos r m hm).le)
    hi hb (by positivity) hη (measurable_pi_lambda _ fun i => measurable_pi_apply (f i))
    hc hd bc bd
  rw [integral_div,← massZ_eq,div_self (massZ_pos r m hm).ne']

end Thermal.Su2Construction
end
