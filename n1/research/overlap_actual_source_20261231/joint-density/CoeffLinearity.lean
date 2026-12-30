import JointPSD

/-! Product-profile separate complex linearity survives the actual signed
subset convolution and finite factorial exponent. This is a finite algebra
supplier if the physical connected coefficient D and old source are actually
multilinear in the fixed-label profile inputs. It does not assert that physical
supplier or uniform seminorm bounds. -/
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap BigOperators
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
namespace Step17Prep.JointDensity

/-- Separate linearity in each position with the actual field label held fixed. -/
structure ProfileLinear (F : Coeff Letter) : Prop where
  add : ∀ (pre post : List Letter) (a : Paper.Field) (f g : JointTest 1),
    F (pre ++ ⟨a,f+g⟩::post) = F (pre ++ ⟨a,f⟩::post)+F (pre ++ ⟨a,g⟩::post)
  smul : ∀ (pre post : List Letter) (a : Paper.Field) (c : ℂ) (f : JointTest 1),
    F (pre ++ ⟨a,c•f⟩::post) = c*F (pre ++ ⟨a,f⟩::post)

private theorem linear_head {F : Coeff Letter} (hF : ProfileLinear F) (b : Letter) :
    ProfileLinear (head b F) := by
  constructor
  · intro pre post a f g
    exact hF.add (b::pre) post a f g
  · intro pre post a c f
    exact hF.smul (b::pre) post a c f

private theorem oddCount_profile (pre post : List Letter) (a : Paper.Field) (f g : JointTest 1) :
    oddCount grade (pre++⟨a,f⟩::post)=oddCount grade (pre++⟨a,g⟩::post) := by
  simp only [Step17Prep.Subset.oddCount_append,Step17Prep.Subset.oddCount_cons,grade]
  rfl

private theorem linear_twist {F : Coeff Letter} (hF : ProfileLinear F) (b : Letter) :
    ProfileLinear (twist grade b F) := by
  constructor
  · intro pre post a f g
    unfold twist
    rw [hF.add, oddCount_profile pre post a (f+g) f, oddCount_profile pre post a g f]
    ring
  · intro pre post a c f
    unfold twist
    rw [hF.smul, oddCount_profile pre post a (c•f) f]
    ring

private theorem head_add {F : Coeff Letter} (hF : ProfileLinear F) (a : Paper.Field) (f g : JointTest 1) :
    head ⟨a,f+g⟩ F = head ⟨a,f⟩ F + head ⟨a,g⟩ F := by
  funext w
  exact hF.add [] w a f g

private theorem head_smul {F : Coeff Letter} (hF : ProfileLinear F) (a : Paper.Field) (c : ℂ) (f : JointTest 1) :
    head ⟨a,c•f⟩ F = c • head ⟨a,f⟩ F := by
  funext w
  exact hF.smul [] w a c f

/-- Convolution is separately linear in every fixed-label profile; the
Koszul twist depends on the unchanged labels, not profile values. -/
theorem conv_profileLinear {F G : Coeff Letter} (hF : ProfileLinear F) (hG : ProfileLinear G) :
    ProfileLinear (conv grade F G) := by
  constructor
  · intro pre
    induction pre generalizing F G with
    | nil =>
      intro post a f g
      simp only [List.nil_append,conv_cons,head_add hF,head_add hG,conv_add_left]
      have he (x y : JointTest 1) : twist grade (⟨a,x⟩ : Letter) F = twist grade (⟨a,y⟩ : Letter) F := rfl
      rw [he (f+g) f, he g f, conv_add_right]
      simp only [Pi.add_apply]
      ring
    | cons b pre ih =>
      intro post a f g
      simp only [List.cons_append,conv_cons]
      rw [ih (linear_head hF b) hG,ih (linear_twist hF b) (linear_head hG b)]
      ring
  · intro pre
    induction pre generalizing F G with
    | nil =>
      intro post a c f
      simp only [List.nil_append,conv_cons,head_smul hF,head_smul hG,conv_smul_left]
      have he : twist grade (⟨a,c•f⟩ : Letter) F = twist grade (⟨a,f⟩ : Letter) F := rfl
      rw [he,conv_smul_right]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    | cons b pre ih =>
      intro post a c f
      simp only [List.cons_append,conv_cons]
      rw [ih (linear_head hF b) hG,ih (linear_twist hF b) (linear_head hG b)]
      ring

theorem one_profileLinear : ProfileLinear (oneCoeff : Coeff Letter) := by
  constructor <;> intros <;> simp [oneCoeff]

theorem power_profileLinear {F : Coeff Letter} (hF : ProfileLinear F) (n : ℕ) :
    ProfileLinear (power grade F n) := by
  induction n with
  | zero => exact one_profileLinear
  | succ n ih => exact conv_profileLinear hF ih

/-- Same profile linearity for the finite actual exponential; the truncation
rank remains exactly the fixed number of positions in every term. -/
theorem exp_profileLinear {D : Coeff Letter} (hD : ProfileLinear D) :
    ProfileLinear (actualExp grade D) := by
  constructor
  · intro pre post a f g
    simp only [actualExp,truncExp_apply,List.length_append,List.length_cons]
    simp_rw [(power_profileLinear hD _).add pre post a f g]
    simp only [mul_add,Finset.sum_add_distrib]
  · intro pre post a c f
    simp only [actualExp,truncExp_apply,List.length_append,List.length_cons]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [(power_profileLinear hD n).smul pre post a c f]
    ring

/-- The corrected product coefficients constructed by the actual correction
identity are separately linear from D and the original source. -/
theorem correction_profileLinear {D Z : Coeff Letter} (hD : ProfileLinear D) (hZ : ProfileLinear Z) :
    ProfileLinear (conv grade (actualExp grade D) Z) := conv_profileLinear (exp_profileLinear hD) hZ

#print axioms conv_profileLinear
#print axioms exp_profileLinear
#print axioms correction_profileLinear
end Step17Prep.JointDensity
