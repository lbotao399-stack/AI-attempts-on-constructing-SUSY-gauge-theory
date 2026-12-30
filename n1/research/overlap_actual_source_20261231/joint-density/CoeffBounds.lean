import CoeffLinearity

/-! On a bounded positional rank, an actual finite scalar correction transfers
product-seminorm bounds of the connected difference D and old source Z.
No separate bound on uncancelled C (which may diverge) is assumed. Constants
are deliberately coarse finite-rank constants, not volume/RG estimates. -/
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap BigOperators
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
namespace Step17Prep.JointDensity

def weight (p : Letter → ℝ) (w : List Letter) : ℝ := (w.map p).prod

def ProfileBound (p : Letter → ℝ) (N : ℕ) (C : ℝ) (F : Coeff Letter) : Prop :=
  ∀ w, w.length≤N → ‖F w‖ ≤ C*weight p w

private theorem weight_nonneg (p : Letter → ℝ) (hp : ∀ a,0≤p a) (w : List Letter) : 0 ≤ weight p w := by
  unfold weight
  apply List.prod_nonneg
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact hp a

/-- Every positional mask preserves the product of all one-position seminorms. -/
theorem split_weight (p : Letter → ℝ) (w : List Letter) (s : Split Letter) (hs : s∈splits grade w) :
    weight p s.removed * weight p s.kept = weight p w := by
  induction w generalizing s with
  | nil => simp [splits] at hs; subst s; simp [weight]
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hs
    rcases hs with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · change (p a * weight p q.removed) * weight p q.kept = p a * weight p w
      rw [mul_assoc,ih q hq]
    · change weight p q.removed * (p a * weight p q.kept) = p a * weight p w
      rw [mul_left_comm,ih q hq]

theorem split_norm_sign (w : List Letter) (s : Split Letter) (hs : s∈splits grade w) : ‖s.sign‖=1 := by
  induction w generalizing s with
  | nil => simp [splits] at hs; subst s; simp
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hs
    rcases hs with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact ih q hq
    · cases hg : grade a <;> simp [keepHead,cross,hg,norm_mul,ih q hq]

theorem splits_card (w : List Letter) : (splits grade w).length=2^w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [splits,ih,pow_add]; ring

private theorem norm_sum_map_le {A : Type} (l : List A) (f : A → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun a => ‖f a‖).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simpa only [List.map_cons,List.sum_cons] using
      (norm_add_le (f a) (l.map f).sum).trans (add_le_add_right ih ‖f a‖)

private theorem sum_map_const {A : Type} (l : List A) (z : ℝ) :
    (l.map fun _ => z).sum = (l.length:ℝ)*z := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.cast_succ]; ring

/-- Actual finite convolution bound through all positional masks. -/
theorem conv_profileBound (p : Letter → ℝ) (hp : ∀ a,0≤p a) (N : ℕ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (F G : Coeff Letter)
    (hF : ProfileBound p N A F) (hG : ProfileBound p N B G) :
    ProfileBound p N ((2:ℝ)^N*A*B) (conv grade F G) := by
  intro w hw
  unfold conv correctedValue
  apply (norm_sum_map_le _ _).trans
  calc
    _ ≤ ((splits grade w).map fun _ => A*B*weight p w).sum := by
      apply List.sum_le_sum
      intro s hs
      have hsL := split_lengths grade w s hs
      have hr := hF s.removed (by omega)
      have hk := hG s.kept (by omega)
      rw [norm_mul,norm_mul,split_norm_sign w s hs,one_mul]
      calc
        _ ≤ (A*weight p s.removed)*(B*weight p s.kept) := by
          exact mul_le_mul hr hk (norm_nonneg _) (mul_nonneg hA (weight_nonneg p hp _))
        _ = A*B*weight p w := by rw [← split_weight p w s hs]; ring
    _ = (2:ℝ)^w.length*(A*B*weight p w) := by rw [sum_map_const,splits_card,Nat.cast_pow]; norm_num
    _ ≤ (2:ℝ)^N*(A*B*weight p w) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hA hB) (weight_nonneg p hp w))
      gcongr <;> norm_num
    _ = _ := by ring

theorem one_profileBound (p : Letter → ℝ) (hp : ∀a,0≤p a) (N : ℕ) :
    ProfileBound p N 1 (oneCoeff : Coeff Letter) := by
  intro w hw
  cases w with
  | nil => simp [oneCoeff,weight]
  | cons a w => simpa [oneCoeff] using weight_nonneg p hp (a::w)

/-- Fixed-rank bound on literal powers. -/
theorem power_profileBound (p : Letter → ℝ) (hp : ∀a,0≤p a) (N : ℕ)
    (A : ℝ) (hA : 0≤A) (D : Coeff Letter) (hD : ProfileBound p N A D) (n : ℕ) :
    ProfileBound p N (((2:ℝ)^N*A)^n) (power grade D n) := by
  induction n with
  | zero => simpa using one_profileBound p hp N
  | succ n ih =>
    rw [power_succ,pow_succ']
    exact conv_profileBound p hp N A _ hA (by positivity) D _ hD ih

/-- Actual factorial exponent bounded at ranks ≤ N, using the true rank
cutoff and positive degree of D; dropping factorial denominators gives a
safe coarse finite-rank constant. -/
theorem exp_profileBound (p : Letter → ℝ) (hp : ∀a,0≤p a) (N : ℕ)
    (A : ℝ) (hA : 0≤A) (D : Coeff Letter) (h0 : D []=0) (hD : ProfileBound p N A D) :
    ProfileBound p N (∑ n ∈ Finset.range (N+1), ((2:ℝ)^N*A)^n) (actualExp grade D) := by
  intro w hw
  rw [← exp_pad grade D h0 w N hw,truncExp_apply]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have hf : ((n.factorial:ℝ))⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  calc
    _ ≤ 1*(((2:ℝ)^N*A)^n*weight p w) := by
      exact mul_le_mul hf (power_profileBound p hp N A hA D hD n w hw) (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

/-- The exact subset scalar correction transfers bounded multilinearity of
D=C−PC and the old source, if those physical suppliers are established. -/
theorem correction_profileBound (p : Letter → ℝ) (hp : ∀a,0≤p a) (N : ℕ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (D Z : Coeff Letter) (h0 : D []=0)
    (hD : ProfileBound p N A D) (hZ : ProfileBound p N B Z) :
    ProfileBound p N ((2:ℝ)^N*(∑ n ∈ Finset.range (N+1), ((2:ℝ)^N*A)^n)*B)
      (conv grade (actualExp grade D) Z) :=
  conv_profileBound p hp N _ B (by positivity) hB _ _ (exp_profileBound p hp N A hA D h0 hD) hZ

/-- A concrete increasing maximum-seminorm family on the actual one-point
joint tests; the coefficient bound above applies with these weights. -/
def profileSeminorm (m : ℕ) (a : Letter) : ℝ :=
  (Finset.Iic (m,m)).sup (schwartzSeminormFamily ℂ (Configuration 1) ℂ) a.test

theorem profileSeminorm_nonneg (m : ℕ) (a : Letter) : 0≤profileSeminorm m a := apply_nonneg _ _

#print axioms conv_profileBound
#print axioms exp_profileBound
#print axioms correction_profileBound
end Step17Prep.JointDensity
