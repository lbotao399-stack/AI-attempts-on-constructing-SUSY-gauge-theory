import FieldProducts
import WordMass
import MinorColumn

/-! # Mass bounds for paired products of mixed lattice fields

Both halves act on the same linear functional. Inserting one letter at a
time preserves the Grassmann order and uses the empty-word bound only once.
These estimates require neither a support condition nor parity assumptions.
-/
namespace Paper.Reflection
open Occupied YM.CF.Reflect
attribute [local instance] componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (Z : Matrix Field Field ℂ)

theorem reflectedField_word_bound (f : Grassmann N →ₗ[ℂ] ℂ) {r C : ℝ}
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ r^w.length * C)
    (U : GaugeField (N*2)) (x : Lattice N) (a : Field) (w : List (Component N)) :
    ‖f (reflectedField cut x U a * word w)‖ ≤ r^w.length * (minorFieldFactor r a * C) := by
  cases a with
  | bilinear u =>
    exact minor_field_word_bound f hf U (coarseMirror x) (.bilinear (!u)) w
  | strength i j α =>
    have hp (a : Fin 3) :
        ‖f (reflectedGluino cut (x,α,a) * word w)‖ ≤ r * r^w.length * C := by
      simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        List.length_cons,List.length_nil,Nat.zero_add,pow_one] using
        reflected_word_bound cut f hf [(x,α,a)] w
    simp only [reflectedField,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a : Fin 3, r * r^w.length * C := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (fieldStrength_bound (mirrorFineLinks U) x i j a)).trans (hp a)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          minorFieldFactor]
        push_cast
        ring

theorem reflectedMixedField_word_bound (f : Grassmann N →ₗ[ℂ] ℂ) {r C : ℝ}
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ r^w.length * C)
    (U : GaugeField (N*2)) (x : Lattice N) (l : Field) (w : List (Component N)) :
    ‖f (reflectedMixedField cut Z x U l * word w)‖ ≤
      r^w.length * ((∑ a, ‖Z l a‖ * minorFieldFactor r a) * C) := by
  simp only [reflectedMixedField,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul,norm_star]
  exact (mul_le_mul_of_nonneg_left (reflectedField_word_bound cut f hf U x a w)
    (norm_nonneg (Z l a))).trans_eq (by ring)

variable {m R M : ℝ}

private theorem mixedField_cost (hm : 0 < m) (hm1 : m ≤ 1)
    (hZ : ∀ l, (∑ a, ‖Z l a‖) ≤ R) (l : Field) :
    (∑ a, ‖Z l a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) ≤ 12 * R * m⁻¹ := by
  have h : 6*((Real.sqrt m)⁻¹)^2 + 6 ≤ 12 * m⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hm.le]
    linarith only [one_le_inv₀ hm |>.mpr hm1]
  calc
    _ ≤ (∑ a, ‖Z l a‖) * (12 * m⁻¹) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left ((minorFieldFactor_le _ a).trans h) (norm_nonneg _)
    _ ≤ R * (12 * m⁻¹) := mul_le_mul_of_nonneg_right (hZ l) (by positivity)
    _ = _ := by ring

private theorem orderedProduct_word_bound (hm : 0 < m) (hm1 : m ≤ 1)
    (hZ : ∀ l, (∑ a, ‖Z l a‖) ≤ R) (A : Lattice N × Field → Grassmann N)
    (hA : ∀ (p : Lattice N × Field) (g : Grassmann N →ₗ[ℂ] ℂ) {C : ℝ},
      (∀ w : List (Component N), ‖g (word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length * C) →
      ∀ w : List (Component N), ‖g (A p * word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length *
        ((∑ a, ‖Z p.2 a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) * C))
    (f : Grassmann N →ₗ[ℂ] ℂ)
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length * M)
    (v : List (Lattice N × Field)) (w : List (Component N)) :
    ‖f ((v.map A).prod * word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length *
      ((12 * R * m⁻¹)^v.length * M) := by
  induction v generalizing f M with
  | nil =>
    simpa only [List.map_nil,List.prod_nil,one_mul,List.length_nil,pow_zero] using hf w
  | cons p v ih =>
    have hM : 0 ≤ M := by
      simpa only [List.length_nil,pow_zero,one_mul] using (norm_nonneg _).trans (hf [])
    have hp (u : List (Component N)) :
        ‖f (A p * word u)‖ ≤ ((Real.sqrt m)⁻¹)^u.length * ((12 * R * m⁻¹) * M) := by
      exact (hA p f hf u).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mixedField_cost Z hm hm1 hZ p.2) hM) (by positivity))
    have he := ih (M := (12 * R * m⁻¹) * M) (f ∘ₗ LinearMap.mulLeft ℂ (A p)) hp
    rw [List.map_cons,List.prod_cons,mul_assoc,List.length_cons,pow_succ]
    exact he.trans_eq (by ring)

variable (hm : 0 < m) (hm1 : m ≤ 1) (hZ : ∀ l, (∑ a, ‖Z l a‖) ≤ R)
    (U : GaugeField (N*2)) (f : Grassmann N →ₗ[ℂ] ℂ)
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length * M)

include hm hm1 hZ hf

theorem fieldProduct_word_bound (v : List (Lattice N × Field)) (w : List (Component N)) :
    ‖f (fieldProduct Z v U * word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length *
      ((12 * R * m⁻¹)^v.length * M) := by
  exact orderedProduct_word_bound Z hm hm1 hZ (fun p => mixedField Z p.1 U p.2)
    (by
      intro p g C hg
      exact minor_mixed_word_bound g hg U p.1 p.2 Z) f hf v w

theorem reflectedFieldProduct_word_bound (v : List (Lattice N × Field))
    (w : List (Component N)) :
    ‖f (reflectedFieldProduct cut Z v U * word w)‖ ≤ ((Real.sqrt m)⁻¹)^w.length *
      ((12 * R * m⁻¹)^v.length * M) := by
  exact orderedProduct_word_bound Z hm hm1 hZ (fun p => reflectedMixedField cut Z p.1 U p.2)
    (by
      intro p g C hg
      exact reflectedMixedField_word_bound cut Z g hg U p.1 p.2) f hf v w

theorem fieldProduct_bound (v : List (Lattice N × Field)) :
    ‖f (fieldProduct Z v U)‖ ≤ (12 * R * m⁻¹)^v.length * M := by
  simpa [word] using fieldProduct_word_bound Z hm hm1 hZ U f hf v []

theorem reflectedFieldProduct_bound (v : List (Lattice N × Field)) :
    ‖f (reflectedFieldProduct cut Z v U)‖ ≤ (12 * R * m⁻¹)^v.length * M := by
  simpa [word] using reflectedFieldProduct_word_bound cut Z hm hm1 hZ U f hf v []

theorem fieldProducts_cross_bound (v w : List (Lattice N × Field)) :
    ‖f (reflectedFieldProduct cut Z v U * fieldProduct Z w U)‖ ≤
      (12 * R * m⁻¹)^v.length * (12 * R * m⁻¹)^w.length * M := by
  have he := fieldProduct_bound Z hm hm1 hZ U
    (f ∘ₗ LinearMap.mulLeft ℂ (reflectedFieldProduct cut Z v U))
    (M := (12 * R * m⁻¹)^v.length * M)
    (reflectedFieldProduct_word_bound cut Z hm hm1 hZ U f hf v) w
  exact he.trans_eq (by ring)

/-- The two coefficient sums use the actual mirrored and unmirrored links. -/
theorem fieldProductsPair_bound {ι : Type*} (s : Finset ι)
    (l : ι → List (Lattice N × Field)) (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool) :
    ‖f (fieldProductsPair cut Z s l c b U)‖ ≤
      ((∑ i ∈ s, ‖c i (mirrorFineLinks U)‖ * (12 * R * m⁻¹)^(l i).length) *
       (∑ i ∈ s, ‖c i U‖ * (12 * R * m⁻¹)^(l i).length)) * M := by
  have h : ‖chord b‖ = 1 := by cases b <;> simp [chord]
  rw [fieldProductsPair,reflectedFieldSum,fieldSum,map_smul,norm_smul,h,one_mul,
    Finset.sum_mul,map_sum]
  conv_rhs => rw [Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,map_sum]
  conv_rhs => rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,norm_smul,norm_star,norm_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (fieldProducts_cross_bound cut Z hm hm1 hZ U f hf (l i) (l j)) (norm_nonneg (c j U)))
    (norm_nonneg (c i (mirrorFineLinks U)))).trans ?_
  exact le_of_eq (by ring)

end
end Paper.Reflection
