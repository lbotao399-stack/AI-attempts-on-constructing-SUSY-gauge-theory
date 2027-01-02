import ShearColumn
import WordMate
import StrengthPair

/-! # Separated mixed columns from the weighted colour-pair estimate

The bilinear costs two powers of the weight. The strength costs one.
The factorial counts only open gluino sites. The field-strength
coefficients retain the actual plaquette until the uniform estimate.
-/
set_option maxHeartbeats 420000
set_option maxRecDepth 4500
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} {d : ℝ}

def pairedDegree : Field → ℕ
  | .bilinear _ => 0
  | .strength _ _ _ => 1

def pairedFieldFactor (d : ℝ) (V : GaugeField (N*2)) (x : Lattice N) : Field → ℝ
  | .bilinear _ => 6 / d^2
  | .strength ρ σ _ => (∑ a, ‖fieldStrength V x ρ σ a‖) / d

def pairedFactor (d : ℝ) : Field → ℝ
  | .bilinear _ => 6 / d^2
  | .strength _ _ _ => Real.sqrt 3 / d

theorem pairedFieldFactor_nonneg (hd : 0 < d) (V : GaugeField (N*2)) (x : Lattice N) (m : Field) :
    0 ≤ pairedFieldFactor d V x m := by
  cases m <;> simp only [pairedFieldFactor] <;> positivity

theorem pairedFactor_nonneg (hd : 0 < d) (m : Field) : 0 ≤ pairedFactor d m := by
  cases m <;> simp only [pairedFactor] <;> positivity

theorem pairedFieldFactor_le (hd : 0 < d) (V : GaugeField (N*2)) (x : Lattice N) (m : Field) :
    pairedFieldFactor d V x m ≤ pairedFactor d m := by
  cases m with
  | bilinear _ => exact le_rfl
  | strength ρ σ α =>
    apply div_le_div_of_nonneg_right _ hd.le
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖fieldStrength V x ρ σ i‖)
      (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] at h
    exact Real.le_sqrt_of_sq_le (h.trans (mul_le_of_le_one_left
      (by norm_num : (0:ℝ) ≤ 3) (fieldStrength_sq_sum V x ρ σ)))

private theorem powered_sum {k t : ℕ} {B : ℝ} (hd : 0 < d)
    (a f : Fin 3 → ℂ) (hf : ∀ i, d^(k+t)*‖f i‖ ≤ B) :
    d^k * ‖∑ i, a i * f i‖ ≤ ((∑ i, ‖a i‖) / d^t) * B := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hd t),mul_right_comm,← pow_add,Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hd.le _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)

variable (cut : Lattice N) (U : GaugeField N) (V : GaugeField (N*2))

theorem pairedReading_word_append (v : List ((Lattice N × Bool) × Fin 3))
    (w : List (Component N)) (p : (Lattice N × Bool) × Fin 3) (S : Grassmann N) :
    pairedReading cut U v (word w * (colourPair p * S)) =
      pairedReading cut U (v ++ [p]) (word w * S) := by
  rw [pairedReading_eq,pairedReading_eq,List.map_append,List.map_singleton,List.prod_append,
    List.prod_singleton,← mul_assoc (word w),colourPair_commute,mul_assoc,mul_assoc]

private theorem paired_bilinear_step {B : ℝ} (hd : 0 < d)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))
    (x : Lattice N) (u : Bool) (S : Grassmann N)
    (h : ∀ a, d^(2*(v ++ [((x,u),a)]).length+w.length) *
      ‖pairedReading cut U (v ++ [((x,u),a)]) (word w * S)‖ ≤ B) :
    d^(2*v.length+w.length) * ‖pairedReading cut U v
      (word w * (shearField x V (.bilinear u) * S))‖ ≤
    pairedFieldFactor d V x (.bilinear u) * B := by
  simp only [shearField_bilinear,signedPair_colours,Finset.smul_sum,Finset.sum_mul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
    pairedReading_word_append]
  have e : (∑ _a : Fin 3, ‖(2:ℂ)‖) = 6 := by simp; norm_num
  rw [pairedFieldFactor,← e]
  refine powered_sum hd (fun _ => 2) _ fun a => ?_
  simpa only [List.length_append,List.length_singleton,show 2*(v.length+1)+w.length =
    2*v.length+w.length+2 by omega] using h a

private theorem paired_strength_step {B : ℝ} (hd : 0 < d)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))
    (x : Lattice N) (ρ σ α : Fin 4) (S : Grassmann N)
    (h : ∀ a, d^(2*v.length+(w ++ [(x,α,a)]).length) *
      ‖pairedReading cut U v (word (w ++ [(x,α,a)]) * S)‖ ≤ B) :
    d^(2*v.length+w.length) * ‖pairedReading cut U v
      (word w * (shearField x V (.strength ρ σ α) * S))‖ ≤
    pairedFieldFactor d V x (.strength ρ σ α) * B := by
  simp only [shearField,latticeField,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  conv_rhs => rw [pairedFieldFactor,← pow_one d]
  refine powered_sum hd (fieldStrength V x ρ σ) _ fun a => ?_
  simpa only [List.length_append,List.length_singleton,word_append,word_single,
    mul_assoc,add_assoc] using! h a

private theorem pair_site_append {ι : Type} (r s p : List ι) (x : ι)
    {L : List ι} (h : (r ++ s ++ x::p).Perm L) : (r ++ [x] ++ s ++ p).Perm L := by
  rw [List.append_assoc] at h
  simp only [List.append_assoc,List.singleton_append]
  exact ((List.perm_middle (a:=x) (l₁:=s) (l₂:=p)).append_left r).symm.trans h

variable (hd : 0 < d) {S : List (Lattice N)} {cost : ℕ → ℝ}
    (hb : ∀ (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)),
      ((v.map fun p => p.1.1) ++ w.map Prod.fst).Perm S →
      d^(2*v.length+w.length) * ‖pairedReading cut U v (word w)‖ ≤ cost w.length)
include hd hb

theorem paired_fields_weighted
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))
    {j : ℕ} (x : Fin j → Lattice N) (l : Fin j → Field)
    (hx : ((v.map fun p => p.1.1) ++ w.map Prod.fst ++ List.ofFn x).Perm S) :
    d^(2*v.length+w.length) * ‖pairedReading cut U v
      (word w * (List.ofFn fun i => shearField (x i) V (l i)).prod)‖ ≤
    (∏ i, pairedFieldFactor d V (x i) (l i)) *
      cost (w.length + ∑ i, pairedDegree (l i)) := by
  induction j generalizing v w with
  | zero =>
    simp only [List.ofFn_zero,List.append_nil] at hx
    simpa using hb v w hx
  | succ j ih =>
    rw [List.ofFn_succ] at hx
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,Fin.sum_univ_succ,mul_assoc]
    cases h : l 0 with
    | bilinear u =>
      simp only [pairedDegree,zero_add]
      refine paired_bilinear_step cut U V hd v w _ _ _ fun a => ?_
      apply ih (v ++ [((x 0,u),a)]) w (fun i => x i.succ) (fun i => l i.succ)
      rw [List.map_append,List.map_singleton]
      exact pair_site_append _ _ _ _ hx
    | strength ρ σ α =>
      rw [pairedDegree,← Nat.add_assoc]
      refine paired_strength_step cut U V hd v w _ _ _ _ _ fun a => ?_
      have hn : (v.map (fun p => p.1.1) ++ (w ++ [(x 0,α,a)]).map Prod.fst ++
          List.ofFn (fun i : Fin j => x i.succ)).Perm S := by
        simpa only [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append] using hx
      simpa only [List.length_append,List.length_singleton] using ih v (w ++ [(x 0,α,a)]) (fun i => x i.succ) (fun i => l i.succ) hn

end
end Paper.Occupied
