import VisibleModes.VisibleBorel

/-! Original paired costs give a probability lower bound even for
the empty source once a longer signed word has nonzero mass. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {J : Type} {n : ℕ} (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) (hu : gaugeDensity s.reference.beta U ≠ 0)
    (hr : 0 < s.rho)
    (X : Matrix (Fin n) s.reference.slots ℂ) (B : Matrix J s.reference.slots ℂ)
local notation "R" => s.reference
local notation "A" => s.reference.spacing


theorem visible_prod_bound {ι : Type} (l : List ι) (f : ι → ℂ)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖(l.map f).prod‖ ≤ C^l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ',mul_comm C]
    rw [mul_comm]
    exact mul_le_mul ih (hf i) (norm_nonneg _) (pow_nonneg hc _)

theorem visible_sum_bound {ι : Type} (l : List ι) (f : ι → ℂ)
    {C : ℝ} (hf : ∀ i ∈ l, ‖f i‖ ≤ C) :
    ‖(l.map f).sum‖ ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ C]
    exact (norm_add_le _ _).trans (add_le_add (hf i List.mem_cons_self)
      (ih fun j hj => hf j (List.mem_cons_of_mem i hj)))

def visible_count (k : ℕ) := (sea_wicks (List.ofFn (id : Fin k → Fin k))).length

theorem visible_contract_cap (f : Fin n × Fin n → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ p, ‖f p‖ ≤ C) :
    ‖sea_contract f (List.ofFn (id : Fin n → Fin n))‖ ≤ visible_count n * C^(n/2) := by
  unfold sea_contract visible_count
  refine visible_sum_bound (sea_wicks (List.ofFn (id : Fin n → Fin n)))
    (fun e => e.1 * (e.2.map f).prod) (C := C^(n/2)) ?_
  intro e he
  obtain ⟨a,b⟩ := sea_wicks_degree (List.ofFn (id : Fin n → Fin n)) e he
  rw [List.length_ofFn] at b
  rw [norm_mul,a,one_mul,show n / 2 = e.2.length by omega]
  exact visible_prod_bound _ _ hc hf

include hu hr in
theorem visible_line_cap (S : Finset ℝ) (P : ℝ)
    (p : ∀ i, rowLength (X i) ≤ Real.sqrt A * P) (i j : Fin n) :
    ‖∑ t ∈ S, sea_at U s.mass t (X i) (X j)‖ ≤ P^2 / s.rho := by
  have ha := s.reference.spacing_pos
  refine (norm_sum_le _ _).trans ((sea_variation_uniform _ U hu (residual_mass_pos s hr)
    s.mass_le_one S (X i) (X j)).trans ?_)
  refine (div_le_div_of_nonneg_right (mul_le_mul (p i) (p j)
    (rowLength_nn _) ((rowLength_nn _).trans (p i))) (residual_mass_nonneg s)).trans ?_
  rw [← sq,mul_pow,Real.sq_sqrt ha.le,ActualU1ResidualStage.mass,
    mul_div_mul_left _ _ ha.ne']

include hu hr in
theorem visible_cap (S : Finset ℝ) (P : ℝ)
    (p : ∀ i, rowLength (X i) ≤ Real.sqrt A * P) :
    ‖visible_read s U X S‖ ≤ visible_count n * (P^2 / s.rho)^(n/2) :=
  visible_contract_cap _ (div_nonneg (sq_nonneg _) hr.le)
    (fun ij => visible_line_cap s U hu hr X S P p ij.1 ij.2)

#print axioms XuGap.visible_prod_bound
#print axioms XuGap.visible_sum_bound
#print axioms XuGap.visible_count
#print axioms XuGap.visible_contract_cap
#print axioms XuGap.visible_line_cap
#print axioms XuGap.visible_cap
end XuGap
