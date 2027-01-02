import PairedFields
import ColourExpansion

/-! # Actual mixed lattice columns under a separated word estimate

A bound at permutations of precisely the insertion sites suffices.
The parity version uses the hypothesis from Paper.SuperYangMills.
The unrestricted version explicitly sums the factorial cost of every
choice of fields in the mixing expansion.
-/
set_option maxHeartbeats 520000
set_option maxRecDepth 5000
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section

variable {N : ℕ+} {j : ℕ} {d : ℝ}

private theorem ordered_smul_prod (a : Fin j → ℂ) (v : Fin j → Grassmann N) :
    (List.ofFn fun i => a i • v i).prod = (∏ i, a i) • (List.ofFn v).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Fin.prod_univ_succ,
      ih (fun i => a i.succ) (fun i => v i.succ),smul_mul_smul_comm]

theorem shearColumn_expand (x : Fin j → Lattice N) (l : Fin j → Field)
    (Z : Matrix Field Field ℂ) (V : GaugeField (N*2)) :
    shearColumn x l Z V = ∑ m : Fin j → Field, (∏ i, Z (l i) (m i)) •
      (List.ofFn fun i => shearField (x i) V (m i)).prod := by
  have h := colour_expansion (fun i => (x i,l i))
    (fun p : (Lattice N × Field) × Field => Z p.1.2 p.2 • shearField p.1.1 V p.2)
  exact h.trans (Finset.sum_congr rfl fun m _ =>
    ordered_smul_prod (fun i => Z (l i) (m i)) (fun i => shearField (x i) V (m i)))

theorem pairedDegree_fermionic {a b : Field} (h : a.fermionic ↔ b.fermionic) :
    pairedDegree a = pairedDegree b := by
  cases a <;> cases b <;> simp [Field.fermionic,pairedDegree] at *

theorem pairedDegree_le (m : Fin j → Field) : ∑ i, pairedDegree (m i) ≤ j := by
  calc
    _ ≤ ∑ _i : Fin j, 1 := Finset.sum_le_sum fun i _ => by
      cases m i <;> simp [pairedDegree]
    _ = _ := by simp

variable (cut : Lattice N) (U : GaugeField N) (hu : Regular U)
  (V : GaugeField (N*2)) (hd : 0 < d)
  (x : Fin j → Lattice N) (hx : Function.Injective x)
  (l : Fin j → Field) (Z : Matrix Field Field ℂ)
  {cost : ℕ → ℝ}
  (hb : ∀ (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)),
      ((v.map fun p => p.1.1) ++ w.map Prod.fst).Perm (List.ofFn x) →
      d^(2*v.length+w.length) * ‖pairedReading cut U v (word w)‖ ≤ cost w.length)
include hu hx hd hb

theorem paired_column_sum :
    ‖amplitude cut U (column x l Z V)‖ ≤
      ∑ m : Fin j → Field, (∏ i, ‖Z (l i) (m i)‖ * pairedFieldFactor d V (x i) (m i)) *
        cost (∑ i, pairedDegree (m i)) := by
  have e := pairedReading_eq cut U [] (shearColumn x l Z V)
  rw [List.map_nil,List.prod_nil,one_mul] at e
  rw [← physical_shear_column cut U V hu x hx l Z,← e]
  rw [shearColumn_expand,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [map_smul,norm_smul,norm_prod,Finset.prod_mul_distrib,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _)
  have h := paired_fields_weighted cut U V hd hb [] [] x m (List.Perm.refl _)
  simpa [word] using h

theorem paired_column_of_cost {B : ℝ}
    (hB : ∀ m : Fin j → Field, (∀ i, Z (l i) (m i) ≠ 0) → cost (∑ i, pairedDegree (m i)) ≤ B) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFieldFactor d V (x i) m) * B := by
  refine (paired_column_sum cut U hu V hd x hx l Z hb).trans ?_
  rw [Fintype.prod_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : ∀ i, Z (l i) (m i) ≠ 0
  · exact mul_le_mul_of_nonneg_left (hB m hm) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (pairedFieldFactor_nonneg hd _ _ _))
  · push Not at hm
    obtain ⟨i,hi⟩ := hm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,norm_zero,zero_mul]),
      zero_mul,zero_mul]

theorem paired_column_uniform {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ m : Fin j → Field, (∀ i, Z (l i) (m i) ≠ 0) → cost (∑ i, pairedDegree (m i)) ≤ B) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * B := by
  refine (paired_column_of_cost cut U hu V hd x hx l Z hb hB).trans
    (mul_le_mul_of_nonneg_right ?_ hB₀)
  refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (norm_nonneg _) (pairedFieldFactor_nonneg hd _ _ _)) ?_
  exact fun i _ => Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left (pairedFieldFactor_le hd _ _ _) (norm_nonneg _)

theorem paired_column_parity (hc : 0 ≤ cost (∑ i, pairedDegree (l i)))
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * cost (∑ i, pairedDegree (l i)) := by
  refine paired_column_uniform cut U hu V hd x hx l Z hb hc fun m hm => ?_
  exact le_of_eq (congrArg cost (Finset.sum_congr rfl fun i _ =>
    (pairedDegree_fermionic (Classical.byContradiction fun h => hm i (hZ _ _ h))).symm))

end
end Paper.Occupied
