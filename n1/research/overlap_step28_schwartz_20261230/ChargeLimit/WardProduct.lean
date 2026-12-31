import ChargeLimit.WardInsert

/-! The full graded Leibniz rule, with one summand for each
occurrence at the varied site, including repeated insertions. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
open Physical (sign parity)

def hit (p : Lattice N) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (i : Fin k) :=
  if p = x i then suffix l i else 0

lemma letters_cons (Z : MatrixZ) (l : Fin (k+1) → Paper.Field) (x : Fin (k+1) → Lattice N) :
    letters Z l x = fun U => Finite.mixed Z (x 0) U (l 0) *
      letters Z (fun i => l i.succ) (fun i => x i.succ) U := by
  funext U
  rw [letters,List.ofFn_succ,List.prod_cons]
  rfl

theorem product (hz : Graded Z) (β : ℝ) (p : Lattice N) (α : Fin 4)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    variation β p α (letters Z l x) U =
      ∑ i, hit p l x i • marked β α Z l x i U := by
  induction k with
  | zero =>
    rw [show letters Z l x = fun _ => 1 by funext V; simp [letters],unit]
    simp
  | succ k ih =>
    let l' := fun i : Fin k => l i.succ
    let x' := fun i : Fin k => x i.succ
    have hf : Paper.subst (-1 : FieldOp N) (letters Z l' x' U) =
        wordSign l' • letters Z l' x' U := flip_letters hz l' x' U
    rw [letters_cons,variation_mul (smooth_mixed Z (x 0) (l 0)) (smooth_letters Z l' x'),
      one_site,hf,ih,add_comm,Fin.sum_univ_succ]
    apply congrArg₂ (· + ·)
    · rw [marked_zero,hit,suffix_zero]
      by_cases h : p = x 0
      · rw [if_pos h,if_pos h,mul_smul_comm]
      rw [if_neg h,if_neg h,zero_smul,zero_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [marked_succ,mul_smul_comm,hit,hit,suffix_succ]

theorem away (hz : Graded Z) (β : ℝ) (p : Lattice N) (α : Fin 4)
    (l : Fin k → Paper.Field) (h : ∀ i, p ≠ x i) :
    variation β p α (letters Z l x) = 0 := by
  funext U
  simp [product hz,hit,h]

end ChargeLimit.LatticeWard
