import ChargeLimit.CrossBilinear
import ChargeLimit.CrossStrength

/-! Two derivatives, priced at the original word bound, for any
ordered list of external sites, including coincident arguments and arbitrary mixing. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

theorem Jet.letter (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t)
    (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0) (x : Lattice N)
    (m : Paper.Field) : Jet t⁻¹ (d+2*t) (X * latticeField x U m) (b * price t⁻¹ m) := by
  cases m with
  | bilinear => exact h.bilinear hb hd ht _ _ _
  | strength => exact h.strength hb hd ht hc hu _ _ _ _

theorem Jet.row (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t)
    (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0) (Z : MatrixZ)
    (x : Lattice N) (m : Paper.Field) :
    Jet t⁻¹ (d+2*t) (X * Finite.mixed Z x U m) (b * MassBound.row t⁻¹ Z m) := by
  rw [Finite.mixed,Finset.mul_sum,MassBound.row,Finset.mul_sum]
  refine Jet.sum fun i => ?_
  rw [mul_smul_comm,mul_left_comm]
  exact (h.letter hb hd ht hc hu x i).scale (Z m i)

def hit (k : ℕ) (t : ℝ) := 2*k*t

lemma hit_nonneg (k : ℕ) (ht : 0 < t) : 0 ≤ hit k t := by unfold hit; positivity

theorem words (ht : 0 < t) (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (y : Fin k → Lattice N) :
    Jet t⁻¹ (hit k t) (letters Z l y U) (bill t⁻¹ Z l) := by
  induction k with
  | zero => simpa [letters,bill,hit] using (Jet.start N t⁻¹)
  | succ k ih =>
    rw [letters,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
      bill,Fin.prod_univ_castSucc,show hit (k+1) t = hit k t + 2*t by simp [hit]; ring]
    exact (ih (fun i => l i.castSucc) (fun i => y i.castSucc)).row
      (MassBound.bill_nonneg (inv_pos.mpr ht).le _ _) (hit_nonneg k ht) ht hc hu Z _ _

end ChargeLimit.Cross
