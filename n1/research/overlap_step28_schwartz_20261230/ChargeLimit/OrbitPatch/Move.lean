import ChargeLimit.OrbitPatch.Coordinate

/-! Angular contraction changes all coarse links by at most K/D, improving as the grid approaches the physical field. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}
open Minor (fermionic bosonic)
open LocalHaar (Space put get)
open Fluctuation (pf)
variable {A : Room c} {D : ℕ} {X : Space (Edge N)} {H : NearRay.Disk}
  {B : LocalHaar.Window}

variable {M : Window}

lemma factor (hd : 0 < D) (hl : 1-1/((D:ℝ)+1) ≤ t) (hu : t ≤ 1) :
    |t| ≤ 1 ∧ |1-t| ≤ 1/(D:ℝ) := by
  have hh := one_div_le_one_div_of_le zero_lt_one
    (show (1:ℝ) ≤ D+1 by linarith [Nat.cast_nonneg (α:=ℝ) D])
  have ht : 0 ≤ t := by linarith
  rw [abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact ⟨hu,le_trans (by linarith only [hl]) (one_div_le_one_div_of_le
    (by positivity : (0:ℝ)<D) (le_add_of_nonneg_right zero_le_one))⟩

lemma scale (hx : ‖X‖ ≤ r) (ht : |t| ≤ 1) : ‖t • X‖ ≤ r := by
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hx

lemma Window.move (M : Window) (hd : 0 < D) (hx : ‖X‖ ≤ 1)
    (hl : 1-1/((D:ℝ)+1) ≤ t) (hu : t ≤ 1) :
    dist (put X) (put (t • X)) ≤ M.K / D := by
  obtain ⟨ht,he⟩ := factor hd hl hu
  refine (M.write hx (scale hx ht)).trans ?_
  rw [← one_smul ℝ X,smul_smul,mul_one,← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) hx).trans he)
    M.lip.le).trans_eq (mul_one_div ..)

lemma Window.inside (hr : r ≤ 1) (hx : ‖X‖ ≤ r)
    (hm : M.K * r ≤ M.base.d/2) : dist (put X) 1 ≤ M.base.d/2 := by
  have he := M.write (hx.trans hr) (show ‖(0:Space (Edge N))‖ ≤ 1 by simp)
  rw [LocalHaar.put_zero,sub_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hx M.lip.le).trans hm)

end ChargeLimit.OrbitPatch
