import ChargeLimit.Periodic.Plaquette

/-! A mesh gain in the relative Wilson-action error from the exact two-profile identity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq wilsonCost)
variable {p : Plaq N} {x : Lattice N}

lemma diff_sq (j : Fin 4) (s : Bool) (x : Lattice N) :
    Whitney.diff j (Secant.shape N j s) x ^ 2 ≤ latticeSq (mesh N) := by
  rw [← Screening.diff_cost (opposite N) x j]
  cases s
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma lattice_nonneg (N : ℕ+) : 0 ≤ latticeSq (mesh N) := sq_nonneg _

lemma lattice_small (N : ℕ+) : latticeSq (mesh N) ≤ 4 := by
  rw [latticeSq,mul_pow]
  nlinarith [Real.sin_sq_add_cos_sq (mesh N/2),sq_nonneg (Real.cos (mesh N/2))]

lemma circulation_sq (i j : Fin 4) (s : Bool) (p : Plaq N) :
    (circulation (mode i j s N) p 2)^2 ≤ latticeSq (mesh N) := by
  simp only [circulation,mode,Whitney.curl,Pi.sub_apply,Screening.profile_diff]
  split_ifs <;> simp only [sub_self,sub_zero,zero_sub,neg_sq,
    show (0:ℝ)^2 = 0 by norm_num]
  all_goals first | exact lattice_nonneg N | exact diff_sq j s _

def fraction (N : ℕ+) (t : ℝ) := t^2 * latticeSq (mesh N) / 32

lemma turn_bound {u : ℝ} (ht : |t| ≤ 1) (hu : u^2 ≤ latticeSq (mesh N)) :
    |1 - Real.cos (u*t/2) - t^2 * (u^2/8)| ≤ fraction N t * (t^2 * (u^2/8)) := by
  have hs : |u*t/2| ≤ 1 := by
    have hh : |u| ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      exact (hu.trans (lattice_small N)).trans_eq (by norm_num)
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_one (by norm_num)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hh
  rw [show 1 - Real.cos (u*t/2) - t^2 * (u^2/8) =
    -(Real.cos (u*t/2) - (1 - (u*t/2)^2/2)) by ring,abs_neg]
  refine (Real.cos_bound hs).trans ?_
  rw [show |u*t/2|^4 = ((u*t/2)^2)^2 by rw [← sq_abs (u*t/2)]; ring,fraction]
  calc
    _ ≤ t^2 * u^2 / 32 * (t^2 * (u^2/8)) := by
      nlinarith [mul_nonneg (show 0 ≤ u^4 by positivity) (show 0 ≤ t^4 by positivity)]
    _ ≤ _ := by gcongr

end ChargeLimit.VectorLoop.WindowBound
