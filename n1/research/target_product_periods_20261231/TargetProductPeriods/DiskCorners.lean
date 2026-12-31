import TargetProductPeriods.ApproxDisk
import TargetProductPeriods.NormForm

/-! A finite difference preserves inner convergence, including its bound on the limiting value. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem disk_corners {m : ℕ} (u v : Factors k) {B : ℝ}
    (h : ∀ t, Disk (rowSamples A m (corner u v t)) B) :
    Disk (rowSamples A m (u - v)) ((2:ℝ)^k * B) := by
  choose z hz hb using h
  let S := (Finset.univ : Finset (Fin k)).powerset
  refine ⟨∑ t ∈ S, ((-1:ℂ)^t.card) * z t,?_,?_⟩
  · have he : rowSamples A m (u-v) = fun n =>
        ∑ t ∈ S, ((-1:ℂ)^t.card) * rowSamples A m (corner u v t) n := by
      funext n
      rw [rowSamples,corners,map_sum]
      simp only [S,rowSamples,map_smul,smul_eq_mul]
    rw [he]
    exact tendsto_finsetSum _ fun t _ => (hz t).const_mul _
  · refine (norm_sum_le _ _).trans ?_
    have ht := Finset.sum_le_sum (s := S) (fun t _ =>
      show ‖(-1:ℂ)^t.card * z t‖ ≤ B by simpa [norm_pow] using hb t)
    simpa [S,Finset.card_powerset] using ht

theorem disk_up {m : ℕ} {u : Factors k} {a C : ℝ} (ha : 0 < a)
    (hb : Disk (rowSamples A m ((a : ℂ)⁻¹ • u)) C) :
    Disk (rowSamples A m u) (a^k * C) := by
  have hu := hb.scale ((a:ℂ)^k)
  rw [norm_pow,Complex.norm_of_nonneg ha.le,← samples_scale,smul_inv_smul₀
    (show (a:ℂ) ≠ 0 from by exact_mod_cast ha.ne')] at hu
  exact hu

end
end TargetReconstruction.UniformOrder
