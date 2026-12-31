import TargetProductReadings.OnePoint
import TargetProductReadings.EvenWords

/-! All single-site smeared expectations vanish on the specified centered family. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

theorem physical_single (r : Regulator) (hc : IsCutoff c) (h : CenteredAt r.size c)
    (l : Fin 1 → Paper.Field) (f : Fin 1 → Space → ℂ) :
    physicalWord r c l f = 0 := by
  by_cases he : wordSign l = 1
  · have he' : gradeSign (l 0) = 1 := by simpa [wordSign,Fin.prod_univ_succ] using he
    unfold physicalWord
    have e : insertions (N := r.size) r.mesh r.Z l (covered (lengthOf r) l f) =
        smear (N := r.size) r.mesh r.Z (l 0) (covered (lengthOf r) l f 0) := by
      funext U
      simp [insertions,List.ofFn_succ]
    rw [e]
    cases h0 : l 0 with
    | bilinear u => exact smeared_centered r hc h u _
    | strength ρ σ α => norm_num [h0,gradeSign] at he'
  · exact odd_physical r c l he f

def CenteredPath (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop :=
  ∀ᶠ n in atTop, CenteredAt (R n).size c

theorem Centering.path {B : ℕ+} (h : Centering B c)
    (hR : ∀ᶠ n in atTop, ∃ M : ℕ+, (R n).size = M*2*B) :
    CenteredPath c R :=
  hR.mono (fun _ hn => h.2 _ hn)

theorem singleton_limit (hc : IsCutoff c) (h : CenteredPath c R)
    (l : Fin 1 → Paper.Field) (f : Fin 1 → Space → ℂ) :
    Tendsto (fun n => physicalWord (R n) c l f) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (h.mono fun n hn => (physical_single (R n) hc hn l f).symm)

end
end TargetReconstruction.UniformOrder
