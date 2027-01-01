import TargetReconstruction.TargetLabels.Wightman
import TargetProductReadings.SimpleData
import TargetProductReadings.Parity

/-! The central Spin(4) rotation fixes the points and acts on each actual label by its parity. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

theorem sign_forces_zero {w a : ℂ} (hw : w ≠ 1) (h : w * a = a) : a = 0 := by
  have hz : (w-1) * a = 0 := by rw [sub_mul,h,one_mul,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hw)

theorem label_grade (h : TargetLabels o o' j) (l : Paper.Field) :
    o.par (j (TargetReconstruction.unit l)) = gradeSign l • j (TargetReconstruction.unit l) := by
  cases l with
  | bilinear u =>
    rw [gradeSign,one_smul]
    exact (h.rot _ _).symm.trans (congrArg j (par_bilinear h.target u))
  | strength ρ σ α =>
    rw [gradeSign,neg_one_smul]
    exact (h.rot _ _).symm.trans ((congrArg j (par_strength h.target ρ σ α)).trans (map_neg j _))

theorem spin_flip (E : Euclidean o G) (k : ℕ) (y : Sites k) (h : Function.Injective y)
    (v : Fin k → V) : G k y (fun i => o.par (v i)) = G k y v := by
  have hu : (-1 : SL2).val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    simp [Matrix.mem_unitaryGroup_iff]
  exact E.rotation k (-1) (-1) hu hu y y h (fun i => by simp) v

theorem odd_points (E : Euclidean o G) (H : TargetLabels o o' j) (hw : wordSign l ≠ 1)
    {y : Sites k} (hy : Function.Injective y) :
    G k y (fun i => j (TargetReconstruction.unit (l i))) = 0 := by
  have h := spin_flip E k y hy (fun i => j (TargetReconstruction.unit (l i)))
  simp only [label_grade H] at h
  rw [(G k y).map_smul_univ (fun i => gradeSign (l i))
    (fun i => j (TargetReconstruction.unit (l i))),smul_eq_mul] at h
  exact sign_forces_zero hw h

end
end TargetReconstruction.UniformOrder
