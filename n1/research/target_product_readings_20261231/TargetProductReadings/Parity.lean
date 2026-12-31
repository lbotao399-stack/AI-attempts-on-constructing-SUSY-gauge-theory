import TargetProductReadings.FineLaw

/-! The top exterior coefficient and the actual Gaussian are invariant under global gluino sign. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

def gradeSign : Paper.Field → ℂ
  | .bilinear _ => 1
  | .strength _ _ _ => -1

def wordSign (l : Fin k → Paper.Field) : ℂ := ∏ i, gradeSign (l i)

def flipGrass (N : ℕ+) : Grassmann N →ₐ[ℂ] Grassmann N :=
  Paper.subst (-1 : Matrix (Component N) (Component N) ℂ)

theorem flip_generator (p : Component N) : flipGrass N (gluino p) = -gluino p := by
  change Paper.subst _ (gen p) = -gen p
  rw [subst_gen]
  simp [Matrix.one_apply,ite_smul]

theorem flip_gaussian (M : FieldOp N) : flipGrass N (gaussian M) = gaussian M := by
  simp only [gaussian,map_sum,map_smul,map_pow,map_mul,flip_generator,neg_mul_neg]

theorem sign_det (N : ℕ+) :
    (-1 : Matrix (Component N) (Component N) ℂ).det = 1 := by
  have he : Even (Fintype.card (Component N)) := by
    simp only [Component,Fintype.card_prod,Fintype.card_fin]
    exact Even.mul_left (Even.mul_right (by decide : Even 4) _) _
  rw [Matrix.det_neg,Matrix.det_one,he.neg_one_pow,one_mul]

theorem flip_top (x : Grassmann N) : berezin (flipGrass N x) = berezin x := by
  change berezinOn (Paper.subst _ x) = berezinOn x
  rw [berezin_subst,sign_det,one_mul]

end
end TargetReconstruction.UniformOrder
