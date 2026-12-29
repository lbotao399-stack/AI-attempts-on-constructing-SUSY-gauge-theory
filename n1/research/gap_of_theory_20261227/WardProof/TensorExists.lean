import GoT.Stmt.RotationCovariance
import WardLib.SpinTable
import WardDag.TensorExists

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.WardProof.TensorExists
open Ward WardLib
variable {T : Theory}

def row : XuGap.SpinSlots 1 (4 + 1) →ₗ[ℂ] (Fin 5 → ℂ) := LinearMap.funLeft ℂ ℂ fun k => (0, k)

def labL (T : Theory) : T.L →ₗ[ℂ] Lab T := (Submodule.mkQ _).comp (LinearMap.inl ℂ T.L ℂ)

theorem row_mono (d : XuGap.WeylPair) : row (XuGap.dottedMonomial 4 d) = mono 4 d := rfl

theorem neg_mono (d : Fin 2 → ℂ) : mono 4 (-d) = mono 4 d := by
  ext i
  fin_cases i <;> simp [mono] <;> ring

end GoT.WardProof.TensorExists

namespace GoT
open Ward WardProof.TensorExists in
theorem WardProof.TensorExists (_ : Stmt.RotationCovariance) : Ward.TensorExists := fun T h M Fr => by
  obtain ⟨B, hB, eB, diag, uni⟩ := M.top
  have hd (D : SL2) : T.rot (1, D) B = B := by
    have := diag 1 1 (by ext i j; fin_cases i <;> fin_cases j <;> simp) D
    simpa using this
  obtain ⟨τ, -, rot, top⟩ := WardLib.SpinTable.table h hB ⟨fun z A hA => diag z A hA 1, uni⟩ hd
  have even (x : XuGap.SpinSlots 1 (4 + 1)) : T.par (τ (row x)) = τ (row x) := by
    suffices T.par ∘ₗ τ ∘ₗ row = τ ∘ₗ row from LinearMap.congr_fun this x
    refine LinearMap.ext_on_range (v := XuGap.dottedMonomial 4) ?_ fun d => ?_
    · refine eq_top_iff.mpr fun X _ => ?_
      obtain ⟨y, -, k⟩ := XuGap.extremal_finite 1 (4 + 1) isOpen_univ Set.univ_nonempty
      obtain ⟨c, rfl⟩ := k X
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨conj (XuGap.spinLine (y i)), ?_⟩)
      exact XuGap.dottedMonomial_line 4 (y i)
    · change T.par (τ (row _)) = τ (row _)
      rw [row_mono, Theory.par, rot]
      have : ((-1 : SL2).1 *ᵥ d) = -d := by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this, neg_mono]
  refine ⟨{ table := labL T ∘ₗ τ ∘ₗ row, anchor := ?_, even := fun v => ?_, rotate := fun A d => ?_ }⟩
  · change lab T (τ (row _)) 0 = _
    have : XuGap.spinUnit 0 = ![1, 0] := by ext i; fin_cases i <;> simp [XuGap.spinUnit]
    rw [row_mono, this, top, eB]
  · refine Fr.P.even ?_
    change Fr.P.sign (lab T (τ (row v)) 0) = lab T (τ (row v)) 0
    rw [Fr.sign, even]
  · change Fr.R.act A (lab T (τ (row _)) 0) = lab T (τ (row _)) 0
    rw [Fr.act A (SpecialLinearGroup.map (starRingEnd ℂ) A) _ _ rfl, row_mono, row_mono, rot]
    have : A.1 *ᵥ d = XuGap.dottedMap (Fr.B.matrix A) d := by
      change _ = conj (Fr.B.matrix A (conj d))
      rw [Fr.matrix]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]
end GoT
