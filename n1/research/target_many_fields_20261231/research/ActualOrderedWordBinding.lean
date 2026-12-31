import FlatGaussianOrdered

/-! Apply the checked original finite ordered coefficient formula to the
actual owner's linked Majorana kernel, with the one fixed top orientation.
The Gaussian is the actual undivided finite polynomial, including singular
D, and all word slots stay in their original order. -/
namespace Step17Source.Occupied.Orientation
noncomputable section
open Matrix Complex MeasureTheory
open scoped BigOperators
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.Flat (Ext Vec)
open XuGap.ActualFiniteSU2OverlapU01 (slotCount slotOrder orderedMatrix fieldWord majoranaMatrix masslessTuning)
variable (N : ℕ+)

def flatRows : (Paper.Component N → ℂ) →ₗ[ℂ] Vec (slotCount N.val) where
  toFun v i := v ((originalOrder N).symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatExterior : Paper.Grassmann N →ₐ[ℂ] Ext (slotCount N.val) :=
  ExteriorAlgebra.map (flatRows N)

def flatMatrix (M : Paper.FieldOp N) : Matrix (Fin (slotCount N.val)) (Fin (slotCount N.val)) ℂ :=
  M.submatrix (originalOrder N).symm (originalOrder N).symm

theorem flat_ιMulti {k : ℕ} (f : Fin k → Paper.Component N → ℂ) :
    flatExterior N (ExteriorAlgebra.ιMulti ℂ k f) =
      ExteriorAlgebra.ιMulti ℂ k (fun j => flatRows N (f j)) := by
  rw [flatExterior,ExteriorAlgebra.map_apply_ιMulti]
  rfl

@[simp] theorem flat_gluino (p : Paper.Component N) :
    flatExterior N (Paper.gluino p) = Flat.letter (originalOrder N p) := by
  unfold flatExterior Paper.gluino Flat.letter Flat.basisV
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  change (Pi.single p (1:ℂ) : Paper.Component N → ℂ) ((originalOrder N).symm j) =
    (Pi.single (originalOrder N p) (1:ℂ) : Fin (slotCount N.val) → ℂ) j
  simp only [Pi.single_apply]
  congr 1
  apply propext
  exact ⟨fun e => by rw [← e,Equiv.apply_symm_apply],fun e => by rw [e,Equiv.symm_apply_apply]⟩

theorem flatten_berezin :
    originalBerezin N = (Flat.berezin (slotCount N.val)).comp (flatExterior N).toLinearMap := by
  apply ExteriorAlgebra.lhom_ext
  intro k
  ext v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,flat_ιMulti]
  by_cases h:k=slotCount N.val
  · subst k
    rw [Flat.berezin_top]
    unfold originalBerezin
    rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos (card_slots N)]
    change (Pi.basisFun ℂ (Paper.Component N)).det (v ∘ (originalOrder N)) =
      Matrix.det (fun j => flatRows N (v j))
    rw [Pi.basisFun_det_apply,← Matrix.det_submatrix_equiv_self (originalOrder N).symm]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply,Function.comp_apply,flatRows]
  · rw [Flat.berezin_other_degree _ _ h]
    unfold originalBerezin
    rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg (by rw [card_slots N]; exact Ne.symm h)]
    rfl

theorem flatten_form (M : Paper.FieldOp N) :
    flatExterior N (Paper.form M) = Flat.gaussianQ (flatMatrix N M) := by
  unfold Paper.form Flat.gaussianQ Flat.quadraticSum
  simp only [map_smul,map_sum,map_mul]
  congr 1
  rw [Fintype.sum_prod_type (α₁:=Fin (slotCount N.val)) (α₂:=Fin (slotCount N.val))]
  apply Fintype.sum_equiv (originalOrder N)
  intro p
  apply Fintype.sum_equiv (originalOrder N)
  intro q
  change M p q • (flatExterior N (Paper.gluino p) * flatExterior N (Paper.gluino q)) = _
  simp [flatMatrix]

theorem flatten_gaussian (M : Paper.FieldOp N) :
    flatExterior N (Paper.gaussian M) = Flat.gaussianExp (flatMatrix N M) (slotCount N.val) := by
  change flatExterior N (Paper.gaussianOn M) = _
  unfold Paper.gaussianOn Flat.gaussianExp
  rw [card_slots N,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_pow,flatten_form]

/-- The full even Gaussian commutes with the inserted exterior word.
Reuses exact owner form_even (the same lemma inside Paper.Supervariation). -/
theorem target_gaussian_commute (M : Paper.FieldOp N) (w : Paper.Grassmann N) :
    Paper.gaussian M * w = w * Paper.gaussian M := by
  change Paper.gaussianOn M * w = w * Paper.gaussianOn M
  refine (Subalgebra.mem_center_iff.mp (?_ : Paper.gaussianOn M ∈ Subalgebra.center ℂ (Paper.Grassmann N)) w).symm
  unfold Paper.gaussianOn
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Paper.form_even M) j) _

/-- Every ordered word degree, including excessive or wrong parity grades,
on the actual owner's algebra with arbitrary matrix M (no inverse). -/
theorem ordered_word_all_degrees (M : Paper.FieldOp N) {k : ℕ}
    (f : Fin k → Paper.Component N → ℂ) :
    Paper.berezin (Paper.gaussian M * ExteriorAlgebra.ιMulti ℂ k f) =
      orientationSign N * XuGap.ActualFiniteSU2OverlapU01.orderedWord (slotCount N.val) k
        (flatMatrix N M) (fun j => flatRows N (f j)) := by
  rw [berezin_orientation,LinearMap.smul_apply,smul_eq_mul,flatten_berezin,
    LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,flatten_gaussian,flat_ιMulti]
  -- Historical finite word places the even Gaussian on the right.
  -- Move it first on the actual owner algebra, then map.
  have e := congrArg (flatExterior N) (target_gaussian_commute N M (ExteriorAlgebra.ιMulti ℂ k f))
  rw [map_mul,map_mul,flatten_gaussian,flat_ιMulti] at e
  rw [e]
  congr 1
  exact Flat.gaussian_read_full (flatMatrix N M) (fun j => flatRows N (f j))

def targetRows {k : ℕ} (f : Fin k → SourceSlot N → ℂ) :
    Fin k → Paper.Component N → ℂ :=
  fun j p => f j ((slotEquiv N (targetCut N)).symm p)

theorem flat_targetRows {k : ℕ} (f : Fin k → SourceSlot N → ℂ) :
    (fun j => flatRows N (targetRows N f j)) = fun j i => f j ((slotOrder N.val).symm i) := by
  funext j i
  change f j ((slotEquiv N (targetCut N)).symm ((slotEquiv N (targetCut N)) ((slotOrder N.val).symm i))) = _
  rw [Equiv.symm_apply_apply]

theorem flat_linked_kernel (U : Paper.GaugeField (N*2)) (h : Paper.Regular (Paper.fermionLinks U)) :
    flatMatrix N (Step17Source.Bilinear.originalKernel U) =
      orderedMatrix (majoranaMatrix (linkedConfig N U) masslessTuning) := by
  rw [← linked_kernel_equal N U h]
  ext i j
  unfold flatMatrix orderedMatrix
  rw [Matrix.submatrix_apply]
  change reindexOp N (targetCut N) (majoranaMatrix (linkedConfig N U) masslessTuning)
    ((slotEquiv N (targetCut N)) ((slotOrder N.val).symm i))
    ((slotEquiv N (targetCut N)) ((slotOrder N.val).symm j)) = _
  rw [reindex_entry]

/-- Exact kernel and original U01 raw word identity on actual fine support.
The coefficient scale depends only on N and the fixed physical ordering. -/
theorem actual_raw_word (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    {k : ℕ} (f : Fin k → SourceSlot N → ℂ) :
    Paper.berezin (Paper.gaussian (Step17Source.Bilinear.originalKernel U) *
      ExteriorAlgebra.ιMulti ℂ k (targetRows N f)) =
      orientationSign N * fieldWord (linkedConfig N U) masslessTuning k f := by
  rw [ordered_word_all_degrees,flat_targetRows,flat_linked_kernel N U ((Paper.wilsonFamily N β hc).regular U hw)]
  rfl

theorem actual_raw_vacuum (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) :
    Paper.berezin (Paper.gaussian (Step17Source.Bilinear.originalKernel U)) =
      orientationSign N * XuGap.ActualFiniteSU2OverlapU01.vacuum (linkedConfig N U) masslessTuning := by
  have h := actual_raw_word N β hc U hw (k:=0) (fun j => Fin.elim0 j)
  rw [XuGap.ActualFiniteSU2OverlapU01.fieldWord_empty] at h
  simpa [ExteriorAlgebra.ιMulti_apply] using h

end
end Step17Source.Occupied.Orientation

#print axioms Step17Source.Occupied.Orientation.flat_ιMulti
#print axioms Step17Source.Occupied.Orientation.flat_gluino
#print axioms Step17Source.Occupied.Orientation.flatten_berezin
#print axioms Step17Source.Occupied.Orientation.flatten_form
#print axioms Step17Source.Occupied.Orientation.flatten_gaussian
#print axioms Step17Source.Occupied.Orientation.target_gaussian_commute
#print axioms Step17Source.Occupied.Orientation.ordered_word_all_degrees
#print axioms Step17Source.Occupied.Orientation.flat_targetRows
#print axioms Step17Source.Occupied.Orientation.flat_linked_kernel
#print axioms Step17Source.Occupied.Orientation.actual_raw_word
#print axioms Step17Source.Occupied.Orientation.actual_raw_vacuum
