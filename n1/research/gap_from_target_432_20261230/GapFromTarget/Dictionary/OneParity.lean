import GapFromTarget.Dictionary.Data
noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}

private theorem strength_odd {o' : Ops (Field → ℂ)} (hl : TargetReconstruction.ForTarget o')
    (ρ σ α : Fin 4) : o'.par (unit (.strength ρ σ α)) = -unit (.strength ρ σ α) := by
  have cm : TargetReconstruction.IsConj (-1) (-1) := by
    unfold TargetReconstruction.IsConj
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have cp : TargetReconstruction.IsConj 1 1 := by
    unfold TargetReconstruction.IsConj
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have u := hl.rot 1 1 cp (.strength ρ σ α)
  change o'.rot 1 (unit _) = _ at u
  rw [map_one, Module.End.one_apply] at u
  have L : Paper.lorentz (-1) = Paper.lorentz 1 := by
    ext i j; simp [Paper.lorentz]
  have M : Paper.spinor (-1) = -Paper.spinor 1 := by
    unfold Paper.spinor
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.neg_apply, inv_neg_one, inv_one, SpecialLinearGroup.coe_neg, conjTranspose_neg]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [fromBlocks]
  unfold Ops.par
  rw [show o'.rot (-1,-1) (unit (.strength ρ σ α)) = _ from hl.rot _ _ cm _, u]
  funext m
  cases m <;> simp [Paper.covariance, L, M]

theorem current_odd (j : (Field → ℂ) →ₗ[ℂ] V) {o' : Ops (Field → ℂ)} (hl : TargetLabels o o' j)
    (z y : ℂ) (a : Fin 4) :
    o.par (j (current z y 3 a)) = -j (current z y 3 a) ∧
    o.par (o.star (j (current z y 3 a))) = -o.star (j (current z y 3 a)) := by
  have odd (f : Field → ℂ) (hf : ∀ u, f (.bilinear u) = 0) : o'.par f = -f := by
    rw [pi_eq_sum_univ' f, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases l with
    | bilinear u => simp [hf]
    | strength i k b =>
      rw [map_smul, show o'.par (Pi.single _ 1) = _ from strength_odd hl.target i k b, smul_neg]
  have os (i k b) : o'.par (o'.star (unit (.strength i k b))) =
      -o'.star (unit (.strength i k b)) := by
    apply odd
    intro u
    rw [unit, hl.target.star]
    rfl
  rw [← hl.star]
  constructor
  · rw [Ops.par, ← hl.rot, ← map_neg]
    apply congrArg j
    change o'.par _ = _
    simp only [current, map_sum, map_smul, strength_odd hl.target, smul_neg, Finset.sum_neg_distrib]
  · rw [Ops.par, ← hl.rot, ← map_neg]
    apply congrArg j
    change o'.par _ = _
    simp only [current, map_sum, map_smulₛₗ, RingHom.id_apply, os, smul_neg, Finset.sum_neg_distrib]

end GapFromTarget.Dictionary.Sector
