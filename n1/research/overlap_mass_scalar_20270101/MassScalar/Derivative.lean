import MassScalar.Defect

/-! The mixed algebra turns the entire action defect into a stationary label. -/

noncomputable section

open Filter Topology Set Function
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.NameList LatticeDag.Action
namespace MassScalar

variable {T : Theory}

theorem stationary (cs : CurrentSpinT T) (cv : CurrentVariationsT T) (sp : ChargeSpinT T)
    (m : MirrorT T) (sv : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V)))
    (r : ∀ (A B : SL2) V, T.star (T.rot (conjM B, conjM A) V) = T.rot (A,B) (T.star V))
    (al : LabelAlgebraT T) (a : 0 < T.a) (A B : SL2) (j k μ) :
    T.der μ (defect T A B j k) = 0 := by
  refine comp_eq (X := fun ν => T.der ν (defect T A B j k)) (Y := fun _ => 0) (fun b c => ?_) μ
  have d := al.mixed b c (defect T A B j k)
  rw [killed cs cv sp, killed_bar cs cv sp m sv r, map_zero, map_zero, add_zero] at d
  have e := (smul_eq_zero.mp d.symm).resolve_left (Complex.ofReal_ne_zero.mpr a.ne')
  simpa only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, smul_zero,
    Finset.sum_const_zero] using e

end MassScalar

#print axioms MassScalar.stationary
