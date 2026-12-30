import FdClaim
import CoreSequence

/-!
# Energy graph convergence, translation and field insertion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem core : CoreClaim := by
  intro T W h d v
  obtain ⟨u,j,k⟩ := LocalCore.sequence T.U W h d v
  exact ⟨u,j,fun n => k _ (LocalCore.energy_mem T.U n)⟩

theorem bound (b : EnergyBound T) : Bound T := by
  intro V
  obtain ⟨N,r⟩ := b V
  obtain ⟨C,s,d⟩ := r 0
  refine ⟨N,C,s,fun f v => ?_⟩
  simpa only [PoincareRep.energy,pow_zero,Module.End.one_apply,zero_add] using d f v

theorem hilbert {u : ℕ → T.U.smooth} {v : T.U.smooth} (j : Converges T u v) :
    Tendsto (fun n => (u n : T.H)) atTop (𝓝 (v : T.H)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [PoincareRep.energy,pow_zero,Module.End.one_apply,Submodule.coe_sub,
    norm_sub_rev (v : T.H)] using j 0

theorem translated {u : ℕ → T.U.smooth} {v : T.U.smooth} (j : Converges T u v) (y : E4) :
    Converges T (fun n => T.U.move y (u n)) (T.U.move y v) := by
  intro k
  have a (n : ℕ) : T.U.move y v - T.U.move y (u n) = T.U.move y (v - u n) :=
    Subtype.ext (map_sub (T.U.trans y) (v : T.H) (u n : T.H)).symm
  simp_rw [a,LocalCore.intertwine T.U _ (LocalCore.energy_mem T.U k),
    LinearIsometryEquiv.norm_map]
  exact j k

theorem inserted (b : Bound T) {u : ℕ → T.U.smooth} {v : T.U.smooth}
    (j : Converges T u v) (V : T.L) (f : Test) :
    Tendsto (fun n => (T.field V f (u n) : T.H)) atTop (𝓝 (T.field V f v : T.H)) := by
  obtain ⟨N,C,s,d⟩ := b V
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have q := (j N).const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f)
  rw [mul_zero] at q
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) q
  rw [norm_sub_rev,← Submodule.coe_sub,← map_sub]
  exact d _ _

#print axioms FieldReconstruction.core
#print axioms FieldReconstruction.bound
#print axioms FieldReconstruction.hilbert
#print axioms FieldReconstruction.translated
#print axioms FieldReconstruction.inserted
end FieldReconstruction
