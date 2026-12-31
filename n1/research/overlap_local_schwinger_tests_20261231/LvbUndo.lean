import LvbShrink

/-!
# Division by a nonzero scalar restores arbitrary local tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}
open PointProfiles Recon
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}
variable {d : ℕ}

theorem undo {f u : Probe w} {c : ℂ} (ne : c ≠ 0) (hu : u.f = c • f.f)
    (h : R.S 2 (pairLabels R.o V V) (twice 1 u) = 0) :
    R.S 2 (pairLabels R.o V V) (twice 1 f) = 0 := by
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors R.M.T
    (PointProfiles.core R.built.fields R.built.relativity.spectrum) κ hk.1
  obtain ⟨g,hg⟩ := lifts hk f
  have k : Lift κ u (c • g) := by
    letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
    intro l
    rw [map_smul,hg l,hu]
    simp only [SchwartzMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [diagonal R.points R.built hk.1 a k,inner_self_eq_zero,
    ← zoom_apply zero_lt_one,map_smul] at h
  rw [diagonal R.points R.built hk.1 a hg,inner_self_eq_zero,← zoom_apply zero_lt_one]
  change fieldMap R.built.fields (R.M.read V) R.M.T.Ω (c • zoom zero_lt_one g) = 0 at h
  rw [map_smul,smul_eq_zero] at h
  exact h.resolve_left ne

theorem criterion (op : IsOpen O) (ne : O.Nonempty) (inc : O ⊆ inside w)
    (d : ℕ) (h : Model R J) (V : Label.dim n) :
    (∀ f : Probe w, Admissible O d f →
      R.S 2 (pairLabels R.o (J V) (J V)) (twice 1 f) = 0) ↔ J V ∈ FieldNodes.null R.G := by
  obtain ⟨tr,rot,rf,z⟩ := h
  rw [← local_null op ne inc R.points tr rot rf R.built R.unique (z V)]
  refine ⟨fun e f sf => ?_,fun e f sf => e f sf.1⟩
  obtain ⟨u,c,hc,hu,t⟩ := shrink d f sf
  exact undo hc hu (e u t)

#print axioms LocalVacuumTests.undo
#print axioms LocalVacuumTests.criterion
end LocalVacuumTests
