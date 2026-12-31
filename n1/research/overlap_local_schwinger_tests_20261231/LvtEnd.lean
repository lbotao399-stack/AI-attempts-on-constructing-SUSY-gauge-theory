import LvtAllClaim
import LvtExtend

/-!
# A local zero gives all zero-integral readings and the centered null criterion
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
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem all_atoms (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (e : ∀ y : E4, 0 < y 0 → atOne (M := M) A V y = atOne (M := M) A V x)
    (w : Window) (y : E4) :
    atom κ 1 w (M.read V) M.T.Ω y = atOne (M := M) A V x := by
  let s := site w y
  have k := one_field b hk a zero_lt_one V s
  have u : first 1 s = fun _ => s.x + s.t • e0 := by funext j; exact one_smul _ _
  rw [u] at k
  unfold atom
  rw [show PointProfiles.fourth 1 = 1 by simp [PointProfiles.fourth],one_smul]
  exact k.trans (e _ (by simp [e0,s.spatial,s.pos]))

theorem all_tests : GlobalClaim := by
  intro w O op ne inc S G o M pt b V
  refine ⟨fun h => ?_,fun t f _ => t f⟩
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors M.T (PointProfiles.core b.fields b.relativity.spectrum) κ hk.1
  obtain ⟨x,hx⟩ := ne
  have q (y : E4) (hy : 0 < y 0) : atOne (M := M) A V y = atOne (M := M) A V x :=
    extend a op hx (w.pos.trans (inc hx).1) (fun _ j => nearby pt b hk a op inc h j hx) hy
  intro v f
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  obtain ⟨g,c⟩ := lifts hk f
  rw [diagonal pt b hk.1 a c,inner_self_eq_zero]
  refine ext_inner_left ℂ fun u => ?_
  rw [field_average b.fields b.relativity.spectrum hk.1 c zero_lt_one
    (M.read V) b.fields.vacuum_trans u,inner_zero_right]
  have z : (∫ j, f.f j) = 0 := f.mass
  simp only [all_atoms b hk.1 a q,integral_mul_const,z,zero_mul]

theorem local_null : LocalClaim := by
  intro w O op ne inc S G o M pt tr rot rf b uniq V z
  exact (all_tests op ne inc pt b).trans (recognize pt tr rot rf b uniq z)

#print axioms LocalVacuumTests.all_atoms
#print axioms LocalVacuumTests.all_tests
#print axioms LocalVacuumTests.local_null
end LocalVacuumTests
