import FdBuildClaim
import FdDomainEnd

/-!
# All weak Hamiltonian powers follow recursively from one time identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

variable {b : MatrixForm T} {A : T.L → Test → T.U.smooth → T.H}

theorem weak_columns (a : ∀ V f v w, b V f v w = ⟪(w : T.H),A V f v⟫_ℂ)
    (t : WeakTime T b) (V : T.L) (f : Test) (v : T.U.smooth) :
    WeakPowers T (A V f v) := by
  intro k
  induction k generalizing f v with
  | zero =>
    exact ⟨A V f v,fun w => by simp [PoincareRep.energy]⟩
  | succ k ih =>
    obtain ⟨u,p⟩ := ih f (T.U.energy 1 v)
    obtain ⟨z,q⟩ := ih (dt 0 f) v
    refine ⟨u + Complex.I • z,fun w => ?_⟩
    have i : T.U.energy (k+1) w = T.U.energy 1 (T.U.energy k w) := by
      simp only [PoincareRep.energy,pow_succ',pow_zero,Module.End.mul_apply,Module.End.one_apply]
    rw [i,← a,t,a,a,p,q,inner_add_right,inner_smul_right]

theorem smooth_columns (B : T.U.BorelCalculus)
    (a : ∀ V f v w, b V f v w = ⟪(w : T.H),A V f v⟫_ℂ) (t : WeakTime T b) :
    ∃ F : T.L → Test → T.U.smooth → T.U.smooth, ∀ V f v w, b V f v w =
      ⟪(w : T.H),(F V f v : T.H)⟫_ℂ := by
  exact ⟨fun V f v => ⟨A V f v,(weak_powers B _).mp (weak_columns a t V f v)⟩,a⟩

theorem energy_rule {F : OperatorField T} (r : Represents T b F) (t : WeakTime T b) :
    EnergyRule T F := by
  intro V f v
  refine Move.ext_weak T.U fun w => ?_
  rw [← graph_symm,← r,t,r,r,Submodule.coe_add,Submodule.coe_smul_of_tower,
    inner_add_right,inner_smul_right]

#print axioms FieldReconstruction.weak_columns
#print axioms FieldReconstruction.smooth_columns
#print axioms FieldReconstruction.energy_rule
end FieldReconstruction
