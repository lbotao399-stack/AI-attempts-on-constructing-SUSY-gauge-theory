import LatticeCharacter.Current
import LatticeCharacter.Rotation

/-! The inversion and the odd projection respect the very same null space. Representatives need not be chosen coherently. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Symmetry
open LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Action LatticeDag.Xi
open Recon.Quarter LatticeSymm
namespace LatticeCharacter

variable {P : Programme} {E : Euclid P} {s : Selection P.R}

theorem quarter_respects (lr : LatticeRotations E)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) {a b : Fin 4} (ab : a ≠ b)
    {V W : Label} (h : (P.limit s).read V = (P.limit s).read W) :
    (P.limit s).read (lquarter a b V) = (P.limit s).read (lquarter a b W) := by
  obtain ⟨κ,k⟩ := exists_lift ab
  have e (U) := (null_iff B _ _).mp (lr.quarter s _ _ ab κ k U)
  rw [e,e,← B.rot,← B.rot,h]

theorem lift_respects (lr : LatticeRotations E)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) {V W : Label}
    (h : (P.limit s).read V = (P.limit s).read W) :
    (P.limit s).read (liftAll V) = (P.limit s).read (liftAll W) := by
  have x := @quarter_respects P E s lr B 1 0 (by decide)
  have y := @quarter_respects P E s lr B 3 2 (by decide)
  exact y (y (x (x h)))

theorem odd_lift {R : Type*} [AddCommGroup R] [Module ℂ R] (f : Label →ₗ[ℂ] R)
    (eq : ∀ V W, f V = f W → f (lQuarter V) = f (lQuarter W))
    {V W : Label} (e : f V = f W) (o : lpar W = -W) (d : V ∈ Label.dim 7) :
    ∃ U ∈ Label.dim 7, lpar U = -U ∧ f U = f W := by
  refine ⟨(1/2 : ℂ) • (V-lpar V),Submodule.smul_mem _ _ (sub_mem d (lpar_dim d)),?_,?_⟩
  · rw [map_smul,map_sub,lpar_lpar,← neg_sub V,smul_neg]
  · have k : f (lpar V) = f (lpar W) := by
      rw [← square,← square]
      exact eq _ _ (eq _ _ e)
    rw [map_smul,map_sub,e,k,o,map_neg,sub_neg_eq_add,← two_smul ℂ,smul_smul]
    norm_num

end LatticeCharacter

#print axioms LatticeCharacter.quarter_respects
#print axioms LatticeCharacter.lift_respects
#print axioms LatticeCharacter.odd_lift
