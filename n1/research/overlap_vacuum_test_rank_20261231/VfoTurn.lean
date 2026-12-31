import VfoOpen
import LatticeDag.XiTransfer

/-!
# Move ordered pair identities through rotations and central inversion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}
open scoped Matrix
variable {g : SL2 × SL2} {R : E4 ≃ₗᵢ[ℝ] E4}

def Action (G : Points) (o : Ops) (g : SL2 × SL2) (R : E4 → E4) : Prop :=
  ∀ (V W : Label) (x : Fin 2 → E4), Injective x →
    G 2 (R ∘ x) ![o.rot g V,o.rot g W] = G 2 x ![V,W]

theorem action (rot : RotationClauses G o) {F : E4 → E4}
    (a : g.1.1 ∈ unitary M2) (c : g.2.1 ∈ unitary M2)
    (h : ∀ x, euc (F x) = g.1.1 * euc x * g.2.1ᵀ) : Action G o g F := by
  intro V W x ix
  have e : (fun j => o.rot g (![V,W] j)) = ![o.rot g V,o.rot g W] := by
    funext j
    fin_cases j <;> rfl
  rw [← e]
  exact rot.covariant 2 _ _ a c x (F ∘ x) ix (fun _ => h _) _

theorem turn_exists (rot : RotationClauses G o) :
    ∃ (g : SL2 × SL2) (R : E4 ≃ₗᵢ[ℝ] E4), Action G o g R ∧ ∀ x, R x 0 = x 1 := by
  obtain ⟨A,C,a,c,F,_,h,k⟩ := LatticeDag.Split.quarter
  obtain ⟨R,t⟩ := WardProof.Turn.isom (A,C) a c
  refine ⟨(A,C),R,action rot a c t,fun x => ?_⟩
  have e : R x = F x := LatticeDag.Xi.euc_inj ((t x).trans (h x).symm)
  rw [e,k]

theorem negative (rot : RotationClauses G o) : Action G o (-1,1) (fun x => -x) := by
  have z : (1 : SL2).1 ∈ unitary M2 := (unitary M2).one_mem
  exact action (g := (-1,1)) (F := fun x => -x) rot LatticeDag.Split.neg_one_unitary
    z LatticeDag.Xi.euc_neg

theorem pull (u : Action G o g R) (V W : Label) (x : Fin 2 → E4) (ix : Injective x) :
    G 2 x ![V,W] = G 2 (R.symm ∘ x) ![o.rot g⁻¹ V,o.rot g⁻¹ W] := by
  have e : R ∘ (R.symm ∘ x) = x := by funext i; simp
  have a := u (o.rot g⁻¹ V) (o.rot g⁻¹ W) (R.symm ∘ x) (R.symm.injective.comp ix)
  rw [e,rot_rot,rot_rot,mul_inv_cancel,map_one] at a
  exact a

#print axioms VacuumTestsFree.Action
#print axioms VacuumTestsFree.action
#print axioms VacuumTestsFree.turn_exists
#print axioms VacuumTestsFree.negative
#print axioms VacuumTestsFree.pull
end VacuumTestsFree
