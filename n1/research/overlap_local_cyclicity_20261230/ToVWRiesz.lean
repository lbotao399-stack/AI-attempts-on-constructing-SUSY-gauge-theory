import ToVWClaim
import FdHeatGain
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A continuous operator from an estimate on a single sharp insertion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues InsertionEstimate FieldReconstruction
namespace SharpCyclic
variable {T : Theory} {B : T.U.BorelCalculus} {A : MatrixForm T}
  {Z : T.L} {f : Test} {s t : ℝ} {R : T.H →L[ℂ] T.H}

def pair (B : T.U.BorelCalculus) (A : MatrixForm T) (Z : T.L) (f : Test)
    (h : 0 < s) (k : 0 < t) : T.H →ₛₗ[starRingEnd ℂ] T.H →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y => conj (A Z f (warm B h x) (warm B k y)))
    (by intros; dsimp only; rw [map_add,map_add,LinearMap.add_apply,map_add])
    (by intros; dsimp only; rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,smul_eq_mul])
    (by intros; dsimp only; rw [map_add,map_add,map_add])
    (by intros; dsimp only; rw [map_smul,map_smulₛₗ,smul_eq_mul,map_mul,starRingEnd_self_apply,
      RingHom.id_apply,smul_eq_mul])

theorem pair_bound (B : T.U.BorelCalculus) (b : SharpBound A) (Z : T.L) (f : Test)
    (h : 0 < s) (k : 0 < t) :
    ∃ D : ℝ, ∀ x y, ‖pair B A Z f h k x y‖ ≤ D * ‖x‖ * ‖y‖ := by
  obtain ⟨N,m,C,P,c,d⟩ := b Z
  obtain ⟨L,l,p⟩ := (smoothing B _ h).2 N
  obtain ⟨M,u,q⟩ := (smoothing B _ k).2 m
  let a := P.sup (schwartzSeminormFamily ℂ E4 ℂ) f
  have r : 0 ≤ a := apply_nonneg _ _
  refine ⟨C * a * L * M,fun x y => ?_⟩
  change ‖conj (A Z f (warm B h x) (warm B k y))‖ ≤ _
  rw [Complex.norm_conj]
  refine (d f _ _).trans ?_
  calc
    _ ≤ C * a * (L * ‖x‖) * (M * ‖y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (p x _ rfl) (mul_nonneg c r))
        (q y _ rfl) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem sandwich_eq (h : 0 < s) (k : 0 < t) :
    Sandwich B A Z f s t R ↔ ∀ x y, ⟪y,R x⟫_ℂ = A Z f (warm B h x) (warm B k y) := by
  constructor
  · exact fun r x y => r x y _ _ rfl rfl
  · intro r x y v w p q
    rw [show v = warm B h x from Subtype.ext p,show w = warm B k y from Subtype.ext q,r]

theorem sandwich_unique (h : 0 < s) (k : 0 < t) {U : T.H →L[ℂ] T.H}
    (r : Sandwich B A Z f s t R) (u : Sandwich B A Z f s t U) : R = U := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [(sandwich_eq h k).mp r x y,(sandwich_eq h k).mp u x y]

theorem sandwich : SandwichClaim := by
  intro T B A b Z f s t h k
  obtain ⟨D,d⟩ := pair_bound B b Z f h k
  let L := (pair B A Z f h k).mkContinuous₂ D d
  let R := InnerProductSpace.continuousLinearMapOfBilin L
  have g : Sandwich B A Z f s t R := by
    apply (sandwich_eq h k).mpr
    intro x y
    rw [← inner_conj_symm]
    unfold R
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
    exact starRingEnd_self_apply _
  exact ⟨R,g,fun _ u => sandwich_unique h k u g⟩

#print axioms SharpCyclic.pair
#print axioms SharpCyclic.pair_bound
#print axioms SharpCyclic.sandwich_eq
#print axioms SharpCyclic.sandwich_unique
#print axioms SharpCyclic.sandwich
end SharpCyclic
