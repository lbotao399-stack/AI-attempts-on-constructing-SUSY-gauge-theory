import XuGap.BallSpatial

/-!
# Spacelike pairs of spatial translates of one Hermitian contraction
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ} {r : EnergyCut (G.P 0) P} {he : 0 < e}
    [CompleteSpace H] {R : ℝ} {f : ContDiffBump (0 : ℝ)}

/-- The field generators are local relative to the even smeared operator,
as are the variations of those generators. Only the original operator
and its translation derivatives occur on the first side. -/
structure BallFamily (G : Superalgebra D) (Γ : Module.End ℂ D)
    (f : ContDiffBump (0:ℝ)) (R : ℝ) where
  parity : ChargeParity G Γ
  full : FullPowerDomain (1+G.P 0)
  orbit : Spatial → ObservationOrbit (1+G.P 0)
  cont : ∀ t x, Continuous (fun y => (orbit y).U t x)
  herm : ∀ y, HermitianOrbit (orbit y)
  even : ∀ y, Commute Γ ((orbit y).smear full (timeBump f))
  locality : ∀ x y, R < ‖y-x‖ →
    let X := (orbit x).smear full (timeBump f)
    let Y := (orbit y).smear full (timeBump f)
    (∀ i, Commute (gradedAction (G.P i) false X) Y) ∧
    ∃ fields : Set (Module.End ℂ D), LocalCore fields Y ∧
      ∀ F ∈ fields, SmoothSmear (1+G.P 0) F ∧ Commute X F ∧ ∃ p : Bool,
        (Γ * F = if p then -(F * Γ) else F * Γ) ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → Commute X (gradedAction (G.realQ z) p F)

def BallFamily.read (a : BallFamily G Γ f R) (y : Spatial) :=
  (a.orbit y).smear a.full (timeBump f)

theorem commute_deriv_span {O : Type*} [Ring O] [Algebra ℂ O]
    {X Y : O} {U : Fin 4 → O} (h : ∀ i, Commute (gradedAction (U i) false X) Y)
    (t a b c d : ℂ) :
    Commute (gradedAction (t • (a • U 0 + b • U 1 + c • U 2 + d • U 3)) false X) Y := by
  have e (P L : O) : gradedAction (P+L) false X =
      gradedAction P false X + gradedAction L false X := by
    simp only [gradedAction_even,add_mul,mul_add]
    abel
  simp only [e,gradedAction_scalar]
  exact ((((h 0).smul_left a).add_left ((h 1).smul_left b)).add_left
    ((h 2).smul_left c) |>.add_left ((h 3).smul_left d)).smul_left t

theorem BallFamily.remote (a : BallFamily G Γ f R) (hz : ‖z‖ ≤ 1)
    {x y : Spatial} (hd : R < ‖y-x‖) :
    RemoteSmears (1+G.P 0) Γ (G.realQ z) (a.read x) (a.read y) := by
  obtain ⟨h,fields,l,k⟩ := a.locality x y hd
  constructor
  · refine ⟨fields,l,fun F hf => ?_⟩
    obtain ⟨u,v,p,e,w⟩ := k F hf
    exact ⟨u,v,p,e,w z hz⟩
  rw [G.real_square]
  exact commute_deriv_span h _ _ _ _ _

theorem BallFamily.anti (a : BallFamily G Γ f R) (hz : ‖z‖ ≤ 1)
    {x y : Spatial} (hd : R < ‖y-x‖) (u : D) :
    ⟪gradedAction (G.realQ z) false (a.read x) u,gradedAction (G.realQ z) false (a.read y) u⟫_ℂ +
      ⟪gradedAction (G.realQ z) false (a.read y) u,gradedAction (G.realQ z) false (a.read x) u⟫_ℂ = 0 :=
  (a.parity.core hz).pair ((a.orbit x).hermitian _ (a.herm x) f)
    ((a.orbit y).hermitian _ (a.herm y) f) ((a.orbit x).smooth _ a.parity.power _)
    (a.even x) (a.even y) (a.remote hz hd) u

#print axioms XuGap.commute_deriv_span
#print axioms XuGap.BallFamily.remote
#print axioms XuGap.BallFamily.anti

end XuGap
