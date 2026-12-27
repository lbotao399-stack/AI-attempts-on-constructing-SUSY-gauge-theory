import XuGap.ConeResolution

/-!
# Both supercharge actions on the part orthogonal to timelike momentum
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {r : EnergyCut (G.P 0) B}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {E : ℝ}

/-- The two parity components of each compressed field implement the
graded variations. The sum is taken only after each signed action. -/
structure BandActions (F : PointMultiplet G V τ) (r : EnergyCut (G.P 0) B)
    (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H) (E : ℝ) where
  part : Bool → V →ₗ[ℂ] H →L[ℂ] H
  split : ∀ v, X v E = part false v + part true v
  Q : ∀ i v p, part (!p) (F.Q i v) = bandAct (G.bandQ r i E) p (part p v)
  bar : ∀ i v p, part (!p) (F.bar i v) = bandAct (G.bandBar r i E) p (part p v)

def coneRead (P : H →L[ℂ] H) (Ω : H) (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H) (E : ℝ) :
    V →ₗ[ℂ] H where
  toFun v := X v E Ω - P (X v E Ω)
  map_add' u v := by simp [map_add]; abel
  map_smul' c v := by simp [map_smul,smul_sub]

theorem bandAct_on_vacuum {Q : H →L[ℂ] H} {Ω : H} (h : Q Ω = 0)
    (p : Bool) (U : H →L[ℂ] H) : bandAct Q p U Ω = descentPhase • Q (U Ω) := by
  change rotatedAction Q p U Ω = _
  cases p <;> simp [rotatedAction,gradedAction_even,gradedAction_odd,h]

theorem cone_action {Q : H →L[ℂ] H} {Ω : H} {T : H →L[ℂ] H} {A : Module.End ℂ V}
    (hq : Q Ω = 0) (hc : Commute T Q) (U : Bool → V →ₗ[ℂ] H →L[ℂ] H)
    (hu : ∀ v, X v E = U false v + U true v)
    (ha : ∀ v p, U (!p) (A v) = bandAct Q p (U p v)) {v : V}
    (h : coneRead T Ω X E v = 0) : coneRead T Ω X E (A v) = 0 := by
  have e : X (A v) E Ω = descentPhase • Q (X v E Ω) := by
    have u := ha v true
    have t := ha v false
    simp only [Bool.not_true,Bool.not_false] at u t
    rw [hu,hu,u,t,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      bandAct_on_vacuum hq,bandAct_on_vacuum hq,map_add,smul_add,add_comm]
  change X v E Ω - T (X v E Ω) = 0 at h
  change X (A v) E Ω - T (X (A v) E Ω) = 0
  have eq : T (Q (X v E Ω)) = Q (T (X v E Ω)) :=
    congrArg (fun A : H →L[ℂ] H => A (X v E Ω)) hc.eq
  rw [e,map_smul,eq,
    ← sub_eq_zero.mp h,sub_self]

variable [CompleteSpace H] {j : JointInterior G r P}

theorem BandActions.preserves (u : BandActions F r X E) (a : JointInterior G r P)
    (he : 0 < E) (ho : G.P 0 o = 0) {v : V}
    (h : coneRead (P E) o X E v = 0) (i : Fin 2) :
    coneRead (P E) o X E (F.Q i v) = 0 ∧ coneRead (P E) o X E (F.bar i v) = 0 := by
  obtain ⟨⟨_,hq,cq⟩,⟨_,hb,cb⟩⟩ := a.charge_actions o ho i he
  exact ⟨cone_action hq cq u.part u.split (u.Q i) h,cone_action hb cb u.part u.split (u.bar i) h⟩

#print axioms XuGap.bandAct_on_vacuum
#print axioms XuGap.cone_action
#print axioms XuGap.BandActions.preserves

end XuGap
