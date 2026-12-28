import XuGap.UnitRead

/-!
# The identity point from its scalar smears

Only compact complex tests are needed to determine the value on a band.
Every real smear is even and scalar on the smooth domain.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} {F : PointMultiplet S V τ}
    {one : V}

structure ScalarIdentity (F : PointMultiplet S V τ) (one : V) : Prop where
  even : SingleParity F false one
  trivial : ∀ t, ∃ r : ℂ, F.smear t false one = r • 1

theorem ScalarIdentity.closed (h : ScalarIdentity F one) (i : Fin 2) : F.bar i one = 0 := by
  apply F.detects
  intro t p
  obtain ⟨r,hr⟩ := h.trivial t
  have ho : F.smear t true one = 0 := h.even t
  cases p <;> simp only [F.hbar,Bool.not_true,Bool.not_false,ho,hr,map_zero,map_smul,
    Superalgebra.dotted,rotatedAction_one,smul_zero]

theorem ScalarIdentity.stationary (h : ScalarIdentity F one) (i k : Fin 2) :
    F.deriv i k one = 0 := by
  apply F.detects
  intro t p
  obtain ⟨r,hr⟩ := h.trivial t
  have ho : F.smear t true one = 0 := h.even t
  cases p <;> simp only [F.hd,ho,hr,map_zero,map_smul,Superalgebra.deriv,
    translationAction_one,smul_zero]

variable [CompleteSpace H] {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {J : JointSpectrum H} {Z : ContinuumSector J Λ ι}
    {B : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z B)

def MultipletChart.normalizedUnit (one : V) : Prop :=
  ∀ f : SpaceTest, HasCompactSupport ⇑f → C.readTest false f one = (∫ x, f x) • 1

theorem MultipletChart.unit_band (h : ScalarIdentity B one)
    (k : C.normalizedUnit one) (e : ℝ) : C.full one e = J.cut e := by
  rw [C.single h.even]
  apply (C.weak e false one).unique (b := fun f => (∫ x, f x) • 1) _ k
  intro x y
  refine ⟨fun _ => ⟪x,J.cut e y⟫_ℂ,continuous_const,rfl,?_⟩
  intro f _
  dsimp only
  rw [integral_mul_const,LinearMap.smul_apply,Module.End.one_apply,inner_smul_right]
  change _ = _ * ⟪J.cut e x,J.cut e y⟫_ℂ
  rw [(J.cut_band e).hermitian,(J.cut_band e).idem]

#print axioms XuGap.ScalarIdentity.closed
#print axioms XuGap.ScalarIdentity.stationary
#print axioms XuGap.MultipletChart.unit_band

end XuGap
