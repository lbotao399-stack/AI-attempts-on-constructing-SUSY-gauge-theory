import XuGap.ScalarSource

/-!
# The identity drops out of the point descent
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

variable {l b : V} {z : WeylPair}

variable (a : ScalarSource C s l)
include a

theorem ScalarSource.one_bar (i : Fin 2) : F.bar i l = 0 := by
  apply F.detects
  intro t p
  obtain ⟨c,h⟩ := a.constant t
  have k : F.smear t true l = 0 := a.identity.1 t
  cases p <;> simp [F.hbar,k,h,Superalgebra.dotted,rotatedAction_one]

theorem ScalarSource.one_deriv (i k : Fin 2) : F.deriv i k l = 0 := by
  apply F.detects
  intro t p
  obtain ⟨c,h⟩ := a.constant t
  have b : F.smear t true l = 0 := a.identity.1 t
  cases p <;> simp [F.hd,b,h,Superalgebra.deriv,translationAction_one]

theorem ScalarSource.closed (i : Fin 2) : F.bar i s = 0 := by
  apply F.detects
  intro t p
  have b : F.smear t true s = 0 := a.scalar.1 t
  cases p <;> simp [F.hbar,b,a.smears,FZ.dotted_scalar]

theorem ScalarSource.ray_closed (z : WeylPair) : F.rightHook.q z s = 0 := by
  simp [HookFrame.q,PointMultiplet.rightHook,spinEval,a.closed]

theorem ScalarSource.center_motion {d : V}
    (h : MovingSite F x u z s (F.rayCurrent u) d b) :
    MovingSite F x u z (C.scalarFluctuation s l) (F.rayCurrent u) d b := by
  have e (i k : Fin 2) : F.deriv i k (C.scalarFluctuation s l) = F.deriv i k s := by
    rw [MultipletChart.scalarFluctuation,map_add,map_smul,a.one_deriv,smul_zero,add_zero]
  refine ⟨a.fluctuation_even.1,h.current,h.velocity,h.primitive,?_,?_,?_,h.curl⟩
  · simp [MultipletChart.scalarFluctuation,a.ray_closed,HookFrame.q,
      PointMultiplet.rightHook,spinEval,a.one_bar,a.closed]
  · rw [h.first]
    simp only [HookFrame.direction,PointMultiplet.rightHook,e]
  rw [h.along]
  simp only [PointMultiplet.speed,PointMultiplet.vector,e]

#print axioms XuGap.ScalarSource.one_bar
#print axioms XuGap.ScalarSource.one_deriv
#print axioms XuGap.ScalarSource.closed
#print axioms XuGap.ScalarSource.ray_closed
#print axioms XuGap.ScalarSource.center_motion

end XuGap
