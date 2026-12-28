import XuGap.LowLinear

/-!
# One full power of energy for each spacetime derivative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {p : Bool} {v : V} {Δ : ℝ} (a : LowComponent C p v Δ)

theorem spinUnit_time (j : Fin 2) : spinRay (spinUnit j) 0 = 1 := by
  fin_cases j <;> simp [spinRay_time,spinUnit,Pi.single_apply]

theorem HookFrame.slot_q (R : HookFrame V) (j : Fin 2) :
    R.q (spinUnit j) = R.bar j :=
  spinColumn_unit R.bar j

include a in
theorem LowComponent.Q (i : Fin 2) : LowComponent C (!p) (F.Q i v) (Δ+1/2) := by
  have b := a.left (spinUnit_time i)
  rw [HookFrame.slot_q] at b
  exact b

include a in
theorem LowComponent.bar (i : Fin 2) : LowComponent C (!p) (F.bar i v) (Δ+1/2) := by
  have e : conj (spinUnit i) = spinUnit i := by ext j; simp [spinUnit,Pi.single_apply]
  have b := a.right (spinUnit_time i)
  rw [e,HookFrame.slot_q] at b
  exact b

include a in
theorem LowComponent.deriv (i j : Fin 2) : LowComponent C p (F.deriv i j v) (Δ+1) := by
  have b := (((a.Q i).bar j).add ((a.bar j).Q i)).scale (1/2:ℂ)
  rw [F.mixed,smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul,
    Bool.not_not,show Δ+1/2+1/2 = Δ+1 by ring] at b
  exact b

include a in
theorem LowComponent.polarD (i : Fin 2) (z : WeylPair) :
    LowComponent C p (F.rightHook.p i z v) (Δ+1) :=
  ((a.deriv i 0).scale (z 0)).add ((a.deriv i 1).scale (z 1))

include a in
theorem LowComponent.polarCharge (z : WeylPair) :
    LowComponent C (!p) (F.rightHook.q z v) (Δ+1/2) :=
  ((a.bar 0).scale (z 0)).add ((a.bar 1).scale (z 1))

#print axioms XuGap.spinUnit_time
#print axioms XuGap.HookFrame.slot_q
#print axioms XuGap.LowComponent.Q
#print axioms XuGap.LowComponent.bar
#print axioms XuGap.LowComponent.deriv
#print axioms XuGap.LowComponent.polarD
#print axioms XuGap.LowComponent.polarCharge

end XuGap
