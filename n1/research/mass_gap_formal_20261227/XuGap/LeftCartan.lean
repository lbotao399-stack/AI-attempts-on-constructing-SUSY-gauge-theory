import XuGap.CartanDerivative

/-!
# Diagonal spin lifts and the tested generator on the rotation shell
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

def leftEigen (i : Fin 2) : ℂ := (entryWeight i : ℂ)

theorem leftEigen_nonzero (i : Fin 2) : leftEigen i ≠ 0 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · norm_num [leftEigen,entryWeight]
  norm_num [leftEigen,entryWeight]

variable (B) in
theorem SpinKinematics.complex_diagonal (z : ℂ) :
    ∃ g, (∀ i, B.matrix g (spinUnit i) =
      Complex.exp (leftEigen i*z) • spinUnit i) ∧ (z = 0 → g = 1) := by
  by_cases hz : z = 0
  · exact ⟨1,by simp [hz],fun _ => rfl⟩
  let f (i : Fin 2) := Complex.exp (leftEigen i*z) • spinUnit i
  have e : unitSpin (spinColumn f) := by
    rw [unitSpin,spinColumn_unit,spinColumn_unit]
    simp [f,leftEigen,entryWeight,spinUnit,Pi.single_apply,Complex.exp_neg,Complex.exp_ne_zero]
  obtain ⟨g,h⟩ := B.full _ e
  exact ⟨g,fun i => by rw [h,spinColumn_unit],fun a => (hz a).elim⟩

variable (B) in
def SpinKinematics.diagonalLift (z : ℂ) : Λ := (B.complex_diagonal z).choose

variable (B) in
theorem SpinKinematics.diagonal_zero : B.diagonalLift 0 = 1 :=
  (B.complex_diagonal 0).choose_spec.2 rfl

variable (B) in
theorem SpinKinematics.diagonal_spin (z : ℂ) (i : Fin 2) :
    B.matrix (B.diagonalLift z) (spinUnit i) =
      Complex.exp (leftEigen i*z) • spinUnit i :=
  (B.complex_diagonal z).choose_spec.1 i

def diagonalEntries (z : ℂ) (y : WeylPair) : WeylPair :=
  fun i => Complex.exp (leftEigen i*z) * y i

theorem diagonal_analytic (y : WeylPair) :
    DifferentiableAt ℂ (fun z => diagonalEntries z y) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  exact (((differentiableAt_id (𝕜 := ℂ) (x := 0)).const_mul (leftEigen i)).cexp).mul_const _

variable (B) in
theorem SpinKinematics.diagonal_dotted (z : ℂ) (y : WeylPair) :
    dottedMap (B.matrix (B.diagonalLift z)) y = diagonalEntries (conj z) y := by
  have e (i : Fin 2) : dottedMap (B.matrix (B.diagonalLift z)) (spinUnit i) =
      Complex.exp (leftEigen i*conj z) • spinUnit i := by
    rw [dottedMap_unit,B.diagonal_spin]
    funext k
    by_cases e : k = i <;> simp [leftEigen,spinUnit,Pi.single_apply,e,← Complex.exp_conj]
  conv_lhs => rw [← spinUnit_expansion y,map_add,map_smul,map_smul,e,e]
  funext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [diagonalEntries,spinUnit,Pi.single_apply,mul_comm]
  simp [diagonalEntries,spinUnit,Pi.single_apply,mul_comm]

variable {E W I : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    {r : RotationFields V} {T : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
    (Y : RotationShell r T φ I)

def SpinMultiplet.cartan (A : SpinMultiplet C B R) (Y : RotationShell r T φ I) : Prop :=
  (∀ i j, T.M i j = if i = j then leftEigen i else 0) ∧
    ∀ w l, Y.eval (Y.rotation w) l =
      leftDerivative (fun z => Y.eval (A.act (B.diagonalLift z) w) l)

theorem SpinMultiplet.cartan.read (h : A.cartan Y) (i : Fin 2) (w : V)
    (e : ∀ L : V →ₗ[ℂ] ℂ, LeftWeight (fun z => L (A.act (B.diagonalLift z) w)) (leftEigen i)) :
    Y.rotation w = leftEigen i • w := by
  apply Y.separates
  funext j
  have m := (e ((LinearMap.proj j).comp Y.eval)).read
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,B.diagonal_zero,map_one,
    Module.End.one_apply] at m
  rw [h.2,m,map_smul,Pi.smul_apply,smul_eq_mul]

#print axioms XuGap.leftEigen_nonzero
#print axioms XuGap.SpinKinematics.complex_diagonal
#print axioms XuGap.SpinKinematics.diagonal_zero
#print axioms XuGap.SpinKinematics.diagonal_spin
#print axioms XuGap.diagonal_analytic
#print axioms XuGap.SpinKinematics.diagonal_dotted
#print axioms XuGap.SpinMultiplet.cartan.read

end XuGap
