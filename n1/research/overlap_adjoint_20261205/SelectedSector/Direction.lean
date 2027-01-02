import SelectedSector.Rotations
import SelectedSector.Separating
import SelectedSector.Tags

/-! The orbit calculation uses the Euclidean coefficient representation
only. On the common physical space only its label and Ward identity act. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}

theorem turn_factor {J : Type} [Group J] (v u t : J) :
    (u,t) = (u*v*t⁻¹*v⁻¹,1) * (v*t*v⁻¹,t) := by
  apply Prod.ext
  · change u = u*v*t⁻¹*v⁻¹*(v*t*v⁻¹)
    rw [←mul_assoc,←mul_assoc,mul_assoc (u*v*t⁻¹),inv_mul_cancel,mul_one,
      mul_assoc (u*v),inv_mul_cancel,mul_one,mul_assoc,mul_inv_cancel,mul_one]
  · exact (one_mul _).symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Rotations.stabilizer {J : Type} [Group J]
    (A : Rotations b q neutral G) (ρ : J × J →* Module.End ℂ E)
    (v : J) (u t : G → J) (x : E)
    (act : ∀ g, A.act g x = ρ (u g,t g) x)
    (left : ∀ g, A.left g x = ρ (u g*v*(t g)⁻¹*v⁻¹,1) x)
    (fix : ∀ g, ρ (v*t g*v⁻¹,t g) x = x) :
    A.defect x = 0 := by
  rw [A.defect_apply]
  apply Finset.sum_eq_zero
  intro g _
  rw [act,left,turn_factor v (u g) (t g),map_mul,Module.End.mul_apply,fix,sub_self,smul_zero]

/-- One sequence of the actual A coefficients. No bound or convergence
of this sequence is needed. The first and second measurements refer to
the dotted exterior Ward row and to the finite rotation discrepancy. -/
structure Direction (A : Rotations b q neutral G) where
  D : ℕ → E
  exterior : Tests V (atTop : Filter ℕ)
  ward : ∀ j, Tendsto (fun n => exterior.row n (q (D n)) j) atTop (𝓝 0)
  turns : Tests E (atTop : Filter ℕ)
  spatial : ∀ j, Tendsto (fun n => turns.row n (A.defect (D n)) j) atTop (𝓝 0)

variable (D : Direction A)

omit [FiniteDimensional ℂ V] in
theorem Direction.invariant : Tendsto (fun n => A.defect (D.D n)) atTop (𝓝 0) :=
  D.turns.zero _ D.spatial

omit [FiniteDimensional ℂ E] in
theorem Direction.closed : Tendsto (fun n => q (D.D n)) atTop (𝓝 0) :=
  D.exterior.zero _ D.ward

variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W}
variable {Λ : Type} [MeasurableSpace Λ]

/-- The two adjacent arrows on the quotient are the same physical
dotted component. -/
structure Labels (b : Y →ₗ[ℂ] E) (q : E →ₗ[ℂ] V) (bar : Fin 2 → Module.End ℂ W) where
  j : Fin 2
  earlier : Y →ₗ[ℂ] W
  now : E →ₗ[ℂ] W
  later : V →ₗ[ℂ] W
  first : ∀ y, now (b y) = bar j (earlier y)
  second : ∀ x, later (q x) = bar j (now x)
  faithful : Function.Injective now
  faithfulLater : Function.Injective later

theorem Direction.vanish (C : Common S F Λ) (B : Tags F Q bar)
    (L : Labels b q bar) (a : OriginalRealCompactTest) :
    Tendsto (fun n => B.compress a (L.now (D.D n))) atTop (𝓝 0) := by
  apply A.vanish ((B.compress a).comp L.now) _ D.D D.closed D.invariant
  intro y
  rw [LinearMap.comp_apply,L.first,B.kill C]

#print axioms XuGap.SelectedSector.turn_factor
#print axioms XuGap.SelectedSector.Rotations.stabilizer
#print axioms XuGap.SelectedSector.Direction
#print axioms XuGap.SelectedSector.Direction.invariant
#print axioms XuGap.SelectedSector.Direction.closed
#print axioms XuGap.SelectedSector.Labels
#print axioms XuGap.SelectedSector.Direction.vanish
end XuGap.SelectedSector
