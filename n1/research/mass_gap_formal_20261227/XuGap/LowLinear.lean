import XuGap.LowCharge
import XuGap.PrimitiveRead

/-!
# The same low-energy exponent under finite linear combinations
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

variable {p : Bool} {v w : V} {Δ : ℝ}

theorem LowComponent.scale (d : LowComponent C p v Δ) (z : ℂ) :
    LowComponent C p (z • v) Δ := by
  obtain ⟨K,h⟩ := d.low
  refine ⟨d.parity.scale z,d.weight,‖z‖*K,fun E he hu => ?_⟩
  rw [map_smul,Pi.smul_apply,mul_assoc]
  refine (norm_smul_le z (C.full v E)).trans ?_
  exact mul_le_mul_of_nonneg_left (h E he hu) (norm_nonneg _)

theorem LowComponent.add (a : LowComponent C p v Δ) (b : LowComponent C p w Δ) :
    LowComponent C p (v+w) Δ := by
  obtain ⟨K,h⟩ := a.low
  obtain ⟨L,g⟩ := b.low
  refine ⟨a.parity.add b.parity,a.weight,K+L,fun E he hu => ?_⟩
  rw [map_add,Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h E he hu) (g E he hu))

theorem LowComponent.sub (a : LowComponent C p v Δ) (b : LowComponent C p w Δ) :
    LowComponent C p (v-w) Δ := by
  simpa only [neg_one_smul,sub_eq_add_neg] using a.add (b.scale (-1:ℂ))

theorem LowComponent.spin {A : Fin 2 → V} (a : ∀ i, LowComponent C p (A i) Δ) (u : WeylPair) :
    LowComponent C p (spinEval u A) Δ :=
  ((a 0).scale _).add ((a 1).scale _)

theorem LowComponent.cartesian {A : SpinSlot → V} (a : ∀ i, LowComponent C p (A i) Δ)
    (j : Fin 4) : LowComponent C p (pauliRead j A) Δ := by
  unfold pauliRead
  split_ifs
  · exact ((a _).add (a _)).scale _
  · exact ((a _).add (a _)).scale _
  · exact ((a _).sub (a _)).scale _
  · exact ((a _).sub (a _)).scale _

theorem LowComponent.read {A : SpinSlot → V} (a : ∀ i, LowComponent C p (A i) Δ)
    (w : Momentum) : LowComponent C p (directionRead w A) Δ := by
  have k (j : Fin 4) := (LowComponent.cartesian a j).scale (w j : ℂ)
  rw [directionRead,Fin.sum_univ_four]
  exact (((k 0).add (k 1)).add (k 2)).add (k 3)

#print axioms XuGap.LowComponent.scale
#print axioms XuGap.LowComponent.add
#print axioms XuGap.LowComponent.sub
#print axioms XuGap.LowComponent.spin
#print axioms XuGap.LowComponent.cartesian
#print axioms XuGap.LowComponent.read

end XuGap
