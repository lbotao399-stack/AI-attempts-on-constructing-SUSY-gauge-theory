import XuGap.ContinuumGap

/-! Invert the Cartesian site law on the multiplet itself, keeping the two Weyl indices in their original order. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


theorem entry_transform {W : Type} [AddCommGroup W] [Module ℂ W]
    (a : V →ₗ[ℂ] W) (v : Fin 4 → V) (i j : Fin 2) :
    a (pauliEntry v i j) = pauliEntry (fun l => a (v l)) i j := by
  unfold pauliEntry
  split_ifs <;> simp

theorem spin_entry_read (v : SpinSlot → V) (i j : Fin 2) :
    pauliEntry (fun k => pauliRead k v) i j = v (i,j) := by
  fin_cases i <;> fin_cases j <;>
    simp [pauliEntry,pauliRead,smul_add,smul_sub,smul_smul,neg_mul,div_mul_eq_mul_div,← mul_div_assoc,
      Complex.I_mul_I] <;> module

theorem real_vector_read (F : PointMultiplet Z.fields.susy V τ) (j : Fin 4) :
    F.vectorEnd (euclidAxis j) = pauliRead j (fun k => F.deriv k.1 k.2) := by
  simp [PointMultiplet.vectorEnd,euclidAxis_read,ite_smul]

theorem real_spin_read (F : PointMultiplet Z.fields.susy V τ) (i j : Fin 2) :
    pauliEntry (fun k => F.vectorEnd (euclidAxis k)) i j = F.deriv i j := by
  simp_rw [real_vector_read]
  exact spin_entry_read (fun k => F.deriv k.1 k.2) i j

#print axioms XuGap.NativeSchwartz.entry_transform
#print axioms XuGap.NativeSchwartz.spin_entry_read
#print axioms XuGap.NativeSchwartz.real_vector_read
#print axioms XuGap.NativeSchwartz.real_spin_read
end XuGap.NativeSchwartz
