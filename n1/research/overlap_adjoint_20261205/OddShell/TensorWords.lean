import OddShell.SpinSlotsSum
import XuGap.TensorLaw

/-! The measured tensor law implies a finite expansion on the whole group, including arbitrary multiplicities. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} (R : PointLorentz C B)
    {P : PointParity R} {B₀ : TensorBasis V} (D : TensorLaw P B₀)

include D in
theorem tensor_word_sum (v : V) :
    (fun g => R.act g v) ∈ spinWordSums B.matrix V := by
  have mem (i : B₀.L.indices) : (fun g => R.act g (B₀.basis i)) ∈
      spinWordSums B.matrix V := by
    obtain ⟨k,j⟩ := i
    simp only [← B₀.inject_unit]
    exact spinWordSums.slots B.matrix _ _ R.act (B₀.inject k) (fun g => D.turn g k) _
  let a := B₀.basis.repr v
  have e : (fun g => R.act g v) = ∑ i ∈ a.support, a i • (fun g => R.act g (B₀.basis i)) := by
    funext g
    have h := congrArg (R.act g) (B₀.decompose v)
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp only [map_sum,map_smul] at h
    exact h.symm
  rw [e]
  exact Submodule.sum_mem _ fun i _ => (spinWordSums B.matrix V).smul_mem _ (mem i)

#print axioms XuGap.NativeSchwartz.tensor_word_sum
end XuGap.NativeSchwartz
