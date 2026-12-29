import D4Bridge.PairOrbit
import D4Bridge.PairParity
import D4Bridge.BasisOrbits

/-! The selected family defines an ordinary TensorBasis. Its coordinate injections are exactly the intertwining maps selected in the field space. -/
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


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
variable (s : Set (pairIndex F B A))
    (hs : LinearIndepOn ℂ (blockVectors pairVectors) (blockSlots pairPlaces s))
    (ht : ⊤ ≤ blockSpan pairVectors s)

def selectedLayout : SpinLayout where
  copy := s
  undotted k := k.val.val.1
  dotted k := k.val.val.2.1
  odd k := k.val.val.2.2.1

def selectedBasis : TensorBasis V where
  L := selectedLayout s
  basis := blockBasis pairVectors s hs ht

theorem selected_injection (k : s) :
    (selectedBasis s hs ht).inject k = pairMap k.val := by
  apply (Pi.basisFun ℂ (pairPlaces k.val)).ext
  intro i
  have h := (selectedBasis s hs ht).inject_unit k i
  exact h.trans (block_basis_apply pairVectors s hs ht k i)

theorem selected_turns : basisTurns B A (selectedBasis s hs ht) := by
  intro g k u z
  rw [selected_injection]
  exact k.val.property.1 _ _ _

theorem selected_parity (k : s) (x : (selectedBasis s hs ht).space k) :
    SingleParity F ((selectedBasis s hs ht).L.odd k) ((selectedBasis s hs ht).inject k x) := by
  rw [selected_injection]
  exact k.val.property.2.2 _

theorem graded_basis (full : pairHull B A = ⊤) {S : Module.End ℂ V}
    (hr : ∀ g v, A g (S v) = S (A g v))
    (hp : ∀ t p v, F.smear t p (S v) = if p then -F.smear t p v else F.smear t p v) :
    ∃ K : TensorBasis V, basisTurns B A K ∧
      ∀ k x, SingleParity F (K.L.odd k) (K.inject k x) := by
  obtain ⟨z,hz,hc⟩ := pair_selection F B A
  have hu : ⊤ ≤ blockSpan pairVectors z := full ▸ graded_span hc hr hp
  exact ⟨selectedBasis z hz hu,selected_turns z hz hu,selected_parity z hz hu⟩

#print axioms XuGap.NativeSchwartz.selectedLayout
#print axioms XuGap.NativeSchwartz.selectedBasis
#print axioms XuGap.NativeSchwartz.selected_injection
#print axioms XuGap.NativeSchwartz.selected_turns
#print axioms XuGap.NativeSchwartz.selected_parity
#print axioms XuGap.NativeSchwartz.graded_basis
end XuGap.NativeSchwartz
