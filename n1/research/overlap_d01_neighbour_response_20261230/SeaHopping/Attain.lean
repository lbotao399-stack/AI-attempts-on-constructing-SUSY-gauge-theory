import SeaHopping.Bound

/-! Multiply a single optimal height test by a single sign. It reaches the entire joint optimum for every intermediate record. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)
variable {Y : Type*} [MeasurableSpace Y] (R : ℝ → Y)

include hs in
theorem half_at_resolution (hne : x ≠ y) (hR : Measurable R)
    {m : MeasurableSpace (Field s × ℝ)}
    (hl : bins s R ≤ m) (hu : m ≤ jointBins p R) (ht : Measurable[m] (signTag p a b)) :
    best s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a))) m =
      best s (transport p i a) (pairedFamily s (readRow s (x,l,a))) (bins s R) / 2 := by
  have h := restricted_optimum hs (read_control (y,i,b)) (paired_control (read_control (x,l,a)))
    (hu.trans (joint_bins_le p R hR))
  apply le_antisymm
  · obtain ⟨q,hq,bq,e⟩ := h.1
    rw [← e]
    exact joint_ceiling hs p i l a b R hne hR (hq.mono hu le_rfl) bq
  obtain ⟨q,hq,bq,e⟩ := (restricted_optimum hs (transport_control p i a)
    (paired_control (read_control (x,l,a))) (bins_le (s:=s) R hR)).1
  have mq := hq.mono hl le_rfl
  unfold bins at hq
  obtain ⟨v,hv,bv,rfl⟩ := bounded_factor hq bq
  refine h.2 ⟨_,ht.mul mq,fun P => ?_,?_⟩
  · rw [norm_mul,tag_norm,one_mul]
    exact bv _
  · change ‖value _ _ _ (fun P => signTag p a b P * (v ∘ R) P.2)‖ = _
    rw [bit_product hs p i l a b hne (hv.comp hR) (fun _ => bv _),norm_div,Complex.norm_two]
    exact congrArg (· / 2) e

include hs in
theorem joint_exact (hne : x ≠ y) (hR : Measurable R) :
    best s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a))) (jointBins p R) =
      best s (transport p i a) (pairedFamily s (readRow s (x,l,a))) (bins s R) / 2 :=
  half_at_resolution hs p i l a b R hne hR (contains_bins p R) le_rfl (contains_sign p a b R)

#print axioms XuGap.SeaHopping.half_at_resolution
#print axioms XuGap.SeaHopping.joint_exact

end XuGap.SeaHopping
