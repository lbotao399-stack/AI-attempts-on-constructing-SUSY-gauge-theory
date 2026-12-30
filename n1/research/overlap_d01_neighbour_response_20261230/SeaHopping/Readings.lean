import SeaHopping.Attain

/-! With no height tag, the actual matrix entry and the one bit recover exact fractions of the same ordered complex insertion. -/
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

include hs in
theorem no_tag (hne : x ≠ y) :
    physical s (readRow s (y,i,b)) (readRow s (x,l,a)) = 0 :=
  ordered_zero hs (pair_ne (Ne.symm hne)) (unit_root (y,i,b)) (unit_root (x,l,a))

include hs in
theorem height_alone (hne : x ≠ y) :
    best s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a)))
      (MeasurableSpace.comap Prod.snd inferInstance) = 0 :=
  height_zero hs (read_control _) (read_control _) (pair_ne (Ne.symm hne))
    (unit_root (y,i,b)) (unit_root (x,l,a))

include hs in
theorem entry_read (hne : x ≠ y) :
    value s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a))) (SeaEndpoint.probe p a b) =
      physical s (transport p i a) (readRow s (x,l,a)) / 3 := by
  have e := product_test hs p i l a b hne (channel_cont a b).measurable (channel_bound a b)
    (v:=fun _ => 1) measurable_const (fun _ => (norm_one (α:=ℂ)).le)
  simp only [← sq,second_channel,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    mul_one,value_const hs,one_mul] at e
  exact e.trans (by unfold physical pairedFamily; ring)

include hs in
theorem sign_reading (hne : x ≠ y) :
    value s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a))) (signTag p a b) =
      physical s (transport p i a) (readRow s (x,l,a)) / 2 := by
  have e := bit_product hs p i l a b hne (v:=fun _ => 1)
    measurable_const (fun _ => (norm_one (α:=ℂ)).le)
  simp only [mul_one,value_const hs,one_mul] at e
  exact e

include hs in
theorem event_reading (hne : x ≠ y) :
    value s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a)))
      (positiveHalf (signTag p a b)) =
        physical s (transport p i a) (readRow s (x,l,a)) / 4 := by
  have hf := read_control (s:=s) (y,i,b)
  have hc := paired_control (read_control (s:=s) (x,l,a))
  have hq := tag_meas (s:=s) p a b
  have hb := fun P => (tag_norm (s:=s) p a b P).le
  rw [eq_div_iff (by norm_num : (4:ℂ) ≠ 0),show (4:ℂ)=2*2 by norm_num,
    ← mul_assoc,mul_comm _ (2:ℂ),← mul_assoc,represent hs hf hc (half_meas hq)
    (event_unit (event p a b)),double_integral le_rfl (direction_int hs hf hc) hq hb,
    ← represent hs hf hc hq hb,sign_reading hs p i l a b hne,SeaRecords.total hs hf hc]
  change (_ + physical s (readRow s (y,i,b)) (readRow s (x,l,a))) * 2 = _
  rw [no_tag hs i l a b hne,add_zero]
  ring

#print axioms XuGap.SeaHopping.no_tag
#print axioms XuGap.SeaHopping.height_alone
#print axioms XuGap.SeaHopping.entry_read
#print axioms XuGap.SeaHopping.sign_reading
#print axioms XuGap.SeaHopping.event_reading

end XuGap.SeaHopping
