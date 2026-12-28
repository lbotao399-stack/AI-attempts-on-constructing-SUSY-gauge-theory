import D4Bridge.CoarseOrigin

/-! A conditional fifth-order test using two fixed annular multipliers.
The estimate uniform in band height is a substantive hypothesis. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι)

def FieldRings : Prop :=
  CofinalRings S dyadicEnergy (fifthArray S dyadicEnergy (X.fields.form a)) atTop

theorem ring_orders (h : FieldRings X a) :
    FifthBound (X.fields.form a) ∧ TailSquares X a := by
  obtain ⟨C,hC,hb⟩ := h
  have hl := coarse_origin S (X.fields.form a) (by simpa only [pow_zero] using (hb 0).2)
  refine ⟨hl,fun f hf => ?_⟩
  have hD := fifth_raw S dyadicEnergy (X.fields.form a) dyadic_pos
    dyadic_le_one hl.growth.choose_spec.choose_spec
  obtain ⟨B,hB,he⟩ := cofinal_sample S dyadicEnergy _ dyadic_pos hD
    (F := atTop) ⟨C,hC,hb⟩ f
  refine ⟨B,hB,fun n hn => ?_⟩
  filter_upwards [he n hn] with i hi
  intro v
  have hv := (sample S dyadicEnergy (fifthArray S dyadicEnergy (X.fields.form a)) f n n i).le_of_opNorm_le hi v
  rw [← physical_identifies X a dyadicEnergy dyadic_pos hf n n i v] at hv
  exact hv

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem ring_tensor (b : κ → ι) (w : WardLocality X.fields)
    (hv : ∀ j, VacuumSmall X (b j)) (hr : ∀ j, FieldRings X (b j)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^5 :=
  tail_tensor X b w (fun j => (ring_orders X (b j) (hr j)).1) hv
    (fun j => (ring_orders X (b j) (hr j)).2) δ hδ

#print axioms XuGap.NativeSchwartz.FieldRings
#print axioms XuGap.NativeSchwartz.ring_orders
#print axioms XuGap.NativeSchwartz.ring_tensor
end XuGap.NativeSchwartz
