import XuGap.ScalarEnergy
import XuGap.LowDisplacement

/-!
# The bound of order two on the physical scalar fluctuation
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

variable {s one : V} {v : ℂ} (h : PointScalar F s) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) (hs : C.HasParity false s)
    (hv : C.point s Z.fields.vacuum Z.fields.vacuum = v)
    (j : ∀ i k, C.HasParity false (F.J i k)) (a : C.axialFrames) (P : CapLift Z.action)

include k hn hs in
theorem MultipletChart.fluctuation_parity (v : ℂ) :
    C.HasParity false (s-v • one) := by
  simpa only [neg_smul,sub_eq_add_neg] using hs.add ((C.unit_parity k hn).scale (-v))

include h k hn hs hv j a P in
theorem PointScalar.low : LowComponent C false (s-v • one) 2 := by
  let f := s-v • one
  have hf : C.HasParity false f := MultipletChart.fluctuation_parity k hn hs v
  refine ⟨hf,by norm_num,?_⟩
  by_cases he : Z.fields.parity (C.label false f) = false
  · have hz := MultipletChart.zero_fluctuation k hn hv
    rw [C.even_entry hf.1] at hz
    let A := fun (E : GapScale) (x : Momentum) => J.fullShift E x (C.full f E)
    have g (E : GapScale) : CenteredBand Z.translations
        (Z.fields.form (C.label false f)) (A E) :=
      Classical.choice (hf.centered he hz E.property.1.le)
    obtain ⟨M,hM⟩ := scalar_centered (e := fun E : GapScale => (E:ℝ)) (σ := A)
      (fun E => E.property.1) (fun E => E.property.2) g
      (fun E => (J.shiftTransfer E.property.1.le (C.full f E)).choose)
      (h.directions k v j a P)
    refine ⟨M,fun E hp hu => ?_⟩
    have b := (hM ⟨E,hp,hu⟩).1
    change ‖J.fullShift E 0 (C.full f E)‖ ≤ M * E^(2:ℕ) at b
    rw [C.full_zero _ hp.le] at b
    simpa only [Real.rpow_two] using b
  change ∃ K : ℝ, ∀ E : ℝ, 0 < E → E ≤ 1 → ‖C.full f E‖ ≤ K * E^(2:ℝ)
  exact ⟨0,by simp [hf.unmatched he]⟩

include h k hn hs hv j a P in
theorem PointScalar.low_line {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (b : EvenSpinLaw C 2 R) (D : SpinSlots 1 5) (w : Momentum) (u z : WeylPair) :
    LowLine C (s-v • one) (F.rayCurrent u) (F.oneForm w (conj u))
      (F.movingPrimitive w u z (R D)) := by
  have hb := b.low (by norm_num) P D
  rw [show (2:ℝ)+1=3 by norm_num] at hb
  exact LowComponent.line (MultipletChart.axial_low j a P) hb (h.low k hn hs hv j a P) w u z

#print axioms XuGap.MultipletChart.fluctuation_parity
#print axioms XuGap.PointScalar.low
#print axioms XuGap.PointScalar.low_line

end XuGap
