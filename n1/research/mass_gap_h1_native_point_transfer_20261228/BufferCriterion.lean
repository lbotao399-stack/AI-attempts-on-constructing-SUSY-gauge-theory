import D4Bridge.BufferReading

/-! A pointwise criterion for the same exterior-word comparison, with the energy order and the numerical bound unchanged. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {U U' : ℝ → H →L[ℂ] H} {f g : H → H → ℕ → ℂ}

def energyAt (Z : ContinuumSector J Λ ι) (m : ℕ) (b : ℝ) (f : H → H → ℕ → ℂ) : Prop :=
  ∃ D : H →L[ℂ] H, ‖D‖ ≤ b ∧ ∀ u ∈ exteriorWords Z, ∀ v ∈ exteriorWords Z,
    Tendsto (f u v) atTop (𝓝 ⟪weightedBuffer J m u,D (weightedBuffer J m v)⟫_ℂ)

theorem bufferReading.criterion (h : bufferReading J U f) (Z : ContinuumSector J Λ ι)
    (m : ℕ) (b : ℝ) :
    energyAt Z m b f ↔ ∀ n, ‖J.dampedCut m U n‖ ≤ b := by
  obtain ⟨hu,A,k⟩ := h
  constructor
  · rintro ⟨D,hd,e⟩ n
    have eq : A = heatSandwich (weightedBuffer J m) D := by
      apply total_heat (S := exteriorWords Z) (T := exteriorWords Z) (exterior_dense Z)
        (exterior_dense Z)
      intro u hv v hw
      rw [heat_entry]
      exact tendsto_nhds_unique (k u v).1 (e u hv v hw)
    have a := fun u v => (k u v).2
    rw [eq] at a
    rw [JointSpectrum.dampedCut,lowered_heat hu a _ (by positivity)]
    exact (compress_contracts _ _ (J.cut_band _).contraction).trans hd
  intro he
  obtain ⟨D,hd,hw⟩ := (CoherentSlice.kernel_iff hu).mp he
  refine ⟨D,hd,fun u _ v _ => ?_⟩
  have a := tendsto_nhds_unique (k u v).2 (heat_restore hw u v)
  rw [← heat_entry,← a]
  exact (k u v).1

theorem point_reading {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} (C : MultipletChart Z F) (s : V) :
    bufferReading J (C.full s) (fun u v _ => C.point s (J.buffered u) (J.buffered v)) := by
  obtain ⟨_,_,h⟩ := C.label_growth s
  obtain ⟨A,e⟩ := heat_growth (C.full_coherent s) h
  refine ⟨C.full_coherent s,A,fun u v => ⟨?_,e u v⟩⟩
  exact (measured_match (matched_local C s (J.buffered u) (J.buffered v)) _).mpr (e u v)

#print axioms XuGap.NativeSchwartz.energyAt
#print axioms XuGap.NativeSchwartz.bufferReading.criterion
#print axioms XuGap.NativeSchwartz.point_reading
end XuGap.NativeSchwartz
