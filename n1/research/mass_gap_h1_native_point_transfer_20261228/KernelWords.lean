import D4Bridge.FullDifference

/-! Equivalence for each prescribed operator and each norm budget between the exterior-word residual and the same unbuffered two-sided matrix elements. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {ω : UnitSphere₃} {x y : Spatial}

variable {d r k m : ℕ} {a b : V} {t : ℝ}
attribute [local instance] sphere_compact angularHilbert_finite poleAngles_compact

theorem kernel_word_equivalence (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (a b p : V) (t : ℝ) (m : ℕ) (K : ℝ) :
    (∃ D : H →L[ℂ] H, ‖D‖ ≤ K ∧ observedKernel C hω a b p t m D) ↔
    energyAt Z m K (fullDifference C hω a b p t) := by
  have h := full_difference_read C hω a b p t
  rw [h.criterion Z m K,CoherentSlice.kernel_iff h.1]
  exact exists_congr fun D => and_congr_right fun _ => observed_kernel_iff C hω p D

theorem kernel_all_words (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (a b p : V) (t : ℝ) (m : ℕ) (D : H →L[ℂ] H) :
    observedKernel C hω a b p t m D ↔
    ∀ u ∈ exteriorWords Z, ∀ v ∈ exteriorWords Z,
      Tendsto (fullDifference C hω a b p t u v) atTop
        (𝓝 ⟪weightedBuffer J m u,D (weightedBuffer J m v)⟫_ℂ) := by
  obtain ⟨coh,A,hA⟩ := full_difference_read C hω a b p t
  rw [observed_kernel_iff]
  constructor
  · intro he u _ v _
    have eq : ⟪u,A v⟫_ℂ = ⟪u,heatSandwich (weightedBuffer J m) D v⟫_ℂ :=
      tendsto_nhds_unique (hA u v).2 (heat_restore (B := fullCorners C ω a b p t) he u v)
    rw [← heat_entry,← eq]
    exact (hA u v).1
  intro h
  have eq : A = heatSandwich (weightedBuffer J m) D := by
    apply total_heat (S := exteriorWords Z) (T := exteriorWords Z)
      (exterior_dense Z) (exterior_dense Z)
    intro u hu v hv
    rw [heat_entry]
    exact tendsto_nhds_unique (hA u v).1 (h u hu v hv)
  rw [eq] at hA
  intro c hc
  have e := lowered_heat coh (fun u v => (hA u v).2) c hc
  rw [← J.lower_restore D m hc] at e
  have hr := congrArg (fun A => J.restore m A c) e
  dsimp only at hr
  rw [J.restore_lower _ _ hc,J.restore_lower _ _ hc] at hr
  have h₁ : compressed (J.cut c) (fullCorners C ω a b p t c) =
      fullCorners C ω a b p t c := by simpa only [physicalUnit,mul_one] using coh hc le_rfl
  have h₂ : compressed (J.cut c) (J.restore m D c) =
      J.restore m D c := by simpa only [physicalUnit,mul_one] using J.restore_coherent m D hc le_rfl
  rw [h₁,h₂] at hr
  exact hr.symm

#print axioms XuGap.NativeSchwartz.kernel_word_equivalence
#print axioms XuGap.NativeSchwartz.kernel_all_words
end XuGap.NativeSchwartz
