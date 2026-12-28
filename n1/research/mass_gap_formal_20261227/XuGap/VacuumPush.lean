import XuGap.VacuumTransform

/-!
# Exhaustion on simultaneous energy bounds before and after a Lorentz transformation
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

theorem two_sided_exhaustion (f : Momentum ≃ᵐ Momentum) (μ ν : Measure Momentum)
    (h : ∀ n : ℕ, ∀ s : Set Momentum, MeasurableSet s →
      f ⁻¹' s ⊆ belowEnergy n → s ⊆ belowEnergy n → μ (f ⁻¹' s) = ν s) :
    μ.map f = ν := by
  ext s hs
  let B (n : ℕ) := s ∩ (belowEnergy n ∩ (f.symm ⁻¹' belowEnergy n))
  have hm (n) : MeasurableSet (B n) :=
    hs.inter ((belowEnergy_measurable _).inter
      ((belowEnergy_measurable _).preimage f.symm.measurable))
  have hd : Monotone B := by
    intro m n hmn k hk
    have h' : (m:ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact ⟨hk.1,le_trans hk.2.1 h',le_trans hk.2.2 h'⟩
  have he : s = ⋃ n, B n := by
    apply Subset.antisymm
    · intro k hk
      obtain ⟨n,hn⟩ := exists_nat_ge (max (k 0) (f.symm k 0))
      exact mem_iUnion.mpr ⟨n,hk,(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩
    exact iUnion_subset fun _ _ hk => hk.1
  rw [he,hd.measure_iUnion,hd.measure_iUnion]
  apply iSup_congr
  intro n
  rw [Measure.map_apply f.measurable (hm n)]
  refine h n (B n) (hm n) ?_ (fun _ hk => hk.2.1)
  intro k hk
  have t : f.symm (f k) ∈ belowEnergy n := hk.2.2
  rwa [f.symm_apply_apply] at t

theorem MultipletLabels.spectral_covariance {g : L} {v w : V}
    (h : a.Transforms g v w) :
    (a.spectral v).map (X.action.four g) = a.spectral w := by
  apply two_sided_exhaustion
  intro n s hs hb hc
  have hm := hs.preimage (X.action.four g).measurable
  have hn := Nat.cast_nonneg (α := ℝ) n
  rw [a.spectral_below hn hm hb,a.spectral_below hn hs hc,
    S.four_event hm,S.four_event hs,← a.transformed_event h hn hn hs hb hc,
    LinearIsometryEquiv.norm_map]

theorem MultipletLabels.axial_covariance {J} (h : a.Fiber J) {g : L}
    {u z x y : WeylPair} (t : a.Transforms g (F.axialTest u z) (F.axialTest x y)) :
    (spectralDensity a.axialMeasure (fun k => ‖J k u z‖^2)).map (X.action.four g) =
      spectralDensity a.axialMeasure (fun k => ‖J k x y‖^2) := by
  rw [a.test_measure h,a.test_measure h,a.spectral_covariance t]

#print axioms XuGap.two_sided_exhaustion
#print axioms XuGap.MultipletLabels.spectral_covariance
#print axioms XuGap.MultipletLabels.axial_covariance

end XuGap
