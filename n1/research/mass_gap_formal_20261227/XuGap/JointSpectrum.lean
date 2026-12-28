import XuGap.VacuumHull
import XuGap.SpatialRange
import XuGap.Spectrum
import XuGap.SmoothDomain
import XuGap.LocalEffect

/-!
# Joint translation spectrum and the positive-energy calculus, Xu C.1

The input is the bounded Borel functional calculus of a joint spectral
measure on one Hilbert space. The cutoff, four translation groups and
the scalar measures all use this one calculus. Coordinates of the
spatial momentum have lower indices.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap

abbrev FourMomentum := ℝ × Spatial

def BoundedSymbol (f : FourMomentum → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ p, ‖f p‖ ≤ C

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Spectral theorem data. No restriction on the multiplicity or type of the measure. -/
structure JointSpectrum (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  μ : H → Measure FourMomentum
  finite : ∀ x, IsFiniteMeasure (μ x)
  future : ∀ x, μ x {p | p.1 < ‖p.2‖} = 0
  read : (FourMomentum → ℂ) → H →L[ℂ] H
  one : read (fun _ => 1) = 1
  zero : read (fun _ => 0) = 0
  scale : ∀ z : ℂ, ∀ {f}, BoundedSymbol f → read (fun p => z * f p) = z • read f
  sub : ∀ {f g}, BoundedSymbol f → BoundedSymbol g →
    read (fun p => f p - g p) = read f - read g
  mul : ∀ {f g}, BoundedSymbol f → BoundedSymbol g →
    read (fun p => f p * g p) = read f * read g
  starLaw : ∀ {f}, BoundedSymbol f → ∀ x y, ⟪read f x,y⟫_ℂ =
    ⟪x,read (fun p => star (f p)) y⟫_ℂ
  cost : ∀ {f}, BoundedSymbol f → ∀ C : ℝ, (∀ p, ‖f p‖ ≤ C) → ‖read f‖ ≤ C
  measure : ∀ {f}, BoundedSymbol f → ∀ x, ⟪x,read f x⟫_ℂ = ∫ p, f p ∂μ x
  square : ∀ {f}, BoundedSymbol f → ∀ x, ‖read f x‖^2 = ∫ p, ‖f p‖^2 ∂μ x

variable (S : JointSpectrum H)

theorem JointSpectrum.support_future (p : FourMomentum) (h : p ∈ jointSupport S.μ) :
    ‖p.2‖ ≤ p.1 := by
  by_contra! hlt
  obtain ⟨v,hv⟩ := h {q | q.1 < ‖q.2‖}
    (isOpen_lt continuous_fst continuous_snd.norm) hlt
  exact hv (S.future v)

theorem JointSpectrum.strong {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    (f : ι → FourMomentum → ℂ) (g : FourMomentum → ℂ)
    (hf : ∀ i, BoundedSymbol (f i)) (hg : BoundedSymbol g)
    {K : ℝ} (hk : ∀ i p, ‖f i p - g p‖ ≤ K)
    (ht : ∀ p, Tendsto (fun i => f i p) F (𝓝 (g p))) (x : H) :
    Tendsto (fun i => S.read (f i) x) F (𝓝 (S.read g x)) := by
  letI := S.finite x
  have ha (i : ι) : BoundedSymbol (fun p => f i p - g p) :=
    ⟨(hf i).1.sub hg.1,K,hk i⟩
  have hs : Tendsto (fun i => ∫ p, ‖f i p - g p‖^2 ∂S.μ x) F
      (𝓝 (∫ _ : FourMomentum, (0 : ℝ) ∂S.μ x)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun i =>
        ((ha i).1.norm.pow_const 2).aestronglyMeasurable
    · refine ⟨K^2, Eventually.of_forall fun i => Eventually.of_forall fun p => ?_⟩
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hk i p) _
    · apply Eventually.of_forall
      intro p
      simpa using (((ht p).sub_const (g p)).norm.pow 2)
  have he (i : ι) : (∫ p, ‖f i p - g p‖^2 ∂S.μ x) =
      ‖S.read (f i) x - S.read g x‖^2 := by
    rw [← S.square (ha i), S.sub (hf i) hg, ContinuousLinearMap.sub_apply]
  simp_rw [he,integral_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hs.sqrt

def energySymbol (e : ℝ) (p : FourMomentum) : ℂ :=
  if p.1 ≤ e then 1 else 0

theorem energySymbol_unit (e : ℝ) (p : FourMomentum) : ‖energySymbol e p‖ ≤ 1 := by
  unfold energySymbol
  split <;> simp

theorem energySymbol_bounded (e : ℝ) : BoundedSymbol (energySymbol e) :=
  ⟨Measurable.ite (measurableSet_le measurable_fst measurable_const)
    measurable_const measurable_const, 1, energySymbol_unit e⟩

def JointSpectrum.cut (e : ℝ) := S.read (energySymbol e)

theorem JointSpectrum.cut_band (e : ℝ) : OrthogonalBand (S.cut e) where
  contraction := S.cost (energySymbol_bounded e) 1 (energySymbol_unit e)
  hermitian x y := by
    have hs : (fun p => star (energySymbol e p)) = energySymbol e := by
      funext p
      unfold energySymbol
      split <;> simp
    exact (S.starLaw (energySymbol_bounded e) x y).trans (by rw [hs]; rfl)
  idem x := by
    change (S.read (energySymbol e) * S.read (energySymbol e)) x = _
    rw [← S.mul (energySymbol_bounded e) (energySymbol_bounded e)]
    have hs : (fun p => energySymbol e p * energySymbol e p) = energySymbol e := by
      funext p
      unfold energySymbol
      split <;> simp
    rw [hs]
    rfl

theorem JointSpectrum.nested {e f : ℝ} (h : e ≤ f) :
    S.cut e * S.cut f = S.cut e := by
  unfold JointSpectrum.cut
  rw [← S.mul (energySymbol_bounded e) (energySymbol_bounded f)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ e
  · simp [energySymbol,hp,hp.trans h]
  · simp [energySymbol,hp]

theorem JointSpectrum.cut_tendsto (x : H) :
    Tendsto (fun n : ℕ => S.cut n x) atTop (𝓝 x) := by
  have hf : BoundedSymbol (fun _ => 1) :=
    ⟨measurable_const,1,fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le⟩
  have hb (n : ℕ) (p : FourMomentum) : ‖energySymbol n p - 1‖ ≤ 1 := by
    unfold energySymbol
    split <;> simp
  have ht (p : FourMomentum) :
      Tendsto (fun n : ℕ => energySymbol n p) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p.1)]
      with n hn
    exact (if_pos hn).symm
  have ha := S.strong (fun n : ℕ => energySymbol n) _ (fun _ => energySymbol_bounded _)
    hf hb ht x
  rw [S.one] at ha
  exact ha

#print axioms XuGap.JointSpectrum.support_future
#print axioms XuGap.JointSpectrum.strong
#print axioms XuGap.energySymbol_unit
#print axioms XuGap.energySymbol_bounded
#print axioms XuGap.JointSpectrum.cut_band
#print axioms XuGap.JointSpectrum.nested
#print axioms XuGap.JointSpectrum.cut_tendsto

end XuGap
