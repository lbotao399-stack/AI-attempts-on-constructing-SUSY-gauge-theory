import XuGap.CommonWard
import XuGap.VacuumAtom

/-!
# The common threshold after extraction of the physical data

Constants and vacuum tests are chosen after extracting a subsequence.
The returned cutoff precedes the choice of the sector and coupling.
This implication assumes the estimates in ExtractedTrials.
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal
namespace XuGap

/-- Each extracted family permits moving labels in the mean and lift.
The bound, tests, and radius may all depend on the extraction. -/
def ExtractedTrials {Λ : Type*} (B G : Λ → ℝ → ℝ) : Prop :=
  ∀ a : ℕ → Λ, ∃ (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℝ) (C T r : ℝ),
    Tendsto w atTop atTop ∧ 0 < r ∧
    (∀ k, TrialEstimates (B (a (w k))) (G (a (w k))) C T r) ∧
    (∀ K, MeanSmall (f K)) ∧
    ∀ s j : ℕ → ℕ, Tendsto j atTop atTop →
      (∀ K, Tendsto (fun m => f K (s m) (j m)) atTop (𝓝 0)) →
      Tendsto (fun m => B (a (w (s m))) (trialEnergy (j m)) /
        trialEnergy (j m)^5) atTop (𝓝 0)

/-- Obtain one empty band including its upper endpoint. -/
theorem extracted_empty_band {Λ : Type*} {B G : Λ → ℝ → ℝ}
    (h : ExtractedTrials B G) :
    ∃ b : ℝ, 0 < b ∧ ∀ l x, 0 < x → x ≤ b → B l x = 0 := by
  by_contra! bad
  have fail (n : ℕ) : ∃ l x, 0 < x ∧ x ≤ trialEnergy n ∧ B l x ≠ 0 :=
    bad (trialEnergy n) (trialEnergy_pos n)
  choose a x hpos hle hne using fail
  obtain ⟨w, f, C, T, r, hw, hr, trial, means, lift⟩ := h a
  obtain ⟨d, hd, zero⟩ := common_empty_band (C := 2*C) (T := T) means
    (fun k => B (a (w k))) (fun k => G (a (w k))) hr
    (fun k => (trial k).mono) (fun k _ => (trial k).normalize) lift
  obtain ⟨k, hk⟩ := ((trialEnergy_limit.comp hw).eventually
    (gt_mem_nhds (show (0:ℝ) < 2*d by positivity))).exists
  have le : x (w k) ≤ 2*d := (hle _).trans (le_of_lt hk)
  exact hne _ (le_antisymm (((trial k).mono _ _ (hpos _) le).trans_eq (zero k))
    ((trial k).field _))

variable {L X V ι : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [MeasurableSpace V] [SecondCountableTopology V] [Fintype ι] [Nonempty ι]
    {H : L → Type*} [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]

/-- L labels all good sectors, possibly drawn from many theories.
For each t, idx specifies the labels in that theory's decomposition.
There is no measure or topology on the set of theories. -/
theorem extracted_family_gap {T : Type*} {Λ : T → Type*} [∀ t, MeasurableSpace (Λ t)]
    {G : T → Type*} [∀ t, NormedAddCommGroup (G t)] [∀ t, InnerProductSpace ℂ (G t)]
    {α : L → Type*} (ν : Measure X)
    (U : ∀ l, X → H l →L[ℂ] H l) (Ω : ∀ l, H l) (u : ∀ l, α l → H l)
    (P HP : ∀ l, ℝ → H l →L[ℂ] H l)
    (D : ∀ l, ι → ℝ → H l →L[ℂ] H l) (grad : L → ℝ → ℝ)
    (trial : ExtractedTrials (fun l => magnitude (D l)) grad)
    (μ : ∀ l, H l → Measure (ℝ × V))
    (cyclic : ∀ l, Dense (↑(Submodule.span ℂ (range (u l))) : Set (H l)))
    (ward : ∀ l d, 0 < d →
      WardBand ν (U l) (Ω l) (u l) (P l d) (P l (2*d)) (HP l d) (fun i => D l i (2*d)))
    (fixes : ∀ l d, 0 < d → P l d (Ω l) = Ω l)
    (unique : ∀ l d, 0 < d → ∀ v, HP l d v = 0 →
      P l d v ∈ Submodule.span ℂ ({Ω l} : Set (H l)))
    (spectral : ∀ l d, 0 < d → ∀ v,
      (∫⁻ p in {p : ℝ × V | p.1 ≤ d}, ENNReal.ofReal p.1 ∂μ l v) =
        ENNReal.ofReal (⟪v, HP l d v⟫_ℂ).re)
    (future : ∀ l, ∀ p ∈ jointSupport (μ l), ‖p.2‖ ≤ p.1)
    (boost : ∀ l, ∀ p ∈ jointSupport (μ l), ∀ a : ℝ, 0 < a →
      ∃ q ∈ jointSupport (μ l), q.1 = (a * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/a)/2)
    (idx : ∀ t, Λ t → L) (η : ∀ t, Measure (Λ t)) (ρ : ∀ t, G t → Measure (ℝ × V))
    (disintegrate : ∀ t (v : G t), ∃ a : ∀ k, H (idx t k), ∀ A, IsOpen A →
      ρ t v A = ∫⁻ k, μ (idx t k) (a k) A ∂(η t))
    (E : ∀ t, ℝ → G t →L[ℂ] G t) (Q : ∀ t, G t →L[ℂ] G t)
    (cut : ∀ t d, 0 ≤ d → ∀ x, ⟪E t d x,x⟫_ℂ = ↑((ρ t x).real {p | p.1 ≤ d}))
    (atom : ∀ t x, ⟪Q t x,x⟫_ℂ = ↑((ρ t x).real {0})) :
    ∃ d : ℝ, 0 < d ∧
      (∀ l, HP l d = 0 ∧
        LinearMap.range (P l d).toLinearMap = Submodule.span ℂ ({Ω l} : Set (H l)) ∧
        ∀ p ∈ jointSupport (μ l), p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2) ∧
      (∀ t, E t d = Q t ∧
        ∀ p ∈ jointSupport (ρ t), p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨b, hb, hz⟩ := extracted_empty_band trial
  let d := b/4
  have hd : 0 < d := by unfold d; positivity
  have vanish (l : L) (e : ℝ) (he : 0 < e) (le : 2*e ≤ b) : HP l e = 0 :=
    (ward l e he).zero_energy (cyclic l) (magnitude_zero _ _ (hz l _ (by positivity) le))
  have gap (l : L) (e : ℝ) (he : 0 < e) (le : 2*e ≤ b) :=
    sector_invariant_mass (μ l) (HP l) (spectral l) (future l) (boost l) he (vanish l e he le)
  have sm : 2*d ≤ b := by unfold d; linarith
  refine ⟨d, hd, ?_, ?_⟩
  · intro l
    have hp := vanish l d hd sm
    exact ⟨hp, vacuum_range _ _ _ (fixes l d hd) (unique l d hd) hp, gap l d hd sm⟩
  · intro t
    have cone := integrated_future (η t) (fun k => μ (idx t k)) (ρ t)
      (Eventually.of_forall fun k => future (idx t k)) (disintegrate t)
    have big := integrated_mass (η t) (fun k => μ (idx t k)) (ρ t)
      (Eventually.of_forall fun k => gap (idx t k) (2*d) (by positivity)
        (by unfold d; linarith)) (disintegrate t)
    exact ⟨low_projection_eq_atom cone big hd.le (by linarith) (E t d) (Q t) (cut t d hd.le)
      (atom t), integrated_mass (η t) (fun k => μ (idx t k)) (ρ t)
        (Eventually.of_forall fun k => gap (idx t k) d hd sm) (disintegrate t)⟩

#print axioms XuGap.extracted_empty_band
#print axioms XuGap.extracted_family_gap
end XuGap
