import XuGap.InteriorAverage

/-!
# Averaged vacuum improvement without a common modulus at the cone

Only the local cost, total norm and rotation continuity are common.
The slicing measure, Hilbert space and entire rotation representation
are allowed to change between sectors.
-/
noncomputable section
open Real Filter Topology MeasureTheory Set
namespace XuGap

variable {Λ : Type*} {H : Λ → Type*}
    [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]
    [∀ l, CompleteSpace (H l)]
    {T : ∀ l, SpatialSpectrum (H l)} {R : ℝ} {v w : ∀ l, H l}

structure SectorOrbits (T : ∀ l, SpatialSpectrum (H l)) (R : ℝ) (v w : ∀ l, H l) where
  A : ∀ l, VacuumOrbit (T l) R (v l) (w l)
  total : ∃ C : ℝ, ∀ l, ((T l).μ (v l)).real univ ≤ C
  cost : ∃ C : ℝ, 0 < C ∧ ∀ l, vacuumCost R (v l) (w l) ≤ C
  rotation : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ l u a, |u| < δ → |a| < δ →
      vacuumCost R (v l-(A l).V u a (v l)) (w l-(A l).V u a (w l)) ≤ ε

variable (S : SectorOrbits T R v w) {K s : ℝ} {n : ℕ}
include S

theorem SectorOrbits.mean_mass (hk : 0 < K) (hs : 0 < s) (hn : 0 < n) :
    MeanSmall (fun l j => ((T l).μ (v l)).real
      (thinBand (s*trialEnergy j) ∩ massSlice (K*trialEnergy j) n) /
        (s*trialEnergy j)^2) := by
  let μ (l : Λ) := (T l).μ (v l)
  letI (l : Λ) : IsFiniteMeasure (μ l) := (T l).finite (v l)
  obtain ⟨C,hc,hh⟩ := S.cost
  obtain ⟨B,hb⟩ := S.total
  have hw := meanSmall_slice μ hk hn hb
  apply MeanSmall.approx (fun _ _ => div_nonneg measureReal_nonneg (sq_nonneg _))
  intro ε he
  let d := ε/(2*C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,hδ',hr⟩ := S.rotation (ε/4) (by positivity)
  refine ⟨_,hw.mul (show 0 ≤ 128/(δ*d)^2 by positivity),?_⟩
  have hl : Tendsto (fun j => s*trialEnergy j) atTop (𝓝 0) := by
    simpa only [mul_zero] using trialEnergy_limit.const_mul s
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with j hE
  intro l
  refine ((S.A l).bound_slice (K*trialEnergy j) n (mul_pos hs (trialEnergy_pos j))
    (le_of_lt hE) hd hδ hδ' (hr l)).trans ?_
  apply add_le_add
  · refine (add_le_add (mul_le_mul_of_nonneg_right (hh l) hd.le) le_rfl).trans_eq ?_
    unfold d
    field_simp
    ring
  exact le_of_eq (div_mul_eq_mul_div _ _ _).symm

theorem SectorOrbits.mean_column (hk : 0 < K) (hs : 0 < s) (hn : 0 < n)
    (W : Λ → ℕ → Set (ℝ × Spatial)) (hm : ∀ l j, MeasurableSet (W l j))
    (hw : ∀ l j, W l j ⊆ thinBand (s*trialEnergy j) ∩ massSlice (K*trialEnergy j) n) :
    MeanSmall (fun l j => ‖(T l).P (W l j) (v l)‖ / (s*trialEnergy j)) := by
  apply MeanSmall.of_square
  · exact fun _ j => div_nonneg (norm_nonneg _) (mul_pos hs (trialEnergy_pos j)).le
  refine MeanSmall.compare (fun _ _ => sq_nonneg _) (S.mean_mass hk hs hn) ?_
  exact Eventually.of_forall fun j l => by
    letI := (T l).finite (v l)
    rw [div_pow,← (T l).mass _ (hm l j)]
    exact div_le_div_of_nonneg_right (measureReal_mono (hw l j)) (sq_nonneg _)

#print axioms XuGap.SectorOrbits.mean_mass
#print axioms XuGap.SectorOrbits.mean_column
end XuGap
