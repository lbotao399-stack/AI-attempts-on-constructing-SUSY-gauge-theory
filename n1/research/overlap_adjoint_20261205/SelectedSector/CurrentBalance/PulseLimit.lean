import SelectedSector.NativePulse

/-! Fixed period, vanishing lattice spacing and only then the thin-time limit. The factor R^3 is from the unnormalized spatial profile on both copies. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff

variable {P : CurrentProfile} {u : ℝ} (T : CurrentTest P)

variable {tr : Trajectory} {D : Notes tr} {i : ℕ} (U : TimeCurrent D)

theorem pulseForm_limit {a : ℕ → Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → ℝ}
    (lim : ∀ j k, Tendsto (fun n => a n j k) atTop (𝓝 (b j k))) :
    Tendsto (fun n => pulseForm (a n)) atTop (𝓝 (pulseForm b)) :=
  tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ => (lim j k).const_mul _

structure CurrentTest.reads (T : CurrentTest P) (hu : 0 < u) (i : ℕ) (U : TimeCurrent D)
    (c : ℕ → ℕ) (f : ℝ → ℝ) : Prop where
  entries : ∃ a : ℕ → Fin 4 → Fin 4 → ℝ,
    (∀ k j l, Tendsto (fun n => U.trace i (c n) (T.mark hu k j) (T.mark hu k l))
      atTop (𝓝 (a k j l))) ∧
    ∀ j l, Tendsto (fun k => a k j l) atTop
      (𝓝 ((u^5)^3 * f (pulseTime ((u^4)⁻¹) j + pulseTime ((u^4)⁻¹) l)))

theorem CurrentTest.reads.positive {hu : 0 < u} {c : ℕ → ℕ} {f : ℝ → ℝ}
    (hu' : 2 ≤ u) (room : 4*u^5 ≤ tr.side i) (p : positivePlane D i)
    (hc : StrictMono c) (data : T.reads hu i U c f) :
    0 ≤ reflectedPulse ((u^4)⁻¹) f := by
  obtain ⟨a,lim,read⟩ := data.entries
  have pos (k : ℕ) : 0 ≤ pulseForm (a k) := by
    have h := pulseForm_limit (a:=fun n j l =>
      U.trace i (c n) (T.mark hu k j) (T.mark hu k l)) (lim k)
    apply le_of_forall_pos_le_add
    intro η he
    have v := ge_of_tendsto h
      (hc.tendsto_atTop.eventually (TimeCurrent.positive T U hu' room p k he))
    linarith only [v]
  have h := pulseForm_limit (a:=a)
    (b:=fun j l => (u^5)^3 * f (pulseTime ((u^4)⁻¹) j + pulseTime ((u^4)⁻¹) l)) read
  have b := ge_of_tendsto h (Eventually.of_forall pos)
  rw [show pulseForm (fun j l => (u^5)^3 * f (pulseTime ((u^4)⁻¹) j + pulseTime ((u^4)⁻¹) l)) =
    reflectedPulse ((u^4)⁻¹) (fun t => (u^5)^3 * f t) from (reflectedPulse_eq ((u^4)⁻¹) (fun t => (u^5)^3 * f t)).symm] at b
  rw [pulse_scale] at b
  exact nonneg_of_mul_nonneg_right b (by positivity)

#print axioms XuGap.SelectedSector.pulseForm_limit
#print axioms XuGap.SelectedSector.CurrentTest.reads
#print axioms XuGap.SelectedSector.CurrentTest.reads.positive
end XuGap.SelectedSector
