import ChargeLimit.TimePositive
import Mathlib.MeasureTheory.Integral.Prod

/-! A single signed smooth time profile supported strictly on the
positive side. Its quadratic form only sees separated pairs. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {a b c e : ℝ} {P H : ℝ → ℝ}
variable {k l : ℝ → ℝ} {η : Fin n → ℝ → ℝ}

structure TimeTest (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  pos : tsupport k ⊆ Ioi 0

def times (k l : ℝ → ℝ) (p : ℝ × ℝ) := k p.1 * l p.2

def entry (f k l : ℝ → ℝ) (p : ℝ × ℝ) := times k l p * f (p.1 + p.2)

def cross (f k l : ℝ → ℝ) := ∫ p, entry f k l p ∂(volume.prod volume)

def Smeared (f : ℝ → ℝ) : Prop := ∀ k : ℝ → ℝ, TimeTest k → 0 ≤ cross f k k

lemma TimeTest.combo (d : ∀ i, TimeTest (η i)) (w : Fin n → ℝ) :
    TimeTest (fun u => ∑ i, w i * η i u) := by
  let S := ⋃ i, tsupport (η i)
  have hc : IsCompact S := isCompact_iUnion (fun i => (d i).compact.isCompact)
  have hs : Function.support (fun u => ∑ i, w i * η i u) ⊆ S := by
    intro u hu
    by_contra h
    have hx (i : Fin n) : η i u = 0 := image_eq_zero_of_notMem_tsupport
      (fun hi => h (mem_iUnion.mpr ⟨i,hi⟩))
    exact hu (by simp [hx])
  exact ⟨ContDiff.sum fun i _ => contDiff_const.mul (d i).smooth,
    HasCompactSupport.of_support_subset_isCompact hc hs,
    (closure_minimal hs hc.isClosed).trans (iUnion_subset fun i => (d i).pos)⟩

lemma entry_off (f : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∉ tsupport k ×ˢ tsupport l) :
    entry f k l p = 0 := by
  by_cases hk : p.1 ∈ tsupport k
  · have hl : p.2 ∉ tsupport l := fun hl => hp ⟨hk,hl⟩
    simp [entry,times,image_eq_zero_of_notMem_tsupport hl]
  simp [entry,times,image_eq_zero_of_notMem_tsupport hk]

lemma entry_integrable (hf : ContinuousOn f (Ioi 0)) (hk : TimeTest k) (hl : TimeTest l) :
    Integrable (entry f k l) (volume.prod volume) := by
  have hc := hk.compact.isCompact.prod hl.compact.isCompact
  refine Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.of_support_subset_isCompact hc
      (fun p hp => by_contra fun he => hp (entry_off f he)))
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p ∈ tsupport k ×ˢ tsupport l
  · have hu : 0 < p.1 + p.2 := add_pos (hk.pos hp.1) (hl.pos hp.2)
    exact (((hk.smooth.continuous.comp continuous_fst).mul
      (hl.smooth.continuous.comp continuous_snd)).continuousAt).mul
      ((hf.continuousAt (isOpen_Ioi.mem_nhds hu)).comp (f:=fun q : ℝ × ℝ => q.1+q.2)
        ((continuous_fst.add continuous_snd).continuousAt))
  · refine (continuousAt_const (y:=(0:ℝ))).congr ?_
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact (entry_off f hq).symm

end ChargeLimit.VacuumSign
