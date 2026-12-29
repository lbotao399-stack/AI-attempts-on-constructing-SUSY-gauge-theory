import XuGap.Sprint12JointForm
import XuGap.FourGenerators

/-!
# First moment on the very same joint translation measure

The time generator is identified by IsTranslationGenerator. All integrals
use the original vector's measure, including any spectral atom at zero.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
namespace XuGap.Sprint12
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : JointSpectrum H) (S : Superalgebra T.resolution.smooth)
  (g : IsTranslationGenerator T 0 (S.P 0))

def moment (x : H) : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal p.1 ∂T.μ x

theorem timeOnCut (n : ℕ) (x : H) :
    (S.P 0 (cut g.cutoff n x) : H) = T.HP n x := by
  let u := cut g.cutoff n x
  have fixed : T.cut n (S.P 0 u) = (S.P 0 u : H) := by
    rw [g.cutoff.reduce n (Nat.cast_nonneg n) u]
    have eq : (⟨T.cut n u, g.cutoff.domain n (Nat.cast_nonneg n) u⟩ : T.resolution.smooth) = u :=
      Subtype.ext (g.cutoff.core_fixed (Nat.cast_nonneg n) x)
    rw [eq]
  change (S.P 0 u : H) = _
  rw [← fixed, g.energy n (Nat.cast_nonneg n)]
  change (T.HP n * T.cut n) x = _
  have hcomm : Commute (T.HP n) (T.cut n) := T.cut_comm (firstMoment_bounded n) n
  rw [hcomm.eq, T.cut_HP, min_self]

theorem cutMoment (x : H) (n : ℕ) :
    cutEnergy S g.cutoff x n = (⟪x,T.HP n x⟫_ℂ).re := by
  change (⟪T.cut n x,(S.P 0 (cut g.cutoff n x) : H)⟫_ℂ).re = _
  rw [timeOnCut T S g, (T.cut_band n).hermitian, ← ContinuousLinearMap.mul_apply, T.cut_HP, min_self]

theorem moment_eq (x : H) :
    moment T x = ⨆ n : ℕ, ENNReal.ofReal (cutEnergy S g.cutoff x n) := by
  let A := fun n : ℕ => {p : FourMomentum | p.1 ≤ (n:ℝ)}
  let f := fun p : FourMomentum => ENNReal.ofReal p.1
  have am (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_fst measurable_const
  have mono : Monotone (fun n : ℕ => (A n).indicator f) := by
    intro n m h p
    by_cases ha : p ∈ A n
    · have hb : p ∈ A m := le_trans (show p.1 ≤ (n : ℝ) from ha) (Nat.cast_le.mpr h)
      simp [ha,hb]
    · simp [ha]
  have sup (p : FourMomentum) : (⨆ n, (A n).indicator f p) = f p := by
    obtain ⟨n,hn⟩ := exists_nat_gt p.1
    have hm : p ∈ A n := hn.le
    refine le_antisymm (iSup_le fun i => ?_) ?_
    · by_cases hp : p ∈ A i <;> simp [hp]
    · exact le_iSup_of_le n (by simp [hm])
  have lm := lintegral_iSup (f := fun n => (A n).indicator f) (μ := T.μ x)
    (fun n => (measurable_fst.ennreal_ofReal : Measurable f).indicator (am n)) mono
  refine (lintegral_congr (μ := T.μ x) (fun p => (sup p).symm)).trans (lm.trans ?_)
  apply iSup_congr
  intro n
  rw [lintegral_indicator (am n), cutMoment T S g]
  exact T.spectral n x

theorem finite_iff (x : H) : Form S g.cutoff x ↔ moment T x ≠ ∞ := by
  constructor
  · rintro ⟨K,k⟩
    rw [moment_eq T S g]
    exact ne_of_lt (lt_of_le_of_lt (iSup_le fun n => ENNReal.ofReal_le_ofReal (k n))
      ENNReal.ofReal_lt_top)
  intro h
  refine ⟨(moment T x).toReal, fun n => (ENNReal.ofReal_le_iff_le_toReal h).mp ?_⟩
  rw [moment_eq T S g]
  exact le_iSup (fun i => ENNReal.ofReal (cutEnergy S g.cutoff x i)) n

theorem energy_eq {x : H} (h : Form S g.cutoff x) :
    energy S g.cutoff x = (moment T x).toReal := by
  have ht := (finite_iff T S g x).mp h
  obtain ⟨K,hK⟩ := h
  have hb : BddAbove (Set.range (cutEnergy S g.cutoff x)) := ⟨K,Set.forall_mem_range.mpr hK⟩
  have hn : 0 ≤ energy S g.cutoff x := (S.positive (cut g.cutoff 0 x)).trans (le_ciSup hb 0)
  apply le_antisymm
  · refine ciSup_le fun n => (ENNReal.ofReal_le_iff_le_toReal ht).mp ?_
    rw [moment_eq T S g]
    exact le_iSup (fun i => ENNReal.ofReal (cutEnergy S g.cutoff x i)) n
  · rw [← ENNReal.le_ofReal_iff_toReal_le ht hn, moment_eq T S g]
    exact iSup_le fun n => ENNReal.ofReal_le_ofReal (le_ciSup hb n)

variable [CompleteSpace H]
include g

theorem physicalDomain (x : H) :
    (∀ k, x ∈ (op (realQ S k)).closure.domain) ↔ moment T x ≠ ∞ :=
  (realDomain S g.cutoff x).trans (finite_iff T S g x)

theorem physicalCost {x : H} {y : Index → H} (h : (x,y) ∈ closure (coreColumn S)) :
    moment T x ≠ ∞ ∧ (∑ k, ‖y k‖^2) = 8 * (moment T x).toReal := by
  have hy := (jointClosure S g.cutoff x y).mp h
  have hx := (columnDomain S g.cutoff x).mp ⟨y,hy⟩
  exact ⟨(finite_iff T S g x).mp hx, (jointCost S g.cutoff hy).trans
    (congrArg (8 * ·) (energy_eq T S g hx))⟩

end XuGap.Sprint12

#print axioms XuGap.Sprint12.timeOnCut
#print axioms XuGap.Sprint12.cutMoment
#print axioms XuGap.Sprint12.moment_eq
#print axioms XuGap.Sprint12.finite_iff
#print axioms XuGap.Sprint12.energy_eq
#print axioms XuGap.Sprint12.physicalDomain
#print axioms XuGap.Sprint12.physicalCost
