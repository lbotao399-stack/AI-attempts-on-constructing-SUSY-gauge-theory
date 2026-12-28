import XuGap.KernelOrder
import XuGap.KernelLimit
import XuGap.SegmentIntegral

/-!
# A spacelike expansion just near the lower endpoint

The time variable is minus log radius. A single weighted remainder
is required at sufficiently large times on this ray. The definition
imposes no measurability condition on the operator remainder.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {M : ℝ → ℝ → H →L[ℂ] H} {T : ℝ}

structure ShortExpansion (S : JointSpectrum H) (M : ℝ → ℝ → H →L[ℂ] H) where
  order : ℕ
  n : ℕ
  c : Fin n → ℝ → ℂ
  O : Fin n → H →L[ℂ] H
  R : ℝ → H →L[ℂ] H
  local_c : ∀ i t, 0 ≤ t → IntervalIntegrable (c i) volume 0 t
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ‖R t‖ ≤ C * Real.exp (-δ * t)
  near : ∀ᶠ t in atTop, ∀ c₀, 0 < c₀ →
    S.restore order ((∑ i, c i t • O i) + R t) c₀ = M c₀ (-t)

structure AnnularCuts (S : JointSpectrum H) (M : ℝ → ℝ → H →L[ℂ] H) : Prop where
  cont : ∀ c, 0 < c → Continuous (M c)
  bounds : ∀ T : ℝ, 0 ≤ T → ∃ m K, ∀ t ∈ Icc 0 T,
    CoherentSlice S physicalUnit (fun c => M c (-t)) ∧
    SliceGrowth (fun c => M c (-t)) m K

variable (A : ShortExpansion S M)

def ShortExpansion.raw (t : ℝ) := (∑ i, A.c i t • A.O i) + A.R t

theorem ShortExpansion.late :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ c, 0 < c →
      S.restore A.order (A.raw t) c = M c (-t) := by
  obtain ⟨T,h⟩ := eventually_atTop.mp A.near
  exact ⟨max T 0,le_max_right _ _,fun t ht => h t ((le_max_left _ _).trans ht)⟩

theorem ShortExpansion.c_meas (i : Fin A.n) :
    AEStronglyMeasurable (A.c i) (volume.restrict (Ioi 0)) := by
  have e : Ioi (0:ℝ) = ⋃ j : ℕ, Ioc 0 (j:ℝ) := by
    ext t
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    exact ⟨fun h => ⟨_,h,(exists_nat_ge t).choose_spec⟩,fun ⟨_,h,_⟩ => h⟩
  rw [e]
  apply AEStronglyMeasurable.iUnion
  intro j
  have hj : (0 : ℝ) ≤ j := by positivity
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hj).mp
    (A.local_c i j hj)).aestronglyMeasurable

#print axioms XuGap.ShortExpansion.late
#print axioms XuGap.ShortExpansion.c_meas

end XuGap
