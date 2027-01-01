import XuGap.ConeGeometry

/-!
# The exact image of the timelike energy cutoff
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def timelikeCut (E : ℝ) : Set Momentum :=
  {k | 0 ≤ k 0 ∧ k 0 ≤ E ∧ (k 1)^2 + (k 2)^2 + (k 3)^2 < (k 0)^2}

def forwardBoost (E : ℝ) (k : Momentum) := (boostTime E k,boostSpace E k)

def backwardBoost (E : ℝ) (p : ℝ × Spatial) : Momentum :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ![((p.1+p.2 2)*E+(p.1-p.2 2)/E)/2, p.2 0,p.2 1, ((p.1+p.2 2)*E-(p.1-p.2 2)/E)/2]

def boostedInterior (E : ℝ) := forwardBoost E '' timelikeCut E

variable {E : ℝ}

theorem timelikeCut_measurable (E : ℝ) : MeasurableSet (timelikeCut E) := by
  unfold timelikeCut
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const (by fun_prop)).measurableSet.inter
    ((isClosed_le (by fun_prop) continuous_const).measurableSet.inter
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet)

theorem backwardBoost_cont (E : ℝ) : Continuous (backwardBoost E) := by
  unfold backwardBoost
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : ℝ × Spatial => ((p.1+p.2 2)*E+(p.1-p.2 2)/E)/2)
    fun_prop
  · change Continuous (fun p : ℝ × Spatial => p.2 0)
    fun_prop
  · change Continuous (fun p : ℝ × Spatial => p.2 1)
    fun_prop
  · change Continuous (fun p : ℝ × Spatial => ((p.1+p.2 2)*E-(p.1-p.2 2)/E)/2)
    fun_prop

theorem backward_forward (he : 0 < E) (k : Momentum) :
    backwardBoost E (forwardBoost E k) = k := by
  obtain ⟨h,h'⟩ := boost_light E k
  ext i
  fin_cases i
  · change ((boostTime E k + boostSpace E k 2)*E+(boostTime E k-boostSpace E k 2)/E)/2 = k 0
    rw [h,h']
    field_simp
    ring
  · rfl
  · rfl
  · change ((boostTime E k + boostSpace E k 2)*E-(boostTime E k-boostSpace E k 2)/E)/2 = k 3
    rw [h,h']
    field_simp
    ring

theorem forward_backward (he : 0 < E) (p : ℝ × Spatial) :
    forwardBoost E (backwardBoost E p) = p := by
  have h₁ : backwardBoost E p 0 + backwardBoost E p 3 = (p.1+p.2 2)*E := by
    simp [backwardBoost]
    ring
  have h₂ : backwardBoost E p 0 - backwardBoost E p 3 = (p.1-p.2 2)/E := by
    simp [backwardBoost]
    ring
  obtain ⟨hu,hv⟩ := boost_light E (backwardBoost E p)
  rw [h₁,mul_div_cancel_right₀ _ he.ne'] at hu
  rw [h₂,mul_div_cancel₀ _ he.ne'] at hv
  apply Prod.ext
  · change boostTime E (backwardBoost E p) = p.1
    linarith
  · ext i
    fin_cases i
    · rfl
    · rfl
    · change boostSpace E (backwardBoost E p) 2 = p.2 2
      linarith

theorem boostedInterior_measurable (he : 0 < E) : MeasurableSet (boostedInterior E) := by
  have h : boostedInterior E = backwardBoost E ⁻¹' timelikeCut E := by
    ext p
    constructor
    · rintro ⟨k,hk,rfl⟩
      rwa [Set.mem_preimage,backward_forward he]
    · intro hp
      exact ⟨_,hp,forward_backward he p⟩
  rw [h]
  exact (timelikeCut_measurable _).preimage (backwardBoost_cont _).measurable

theorem boostedInterior_subset (he : 0 < E) (he' : E ≤ 1) :
    boostedInterior E ⊆ thinBand E := by
  rintro _ ⟨k,⟨h0,hE,hk⟩,rfl⟩
  exact boost_timelike hk h0 hE he he'

end XuGap
