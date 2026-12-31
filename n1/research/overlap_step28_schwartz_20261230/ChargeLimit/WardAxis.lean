import ChargeLimit.WardWrap
import ChargeLimit.WardMoving

/-! Compare the periodic neighbor to the translated sample. Only
one of the two candidate endpoints needs to be in the support. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {R : ℝ}

def axis (i : Fin k) (μ : Fin 4) : Points k :=
  Pi.single i (EuclideanSpace.single μ 1)

def next (y : Fin k → Lattice N) (i : Fin k) (μ : Fin 4) :=
  Function.update y i (y i + unitStep μ)

lemma coordinate (z : Points k) (i : Fin k) (μ : Fin 4) :
    |z i μ| ≤ ‖z‖ :=
  (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ _).trans (norm_le_pi_norm z i))

lemma sample_shift (ha : 0 < a) (hr : 2*(R+a) < (N:ℝ)*a)
    (y : Fin k → Lattice N) (i : Fin k) (μ : Fin 4)
    (h : ‖sample a (next y i μ)‖ ≤ R ∨ ‖sample a y + a • axis i μ‖ ≤ R) :
    sample a (next y i μ) = sample a y + a • axis i μ := by
  have hs : |a * (((y i μ + 1).valMinAbs):ℝ)| ≤ R ∨
      |a * ((y i μ).valMinAbs:ℝ) + a| ≤ R := by
    rcases h with h | h
    · left
      simpa [sample,next,position,unitStep] using (coordinate _ i μ).trans h
    right
    simpa [sample,axis,position,EuclideanSpace.single] using (coordinate _ i μ).trans h
  funext j
  by_cases hj : j = i
  · subst j
    ext ν
    by_cases hν : ν = μ
    · subst ν
      simp [sample,next,position,axis,unitStep,EuclideanSpace.single,
        local_step ha hr _ hs,mul_add]
    simp [sample,next,position,axis,unitStep,EuclideanSpace.single,hν]
  simp [sample,next,axis,hj]

theorem from_inside (ha : 0 < a) (hr : 2*(R+a) < (N:ℝ)*a)
    (hf : ∀ z ∈ tsupport f, ‖z‖ ≤ R) (y : Fin k → Lattice N) (i : Fin k) (μ : Fin 4) :
    f (sample a (next y i μ)) = shift f (-axis i μ) a (sample a y) := by
  rw [shifted,smul_neg,sub_neg_eq_add]
  by_cases h : ‖sample a (next y i μ)‖ ≤ R ∨ ‖sample a y + a • axis i μ‖ ≤ R
  · rw [sample_shift ha hr y i μ h]
  have hz : ∀ z, ¬ ‖z‖ ≤ R → f z = 0 :=
    fun z hn => Classical.byContradiction fun he => hn (hf z (subset_tsupport _ he))
  rw [hz _ (not_or.mp h).1,hz _ (not_or.mp h).2]

end ChargeLimit.LatticeWard
