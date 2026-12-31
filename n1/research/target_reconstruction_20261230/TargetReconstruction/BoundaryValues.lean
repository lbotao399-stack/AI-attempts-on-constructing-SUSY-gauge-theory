import TargetReconstruction.Statements
import TargetReconstruction.BoundaryValues.Tensor
import TargetReconstruction.BoundaryValues.Approach

/-! # Boundary values against all Schwartz functions

A function on the tube of slow growth has boundary values against products of test functions with compact support. Then it has the same
boundary values against products of all Schwartz functions (`BoundaryValues`). The factors are exchanged one at a time: the integrals are
bounded uniformly in the distance from the boundary, and compact supports are dense. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
namespace Boundary

/-- The real points as points of the complex space. -/
def realPoint {k : ℕ} (x : Fin k → Space) : Fin k → Fin 4 → ℂ := fun j μ => (x j μ : ℂ)

/-- The direction in which `Paper.shifted` leaves the real points. -/
def inward (k : ℕ) : Fin k → Fin 4 → ℂ := fun j μ => if μ = 3 then -((((k:ℝ) - (j.val:ℝ) : ℝ) : ℂ) * I) else 0

/-- The real direction that belongs to `inward`: a translation in time. -/
def timeStep (k : ℕ) : Fin k → Space := fun j => ((k:ℝ) - (j.val:ℝ)) • EuclideanSpace.single 3 1

theorem shifted_eq {k : ℕ} (ε : ℝ) (x : Fin k → Space) : shifted ε x = realPoint x + (ε:ℂ) • inward k := by
  funext j μ
  simp only [shifted, realPoint, inward, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast; ring
  · simp

theorem realPoint_step {k : ℕ} (x : Fin k → Space) (t : ℝ) :
    realPoint (x + t • timeStep k) = realPoint x + ((t:ℂ) * I) • inward k := by
  funext j μ
  simp only [realPoint, inward, timeStep, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  split_ifs
  · push_cast
    linear_combination ((t:ℂ) * ((k:ℂ) - (j.val:ℂ))) * I_mul_I
  · simp

theorem continuous_realPoint (k : ℕ) : Continuous (realPoint : (Fin k → Space) → _) := by
  unfold realPoint
  fun_prop

/-- The tube is open. -/
theorem isOpen_tube (k : ℕ) : IsOpen (tube k) := by
  simp only [tube, Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
  rw [Set.setOf_and]
  refine (isOpen_lt ?_ continuous_const).inter (isOpen_lt continuous_const ?_)
  · fun_prop
  · unfold lorentzForm
    fun_prop

/-- The shifted points lie in the tube. -/
theorem shifted_mem_tube {k : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin k → Space) : shifted ε x ∈ tube k := by
  intro i j hij
  have him : ∀ μ, (shifted ε x i μ - shifted ε x j μ).im = if μ = 3 then -(ε * ((j.val:ℝ) - (i.val:ℝ))) else 0 := by
    intro μ
    simp only [shifted, sub_im, ofReal_im]
    split_ifs
    · rw [mul_I_im, mul_I_im, ofReal_re, ofReal_re]; ring
    · simp
  have hij' : (0:ℝ) < (j.val:ℝ) - (i.val:ℝ) := sub_pos.2 (by exact_mod_cast hij)
  have hp : 0 < ε * ((j.val:ℝ) - (i.val:ℝ)) := mul_pos hε hij'
  refine ⟨by rw [him, if_pos rfl]; linarith, ?_⟩
  simp only [him, lorentzForm, metric, Fin.sum_univ_four]
  simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, if_true, if_false]
  nlinarith

/-- The hypotheses of the statement give the general situation of `Approach`. -/
theorem approach {k : ℕ} {W : (Fin k → Fin 4 → ℂ) → ℂ} (hW : DifferentiableOn ℂ W (tube k)) {C : ℝ} {N : ℕ}
    (hb : ∀ ε > 0, ∀ x : Fin k → Space, ‖W (shifted ε x)‖ ≤ C * (1 + ‖x‖)^N * (ε + ε⁻¹)^N) :
    Approach (tube k) W realPoint (inward k) (timeStep k) |C| N where
  isOpen := isOpen_tube k
  hol := hW
  cont := continuous_realPoint k
  line := realPoint_step
  mem ε hε x := by rw [← shifted_eq]; exact shifted_mem_tube hε x
  nonneg := abs_nonneg C
  bound ε hε x := by
    rw [← shifted_eq]
    exact (hb ε hε x).trans (by gcongr; exact le_abs_self C)

end Boundary

open Boundary in
/-- **Boundary values against all Schwartz functions.** -/
theorem boundaryValues : BoundaryValues := by
  intro k W L hW ⟨C,N,hb⟩ hL hlim
  have A := approach hW hb
  obtain ⟨Q,hQ,hQ0,hQb⟩ := A.uniform volume
  -- the integrals of the statement are the pairings with the product
  have he : ∀ (h : Fin k → Test) (ε : ℝ), ∫ x : Fin k → Space, (∏ j, h j (x j)) * W (shifted ε x) =
      pairing volume W realPoint (inward k) ε (tensor h) := fun h ε => by
    simp only [Boundary.pairing, tensor_apply, shifted_eq]
  have key : ∀ (s : Finset (Fin k)) (h : Fin k → Test), (∀ j, j ∉ s → HasCompactSupport (h j)) →
      Tendsto (fun ε => pairing volume W realPoint (inward k) ε (tensor h)) (𝓝[>] 0) (𝓝 (L h)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h hs
      simpa only [he] using hlim h fun j => hs j (Finset.notMem_empty j)
    | insert i s _ ih =>
      intro h hs
      rw [Metric.tendsto_nhds]
      intro δ hδ
      -- a factor with compact support that is close to `h i`
      have h1 : Continuous fun f : Test => Q (tensorCLM h i (h i - f)) :=
        hQ.comp ((tensorCLM h i).continuous.comp (continuous_const.sub continuous_id))
      have h2 : Continuous fun f : Test => ‖L (Function.update h i f) - L h‖ := ((hL i h).sub continuous_const).norm
      have hU : IsOpen {f : Test | Q (tensorCLM h i (h i - f)) < δ/3 ∧ ‖L (Function.update h i f) - L h‖ < δ/3} :=
        (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
      have hmem : h i ∈ {f : Test | Q (tensorCLM h i (h i - f)) < δ/3 ∧ ‖L (Function.update h i f) - L h‖ < δ/3} := by
        constructor
        · rw [sub_self, map_zero, hQ0]; positivity
        · rw [Function.update_eq_self, sub_self, norm_zero]; positivity
      obtain ⟨f,hfc,hf1,hf2⟩ := (dense_compact (E := Space)).exists_mem_open hU ⟨h i,hmem⟩
      have hs' : ∀ j, j ∉ s → HasCompactSupport (Function.update h i f j) := by
        intro j hj
        rcases eq_or_ne j i with rfl | hji
        · rw [Function.update_self]; exact hfc
        · rw [Function.update_of_ne hji]
          exact hs j fun hm => (Finset.mem_insert.1 hm).elim hji hj
      have ht := Metric.tendsto_nhds.1 (ih _ hs') (δ/3) (by positivity)
      have h01 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε using ⟨hε.1,hε.2.le⟩
      filter_upwards [ht, h01] with ε h3 hε
      rw [dist_eq_norm] at h3 ⊢
      have h4 : pairing volume W realPoint (inward k) ε (tensorCLM h i (h i - f)) =
          pairing volume W realPoint (inward k) ε (tensor h) -
            pairing volume W realPoint (inward k) ε (tensor (Function.update h i f)) := by
        rw [map_sub, A.pairing_sub volume hε.1, tensorCLM_apply, tensorCLM_apply, Function.update_eq_self]
      have h5 := (hQb (tensorCLM h i (h i - f)) ε hε.1 hε.2).trans_lt hf1
      rw [h4] at h5
      set a := pairing volume W realPoint (inward k) ε (tensor h)
      set b := pairing volume W realPoint (inward k) ε (tensor (Function.update h i f))
      calc ‖a - L h‖ = ‖(a - b) + (b - L (Function.update h i f)) + (L (Function.update h i f) - L h)‖ := by
            congr 1; ring
        _ ≤ ‖a - b‖ + ‖b - L (Function.update h i f)‖ + ‖L (Function.update h i f) - L h‖ := norm_add₃_le
        _ < δ := by linarith
  intro h
  constructor
  · intro ε hε
    simpa only [tensor_apply, shifted_eq] using A.integrable volume hε (tensor h)
  · simpa only [he] using key Finset.univ h fun j hj => absurd (Finset.mem_univ j) hj

end
end TargetReconstruction
