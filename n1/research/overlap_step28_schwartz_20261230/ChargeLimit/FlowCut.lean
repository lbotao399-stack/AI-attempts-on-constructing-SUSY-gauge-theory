import ChargeLimit.FlowCharacter

/-! A compact Fourier cutoff approximates a symbol uniformly on
the translation character space. It preserves the value at zero. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

open Tubes Metric

lemma cone.component (hp : cone p) (i : Fin 4) : |p i| ≤ p 3 := by
  have hv : weakFuture (WithLp.toLp 2 p) := hp
  cases i using Fin.lastCases with
  | last => exact (abs_of_nonneg hp.1).le
  | cast i =>
    have hh := PiLp.norm_apply_le (spacePart (WithLp.toLp 2 p)) i
    exact (Real.norm_eq_abs _).symm.le.trans (hh.trans hv.bound)

lemma frequency_ball (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, cone p → p 3 ≤ B → freq p ∈ closedBall (0:X) r := by
  let J : Set (Fin 4 → ℝ) := Icc (fun _ => -B) (fun _ => B)
  have hc : Continuous freq := by unfold freq; fun_prop
  have hi : IsCompact J := isCompact_Icc
  obtain ⟨r,hr⟩ := (hi.image hc).isBounded.subset_closedBall (0:X)
  refine ⟨max r 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun p hp hB =>
    closedBall_subset_closedBall (le_max_left _ _) (hr (mem_image_of_mem freq ?_))⟩
  exact ⟨fun i => (abs_le.mp ((hp.component i).trans hB)).1,
    fun i => (abs_le.mp ((hp.component i).trans hB)).2⟩

def Vanishing (w : X → ℂ) : Prop :=
  ContDiff ℝ ∞ w ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ p, cone p → B ≤ p 3 → ‖w (freq p)‖ < ε

variable {w : X → ℂ} {ε : ℝ}

theorem Vanishing.cut (h : Vanishing w) (he : 0 < ε) :
    ∃ f : Test, f 0 = w 0 ∧ ∀ p, cone p → ‖w (freq p) - f (freq p)‖ < ε := by
  obtain ⟨B,hB⟩ := h.2 ε he
  obtain ⟨r,hr,hr'⟩ := frequency_ball B
  let b : ContDiffBump (0:X) := ⟨r,r+1,hr,lt_add_one _⟩
  let f : Test := ((b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).mul_right
    (f':=w)).toSchwartzMap ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul h.1)
  have hf (x : X) : f x = (b x : ℂ) * w x := rfl
  refine ⟨f,by rw [hf,b.one_of_mem_closedBall (mem_closedBall_self hr.le),ofReal_one,one_mul],
    fun p hp => ?_⟩
  rcases le_total (p 3) B with hle|hge
  · rw [hf,b.one_of_mem_closedBall (hr' _ hp hle),ofReal_one,one_mul,sub_self,norm_zero]
    exact he
  rw [hf,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr b.le_one)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ b.nonneg)).trans_lt
    (hB _ hp hge)

theorem Vanishing.approx (h : Vanishing w) (hr : Forward R) (he : 0 < ε) :
    ∃ f : Test, f 0 = w 0 ∧ ∀ φ : R.Character, ‖signal R w φ - φ (R.A (𝓕 f))‖ < ε := by
  obtain ⟨f,hf,hp⟩ := h.cut he
  refine ⟨f,hf,fun φ => ?_⟩
  rw [smear_signal]
  by_cases hl : Live φ
  · rw [hl.signal_eq,hl.signal_eq]
    exact hp _ (hl.allowed hr)
  rw [silent hl,silent hl,sub_self,norm_zero]
  exact he

end ChargeLimit.Heat
