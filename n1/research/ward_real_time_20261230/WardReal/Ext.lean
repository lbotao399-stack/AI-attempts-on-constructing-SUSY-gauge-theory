import Recon.Proof.WedgeExchange
import Recon.Proof.SwapPoints
import Recon.Proof.Swap

/-! # One function for both orders of two neighbours

`ext` is the function in the tube, on the other side the function with the two neighbours exchanged, and between them its boundary value. It is continuous on
the union `reg` of the tube, the exchanged tube, and the points whose neighbours have a real spacelike difference. -/

noncomputable section

open scoped Topology Classical
open MeasureTheory Filter Set Function Complex GoT LatticeGap LatticeDag LatticeDag.FieldNodes Recon Recon.Wedge

namespace WardReal

variable {n : ℕ}

/-- The points in the tube, with the two neighbours in either order, and the points with a real spacelike difference. -/
def reg (i j : Fin n) : Set (Fin n → Fin 4 → ℂ) :=
  {p | p ∈ tube n ∨ p ∘ Equiv.swap i j ∈ tube n ∨ ∃ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 ∧ p ∈ atWedge e i j}

/-- The common function. -/
def ext (W : (Fin n → Label) → (Fin n → Fin 4 → ℂ) → ℂ) (V : Fin n → Label) (s : ℂ) (i j : Fin n) (p : Fin n → Fin 4 → ℂ) : ℂ :=
  if p ∈ tube n then W V p else if p ∘ Equiv.swap i j ∈ tube n then s * W (V ∘ Equiv.swap i j) (p ∘ Equiv.swap i j) else limUnder (𝓝[tube n] p) (W V)

variable {i j : Fin n} (ij : i.val + 1 = j.val)
include ij

theorem tube_sign {p : Fin n → Fin 4 → ℂ} (h : p ∈ tube n) : 0 < (p j 0 - p i 0).im := (h i j ij).1

theorem swap_sign {p : Fin n → Fin 4 → ℂ} (h : p ∘ Equiv.swap i j ∈ tube n) : (p j 0 - p i 0).im < 0 := by
  have := (h i j ij).1
  simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, sub_im] at this ⊢
  linarith

/-- A point at the wedge is a limit of points in the tube. -/
theorem wedge_closure {e : Fin 3 → ℝ} {p : Fin n → Fin 4 → ℂ} (h : p ∈ atWedge e i j) : (𝓝[tube n] p).NeBot := by
  let q : ℝ → Fin n → Fin 4 → ℂ := fun ε a μ => p a μ + if j ≤ a ∧ μ = 0 then ε * I else 0
  have cq : Continuous q := by
    refine continuous_pi fun a => continuous_pi fun μ => ?_
    by_cases c : j ≤ a ∧ μ = 0
    · simp only [q, if_pos c]; fun_prop
    · simp only [q, if_neg c]; fun_prop
  have q0 : q 0 = p := by funext a μ; simp [q]
  have t : Tendsto q (𝓝[>] 0) (𝓝[tube n] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by have := (cq.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); rwa [q0] at this, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    rw [mem_tube]
    intro a b ab
    by_cases ai : a = i
    · obtain rfl : b = j := Fin.ext (by rw [← ab, ai, ij])
      subst ai
      have na : ¬ b ≤ a := by rw [Fin.le_def]; omega
      have r (μ) := h.2.1 μ
      refine ⟨?_, ?_⟩
      · have := r 0; simp only [sub_im] at this
        simp only [q, na, false_and, if_false, le_refl, true_and, if_true, add_zero, sub_im, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero]
        linarith
      · have z (s : Fin 3) : (q ε b s.succ - q ε a s.succ).im = 0 := by simpa [q, Fin.succ_ne_zero] using r s.succ
        simp only [z]
        have : (q ε b 0 - q ε a 0).im = ε := by
          have := r 0; simp only [sub_im] at this
          simp only [q, na, false_and, if_false, le_refl, true_and, if_true, add_zero, sub_im, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero]
          linarith
        rw [this]; simp; positivity
    · have same : j ≤ a ↔ j ≤ b := by
        have : a.val ≠ i.val := fun e => ai (Fin.ext e)
        rw [Fin.le_def, Fin.le_def]; omega
      have := h.1 a b ab ai
      have e1 (μ) : q ε b μ - q ε a μ = p b μ - p a μ := by simp only [q, same]; ring
      simp only [Fwd, e1]
      exact this
  exact neBot_of_le t

/-- **Both orders are one continuous function.** -/
theorem ext_continuous {S : Schwinger} {G : Points} {o : Ops} (ax : Axioms S G o) {W : (Fin n → Label) → (Fin n → Fin 4 → ℂ) → ℂ}
    (dW : ∀ V, DifferentiableOn ℂ (W V) (tube n)) (hW : ∀ V (x : Fin n → E4), (∀ i j, i < j → x i 0 < x j 0) → W V (euclid x) = G n x V)
    {V : Fin n → Label} {s : ℂ} (st : Statistics o (V i) (V j) s) : ContinuousOn (ext W V s i j) (reg i j) := by
  have oS : IsOpen {p : Fin n → Fin 4 → ℂ | p ∘ Equiv.swap i j ∈ tube n} := tube_open.preimage (comp_diff (Equiv.swap i j)).continuous
  rintro p (hp | hp | ⟨e, he, hp⟩)
  · refine ContinuousAt.continuousWithinAt ?_
    refine ((dW V).continuousOn.continuousAt (tube_open.mem_nhds hp)).congr ?_
    filter_upwards [tube_open.mem_nhds hp] with q hq
    simp [ext, hq]
  · refine ContinuousAt.continuousWithinAt ?_
    have c : ContinuousAt (fun q : Fin n → Fin 4 → ℂ => s * W (V ∘ Equiv.swap i j) (q ∘ Equiv.swap i j)) p :=
      continuousAt_const.mul (ContinuousAt.comp (g := W (V ∘ Equiv.swap i j)) (f := fun q : Fin n → Fin 4 → ℂ => q ∘ Equiv.swap i j)
        ((dW _).continuousOn.continuousAt (tube_open.mem_nhds hp)) (comp_diff (Equiv.swap i j)).continuous.continuousAt)
    refine c.congr ?_
    filter_upwards [oS.mem_nhds hp] with q hq
    have hq : q ∘ Equiv.swap i j ∈ tube n := hq
    have nq : q ∉ tube n := fun h => (tube_sign ij h).not_lt (swap_sign ij hq)
    simp only [ext, nq, hq, if_true, if_false]
  · obtain ⟨N, oN, CN, E, cE, E1, E2⟩ := wedgeExchange S G o ax n W dW hW i j ij V s st e he {p} isCompact_singleton (by simpa using hp)
    have pN : p ∈ N := CN rfl
    have key (q : Fin n → Fin 4 → ℂ) (hq : q ∈ reg i j) (qN : q ∈ N) : ext W V s i j q = E q := by
      rcases hq with h | h | ⟨e', he', h⟩
      · rw [E1 q qN h]; simp [ext, h]
      · have nq : q ∉ tube n := fun h' => (tube_sign ij h').not_lt (swap_sign ij h)
        rw [E2 q qN h]; simp only [ext, nq, h, if_true, if_false]
      · have r := h.2.1 0
        have n1 : q ∉ tube n := fun h' => (tube_sign ij h').ne' r
        have n2 : q ∘ Equiv.swap i j ∉ tube n := fun h' => (swap_sign ij h').ne r
        simp only [ext, n1, n2, if_false]
        haveI := wedge_closure ij h
        refine Tendsto.limUnder_eq ((((cE.continuousAt (oN.mem_nhds qN)).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (oN.mem_nhds qN)] with z z1 z2 using E1 z z2 z1
    refine ((cE.continuousAt (oN.mem_nhds pN)).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin (reg i j) (oN.mem_nhds pN)] with q hq
      exact key q hq.1 hq.2
    · exact key p (.inr (.inr ⟨e, he, hp⟩)) pN

end WardReal
