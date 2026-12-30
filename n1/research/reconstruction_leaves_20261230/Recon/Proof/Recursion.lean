import Recon.Proof.FamilyTools

/-! # The node `Recursion`: a ratio in the volume `i + k` is a ratio in the volume `i` at another coupling

`Good.shift` gives a coupling `t j x` for each cutoff. All limits `y x` of `t j x` are taken along the one ultrafilter `ω`, so the bounds for the
slopes pass to the limit and `a (x₂ - x₁) ≤ C |y x₂ - y x₁|`. Hence `y` is injective, and only finitely many `x` go to a zero of the vacuum. -/

noncomputable section
open Filter Set Topology
open LatticeDag.Energy

namespace Recon.Family
open Recon.FamLim

theorem recursion : Recursion := by
  intro X g c D P d _ h fin i l
  obtain ⟨C, hC⟩ := g.coupling
  obtain ⟨a, a0, ha⟩ := g.rate
  have sub {x : ℝ} (hx : x ∈ Icc (X.lo + X.C₁) X.hi) : x ∈ Icc X.lo X.hi := ⟨by linarith [hx.1, g.C₁], hx.2⟩
  have e (j : ℕ) : c j + l * X.K + X.K = c j + (l + 1) * X.K := by ring
  have sh (j : ℕ) (x : Icc (X.lo + X.C₁) X.hi) : ∃ t ∈ Icc X.lo X.hi,
      (X.b (i + X.k) (c j + l * X.K) (x : ℝ)).re = (X.b i (c j + (l + 1) * X.K) t).re := by
    obtain ⟨t, ht, q⟩ := g.shift i (c j + l * X.K) x x.2
    exact ⟨t, ⟨by linarith [ht.1, x.2.1], ht.2.trans x.2.2⟩, by rw [q, e]⟩
  choose t ht hb using sh
  choose y hy ty using fun x => limit (fun j => t j x) fun j => ht j x
  have lip (j : ℕ) {u v : ℝ} (hu : u ∈ Icc X.lo X.hi) (hv : v ∈ Icc X.lo X.hi) :
      (X.b i (c j + (l + 1) * X.K) v).re - (X.b i (c j + (l + 1) * X.K) u).re ≤ C * |v - u| := by
    have := (convex_ball (0 : ℂ) X.R).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hC i (c j + (l + 1) * X.K)).1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)) (hC i _).2 (mem g hu) (mem g hv)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans this
  have key (x₁ x₂ : Icc (X.lo + X.C₁) X.hi) (l12 : (x₁ : ℝ) ≤ x₂) : a * ((x₂ : ℝ) - x₁) ≤ C * |y x₂ - y x₁| := by
    refine ge_of_tendsto' (((ty x₂).sub (ty x₁)).abs.const_mul C) fun j => ?_
    have h1 := ha (i + X.k) (c j + l * X.K) x₁ (sub x₁.2) x₂ (sub x₂.2) l12
    rw [hb j x₁, hb j x₂] at h1
    exact h1.trans (lip j (ht j x₁) (ht j x₂))
  have inj : Function.Injective y := by
    have le (x₁ x₂ : Icc (X.lo + X.C₁) X.hi) (l12 : (x₁ : ℝ) ≤ x₂) (q : y x₁ = y x₂) : x₁ = x₂ := by
      have := key x₁ x₂ l12
      rw [q, sub_self, abs_zero, mul_zero] at this
      exact Subtype.ext (le_antisymm l12 (by nlinarith))
    intro x₁ x₂ q
    rcases le_total (x₁ : ℝ) x₂ with k | k
    · exact le _ _ k q
    · exact (le _ _ k q.symm).symm
  refine ⟨{x ∈ Icc X.lo X.hi | (D (i + X.k) l (x : ℂ)).re = 0} ∪
      Subtype.val '' (y ⁻¹' {x ∈ Icc X.lo X.hi | (D i (l + 1) (x : ℂ)).re = 0}),
    (fin _ _).union (((fin i (l + 1)).preimage inj.injOn).image _), fun x hx hn => ?_⟩
  simp only [mem_union, not_or] at hn
  have n1 : (D (i + X.k) l (x : ℂ)).re ≠ 0 := fun q => hn.1 ⟨sub hx, q⟩
  have n2 : (D i (l + 1) (y ⟨x, hx⟩ : ℂ)).re ≠ 0 := fun q => hn.2 ⟨⟨x, hx⟩, ⟨hy _, q⟩, rfl⟩
  refine ⟨y ⟨x, hx⟩, hy _, n1, n2, ?_⟩
  have re {f : ℕ → ℂ} {z : ℂ} (q : Tendsto f ω (𝓝 z)) : Tendsto (fun j => (f j).re) ω (𝓝 z.re) := (Complex.continuous_re.tendsto _).comp q
  have mx := mem g (sub hx)
  have my := mem g (hy ⟨x, hx⟩)
  have t1 := (re (moving (h.FP (i + X.k) l) (h.holo _ _).2.1 mx tendsto_const_nhds)).div
    (re (moving (h.F (i + X.k) l) (h.holo _ _).1 mx tendsto_const_nhds)) n1
  have t2 := (re (moving (h.FP i (l + 1)) (h.holo _ _).2.1 my (ty ⟨x, hx⟩))).div
    (re (moving (h.F i (l + 1)) (h.holo _ _).1 my (ty ⟨x, hx⟩))) n2
  refine tendsto_nhds_unique t1 (t2.congr fun j => ?_)
  have r1 := g.ratio (i + X.k) (c j + l * X.K) x (sub hx)
  have r2 := g.ratio i (c j + (l + 1) * X.K) _ (ht j ⟨x, hx⟩)
  have r3 := hb j ⟨x, hx⟩
  unfold Model.rat at r1 r2
  simp only at r3
  rw [g.same, e, r3] at r1
  exact r2.symm.trans r1

example : Recursion := recursion

end Recon.Family
#print axioms Recon.Family.recursion
