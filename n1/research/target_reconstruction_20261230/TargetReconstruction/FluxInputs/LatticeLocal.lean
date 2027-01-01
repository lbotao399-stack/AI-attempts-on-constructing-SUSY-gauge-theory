import TargetReconstruction.FluxInputs.LatticeBase

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000


def Bound (c : X → ℝ) (q : Z → ℝ) (A : ℝ) (k : ℕ) : Prop :=
  ∀ m y, ‖y - pt m‖ ≤ A → ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i c y‖ ≤ q m

def osc (c : X → ℝ) (m : Z) (y : X) := c (y + pt m) - c (pt m)

variable {c : X → ℝ} {q : Z → ℝ} {A : ℝ} {k : ℕ} {g : Test}

/-- A first derivative bound forces nonnegative local majorants. -/
theorem Bound.nonneg (h : Bound c q A k) (ha : 0 ≤ A) (hk : 1 ≤ k) (m : Z) :
    0 ≤ q m := (norm_nonneg _).trans (h m (pt m) (by simpa using ha) 1 le_rfl hk)

/-- A local first derivative bound controls the change from the lattice value. -/
theorem Bound.change (h : Bound c q A k) (hc : ContDiff ℝ ∞ c) (ha : 0 ≤ A) (hk : 1 ≤ k)
    (m : Z) (y : X) (hy : ‖y - pt m‖ ≤ A) : ‖c y - c (pt m)‖ ≤ q m * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (h.nonneg ha hk m))
  refine (convex_closedBall (pt m) A).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => hc.differentiable (by simp) x) (fun x hx => ?_)
    (Metric.mem_closedBall_self ha) (by rwa [Metric.mem_closedBall, dist_eq_norm])
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [← norm_iteratedFDeriv_one]
  exact h m x hx _ le_rfl hk

/-- The oscillation in a cell is smooth. -/
theorem osc_smooth (hc : ContDiff ℝ ∞ c) (m : Z) : ContDiff ℝ ∞ (osc c m) :=
  (hc.comp (contDiff_id.add contDiff_const)).sub contDiff_const

/-- All derivatives of the oscillation, including order zero, are controlled. -/
theorem Bound.osc_norm (h : Bound c q A k) (hc : ContDiff ℝ ∞ c) (ha : 1 ≤ A) (hk : 1 ≤ k)
    (m : Z) (y : X) (hy : ‖y‖ ≤ A) (i : ℕ) (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i (osc c m) y‖ ≤ q m * A := by
  have e : ‖y + pt m - pt m‖ ≤ A := by simpa using hy
  by_cases hz : i = 0
  · rw [hz, norm_iteratedFDeriv_zero]
    exact h.change hc (zero_le_one.trans ha) hk m _ e
  have d : ContDiff ℝ i (fun z => c (z + pt m)) :=
    (hc.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ i ((fun z => c (z + pt m)) - fun _ => c (pt m)) y‖ ≤ _
  rw [iteratedFDeriv_sub_apply d.contDiffAt contDiffAt_const, iteratedFDeriv_const_of_ne hz,
    Pi.zero_apply, sub_zero, iteratedFDeriv_comp_add_right]
  exact (h m _ e i (by omega) hi).trans
    (le_mul_of_one_le_right (h.nonneg (zero_le_one.trans ha) hk _) ha)

/-- Spatial projection preserves the same derivative bounds. -/
theorem Bound.proj (h : Bound c q A k) (hc : ContDiff ℝ ∞ c) (ha : 1 ≤ A) (hk : 1 ≤ k)
    (m : Z) (x : Space) (hx : ‖x‖ ≤ A) (i : ℕ) (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i (osc c m ∘ space) x‖ ≤ q m * A := by
  have hp : ‖space‖ ≤ 1 := space.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]; exact space_le y
  rw [space.iteratedFDeriv_comp_right (osc_smooth hc m) x (i := i) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)).trans
    (h.osc_norm hc ha hk m _ ((space_le x).trans hx) i hi)

/-- The product of the cell and its oscillation is a compact Schwartz function. -/
def piece (sg : HasCompactSupport g) (hc : ContDiff ℝ ∞ c) (m : Z) : Test :=
  (sg.smul_left (f := osc c m ∘ space)).toSchwartzMap
    (((osc_smooth hc m).comp space.contDiff).smul (g.smooth ⊤))

/-- Evaluating a cell remainder multiplies the bump by the oscillation. -/
theorem piece_eval (sg : HasCompactSupport g) (hc : ContDiff ℝ ∞ c) (m : Z) (x : Space) :
    piece sg hc m x = osc c m (space x) • g x := rfl

/-- Remainders stay within the support of the original bump. -/
theorem piece_supp (sg : HasCompactSupport g) (hc : ContDiff ℝ ∞ c) (m : Z) :
    tsupport (piece sg hc m) ⊆ tsupport g := by
  apply closure_mono
  exact fun x hx e => hx (by rw [piece_eval, e, smul_zero])

def cost (g : Test) (p : ℕ × ℕ) : ℝ :=
  ∑ i ∈ Finset.range (p.2+1), (p.2.choose i : ℝ) * SchwartzMap.seminorm ℂ p.1 (p.2-i) g

/-- Each weighted derivative of a remainder obeys the local majorant by Leibniz's rule. -/
theorem piece_semi (sg : HasCompactSupport g) (hc : ContDiff ℝ ∞ c)
    (h : Bound c q A k) (ha : 1 ≤ A) (hk : 1 ≤ k) (bg : ∀ x ∈ tsupport g, ‖x‖ ≤ A)
    (m : Z) (p : ℕ × ℕ) (hp : p.2 ≤ k) :
    schwartzSeminormFamily ℂ Space ℂ p (piece sg hc m) ≤ cost g p * (q m * A) := by
  have hq := h.nonneg (zero_le_one.trans ha) hk m
  have hA := zero_le_one.trans ha
  have hcost : 0 ≤ cost g p := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity)
  intro x
  by_cases hx : x ∈ tsupport g
  · have e := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) ((osc_smooth hc m).comp space.contDiff)
      (g.smooth ⊤) x (n := p.2) (by exact_mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ ‖x‖^p.1)).trans ?_
    rw [cost, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have d := h.proj hc ha hk m x (bg x hx) i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp)
    have b := SchwartzMap.le_seminorm ℂ p.1 (p.2-i) g x
    refine le_trans (b := (p.2.choose i : ℝ) * (‖x‖^p.1 *
      ‖iteratedFDeriv ℝ (p.2-i) g x‖) * (q m * A)) ?_ (by gcongr)
    rw [show ∀ u v w z : ℝ, u * (v*w*z) = v*(u*z)*w by intros; ring]
    gcongr
  · have hn : x ∉ tsupport (iteratedFDeriv ℝ p.2 (piece sg hc m)) :=
      fun e => hx (piece_supp sg hc m (tsupport_iteratedFDeriv_subset _ e))
    have he : iteratedFDeriv ℝ p.2 (piece sg hc m) x = 0 := by
      by_contra he
      exact hn (subset_tsupport _ he)
    rw [he, norm_zero, mul_zero]
    positivity

end
end TargetReconstruction.Flux.Lattice

