import ChargeLimit.NeumannStrong

/-! The strict continuous bound supplies the discrete hypothesis with precisely one factor of mesh width squared. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def weight (V : Space I → ℝ) (r : ℝ) (k : Key I n) := density V (point r k)

def rates (V : Space I → ℝ) (r : ℝ) (i : I) (k : Key I n) := rate V i (width r n) (point r k)

omit [Fintype I] in
lemma reversible (V : Space I → ℝ) (r : ℝ) (n : ℕ+) :
    (box I n).Rates (weight V r) (rates V r) := by
  refine ⟨fun _ => Real.exp_pos _,fun _ _ => Real.exp_pos _,?_⟩
  intro i k ok
  change weight _ _ _ * rates _ _ _ _ = weight V r (step i k)
  simp only [weight,density,rates,rate,step_move r ok,← Real.exp_add]
  congr 1
  ring

omit [Fintype I] in
lemma curvature_eq (V : Space I → ℝ) (hr : 0 < r) (ok : (box I n).live i k) (j : I) :
    (box I n).curvature (rates V r) k i j =
      width r n ^ 2 * bend V i j (width r n) (point r k) := by
  change rates V r j k - rates V r j (step i k) = _
  rw [bend,mul_div_cancel₀ _ (pow_ne_zero _ (width_pos hr n).ne')]
  simp only [rates,step_move r ok]

theorem Strong.lower (hs : Strong r κ m V) (hr : 0 < r)
    (hd : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 V x) :
    ∀ᶠ n in atTop, (box I n).Lower (weight V r) (rates V r) m (κ * width r n ^ 2) := by
  filter_upwards [(going hr).eventually (hs.fine hd)] with n hn
  intro k v hv
  have hb := hn _ (radius hr (inside hr k (belongs hr k))) v
  have hw := (reversible V r n).weight k
  have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ weight V r k * width r n ^ 2 by positivity)
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · simp only [size,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (box I n).live i k
    · rw [← (reversible V r n).balance hi,rates]
      ring
    simp [hv i hi]
  simp only [flux,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : (box I n).live i k
  · rw [← (reversible V r n).balance hi,curvature_eq V hr hi,rates]
    ring
  simp [hv i hi]

end ChargeLimit.Brascamp.Mesh
