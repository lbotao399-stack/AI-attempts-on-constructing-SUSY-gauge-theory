import XuGap.Sprint25DeletionFlux

/-!
Local specialization to a rank-four height of the literal finite operator.
The chart hypotheses are algebraic input from the overlap spectral theorem,
the Pfaffian factorization, and regularity of chart extensions. No estimate
of a spectral tail or conditional variation appears among the inputs.
-/
namespace XuGap.Sprint25
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n : ℕ} [NeZero n] {e : Link n} {g : ℝ → SU2}

/-- A cluster read that does not pick any individual eigenvector. -/
def clusterRead (U : Config n) (P : Op n) : ℝ :=
  (Matrix.trace (P * (star (overlap U) * overlap U))).re / 4

theorem clusterRead_eq (U : Config n) (P : Op n) (x : ℝ)
    (hP : Matrix.trace P = 4)
    (hE : P * (star (overlap U) * overlap U) = (x : ℂ) • P) :
    clusterRead U P = x := by
  rw [clusterRead, hE, Matrix.trace_smul, hP, smul_eq_mul]
  simp

/-- A smooth cutoff in the isolated chart, including any nonnegative
retained likelihood. The cofactor is the undivided spectator product. -/
def deletion (β : ℝ) (χ : Config n → ℝ) (spec : Config n → Fin (3*n^4-1) → ℝ)
    (U : Config n) : ℝ :=
  χ U * gaugeDensity β U * (∏ i, spec U i) / (denominator (n := n) β 0).re

def localVac (β : ℝ) (χ : Config n → ℝ) (U : Config n) : ℝ :=
  χ U * gaugeDensity β U * (vacuum U 0).re / (denominator (n := n) β 0).re

/-- Actual rank-four energy and spectator factorization are only needed
where the localization is active. No division by that energy occurs. -/
theorem vac_from_deletion (β : ℝ) (χ : Config n → ℝ)
    (spec : Config n → Fin (3*n^4-1) → ℝ) (V : Config n → ℝ)
    (hchart : ∀ U, χ U ≠ 0 → ∃ (P : Op n) (x : ℝ),
      Matrix.trace P = 4 ∧ P * (star (overlap U) * overlap U) = (x : ℂ) • P ∧
      V U = clusterRead U P ∧ (vacuum U 0).re = x * ∏ i, spec U i)
    (U : Config n) : V U * deletion β χ spec U = localVac β χ U := by
  by_cases hu : χ U = 0
  · simp [deletion, localVac, hu]
  obtain ⟨P, x, hP, hE, hv, hpf⟩ := hchart U hu
  rw [deletion, localVac, hv, clusterRead_eq U P x hP hE, hpf]
  ring

theorem gauge_nonneg (β : ℝ) (U : Config n) : 0 ≤ gaugeDensity β U := by
  have hb (M : Mat2) : 0 ≤ cutoffBump M := by
    unfold cutoffBump
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  apply Finset.prod_nonneg
  intro x _
  apply Finset.prod_nonneg
  intro μ _
  apply Finset.prod_nonneg
  intro ν _
  split
  · exact mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ => mul_nonneg (hb _) (hb _))
  · exact zero_le_one

/-- Local algebraic data of a separated complete quartet in the even sector.
The remaining heights are squared and lie strictly above the chosen cutoff.
Regularity is imposed on the cluster and product, never on spectator frames. -/
structure QuartetAt (U : Config n) (v d : ℝ) (spec : Fin (3*n^4-1) → ℝ) where
  P : Op n
  Q : Fin (3*n^4-1) → Op n
  proj : P * P = P
  herm : star P = P
  tr : Matrix.trace P = 4
  read : v = clusterRead U P
  eigen : P * (star (overlap U) * overlap U) = (v : ℂ) • P
  low : 0 ≤ v ∧ v ≤ d
  high : ∀ i, d < spec i ∧ spec i ≤ 1
  rest : ∀ i, Q i * Q i = Q i ∧ star (Q i) = Q i ∧ Matrix.trace (Q i) = 4 ∧
    Q i * (star (overlap U) * overlap U) = (spec i : ℂ) • Q i
  full : P + ∑ i, Q i = 1
  pf : (vacuum U 0).re = v * ∏ i, spec i

/-- Same-law transfer from a one-mark mask to the literal localized vacuum,
with regularization parameter r and explicit one-sided derivative charge.
The derivative of W includes the localization and every gauge factor. -/
theorem quartet_link_bound (hg : g 0 = 1) (β d r : ℝ) (hr : 0 < r)
    (hZ : 0 < (denominator (n := n) β 0).re)
    (χ : Config n → ℝ) (hχ : ∀ U, 0 ≤ χ U)
    (spec : Config n → Fin (3*n^4-1) → ℝ)
    (V W S : LinkJet e g) (hs : S.f = V.d)
    (hw : W.f = deletion β χ spec)
    (hc : ∀ U, χ U ≠ 0 → Nonempty (QuartetAt U (V.f U) d (spec U)))
    (k j p : ℝ → ℝ) (hk : Continuous k) (hj : Continuous j) (hj0 : ∀ x, 0 ≤ j x)
    (hp : ∀ x, HasDerivAt p ((1-x) * k x - x * j x) x) :
    (∫ U, (1 - V.f U) * k (V.f U) * deletion β χ spec U ∂linkMeasure n) ≤
      (∫ U, j (V.f U) * localVac β χ U ∂linkMeasure n) +
      (∫ U, (1 - V.f U) * k (V.f U) *
        (deletion β χ spec U * r / (V.d U * V.d U + r)) ∂linkMeasure n) +
      (∫ U, max 0 (-(p (V.f U) * (invFlux W S r hr).d U)) ∂linkMeasure n) := by
  have hvac (U : Config n) : V.f U * W.f U = localVac β χ U := by
    rw [hw]
    apply vac_from_deletion
    intro u hu
    obtain ⟨q⟩ := hc u hu
    exact ⟨q.P, V.f u, q.tr, q.eigen, q.read, q.pf⟩
  have hrem (U : Config n) :
      W.f U - (invFlux W S r hr).f U * V.d U = W.f U * r / (V.d U * V.d U + r) := by
    simpa only [hs] using invFlux_remainder W S r hr U
  have hb (U : Config n) : V.f U * j (V.f U) * W.f U = j (V.f U) * localVac β χ U := by
    rw [← hvac]
    ring
  have hrest (U : Config n) : 0 ≤ V.f U * j (V.f U) *
      (W.f U - (invFlux W S r hr).f U * V.d U) := by
    rw [hrem, hw]
    by_cases hu : χ U = 0
    · simp [deletion, hu]
    obtain ⟨q⟩ := hc U hu
    have hn : 0 ≤ deletion β χ spec U :=
      div_nonneg (mul_nonneg (mul_nonneg (hχ U) (gauge_nonneg β U))
        (Finset.prod_nonneg fun i _ => q.low.1.trans (q.low.2.trans (q.high i).1.le))) hZ.le
    exact mul_nonneg (mul_nonneg q.low.1 (hj0 _))
      (div_nonneg (mul_nonneg hn hr.le) (add_nonneg (mul_self_nonneg _) hr.le))
  have h := deletion_transfer hg V (invFlux W S r hr) W.f W.cf
    (fun x => (1-x) * k x) (fun x => x * j x) p
    ((continuous_const.sub continuous_id).mul hk) (continuous_id.mul hj) hp hrest
  simp only [hb, hrem] at h
  rw [← hw]
  exact h

end
end XuGap.Sprint25

#print axioms XuGap.Sprint25.clusterRead_eq
#print axioms XuGap.Sprint25.vac_from_deletion
#print axioms XuGap.Sprint25.gauge_nonneg
#print axioms XuGap.Sprint25.quartet_link_bound
