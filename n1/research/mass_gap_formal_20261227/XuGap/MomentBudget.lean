import XuGap.MomentSplit

/-!
# Uniform low-energy square budget from the timelike columns

At any positive b through r/3 the timelike hypothesis is on one
half-open invariant mass band per scale. The conclusion includes
the null cone, the vertex and all the smaller mass bands.
-/
noncomputable section
open MeasureTheory Filter Real Set Topology
open scoped ENNReal
namespace XuGap
variable {μ : Measure (ℝ × Spatial)} {p q d : ℕ} {A b r C U : ℝ}

/-- An upper bound on all finite blocks of the timelike series
at all starting scales. Only this hypothesis uses the improved
estimate on sectors away from the null cone. -/
def RestBudget (μ : Measure (ℝ × Spatial)) (p : ℕ) (U r : ℝ) : Prop :=
  ∀ b, 0 < b → 3*b ≤ r → ∀ J N,
    (∑ i ∈ Finset.range N, restColumn μ b p (J+i)) ≤ U

def momentCost (A U : ℝ) (d : ℕ) := 1452*A*U/(1-(1/2:ℝ)^d)

theorem MassTransport.low (T : MassTransport μ q A r)
    (hp : p = q+2+d) (hd : 0 < d) (hb : 0 < b) (hr : 3*b ≤ r)
    (coarse : ∀ s, 0 < s → s ≤ r → μ.real (futureCap s) ≤ C*s^p)
    (hu : 0 ≤ U) (rest : RestBudget μ p U r) (J N : ℕ) :
    (∑ i ∈ Finset.range N, μ.real (futureCap (momentScale b (J+i))) /
      momentScale b (J+i)^p) ≤ momentCost A U d := by
  have ha : 0 ≤ A := zero_le_one.trans T.coeff
  have h : (1/2:ℝ)^d < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hd.ne'
  simpa only [lowColumn_zero,momentCost] using
    shifted_budget (by positivity) h (by positivity) hu (T.split hp hb hr)
      (T.tail hp hb hr coarse) (rest b hb hr) J N

theorem MassTransport.weighted (T : MassTransport μ q A r)
    (hp : p = q+2+d) (hb : 0 < b) (hr : 3*b ≤ r)
    (hu : 0 ≤ U) (rest : RestBudget μ p U r)
    {w : ℝ} (hw : 1 ≤ w) (hw' : w*(1/2:ℝ)^d < 1) (J N M : ℕ) :
    (∑ i ∈ Finset.range N, ∑ k ∈ Finset.range M, w^k*
      (lowColumn μ b p (J+i) k - lowColumn μ b p (J+i) (k+1))) ≤
        1452*A*U/(1-w*(1/2:ℝ)^d) := by
  have ha : 0 ≤ A := zero_le_one.trans T.coeff
  exact shifted_weight (by positivity) hw hw' (by positivity) hu
    (T.split hp hb hr) (rest b hb hr) J N M

/-- The radius is capped only to make monotonicity true at *all*
indices using local finiteness at r. For fixed K the cap disappears
eventually, with an index independent of the sector. -/
def momentTest (μ : Measure (ℝ × Spatial)) (p : ℕ) (r b : ℝ) (K j : ℕ) :=
  √(μ.real (futureCap (min r (K*momentScale b j))) / momentScale b j^p)

theorem MassTransport.test_mono (T : MassTransport μ q A r) (hb : 0 < b) (p j : ℕ) :
    Monotone (fun K => momentTest μ p r b K j) := by
  intro K L h
  have hE : min r (K*momentScale b j) ≤ min r (L*momentScale b j) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (momentScale_pos hb _).le)
  have hfin : μ (futureCap (min r (L*momentScale b j))) ≠ ∞ :=
    measure_ne_top_of_subset (show futureCap (min r (L*momentScale b j)) ⊆ futureCap r from
      fun _ hz => ⟨hz.1,hz.2.trans (min_le_left _ _)⟩) T.finite
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (measureReal_mono
    (show futureCap (min r (K*momentScale b j)) ⊆ futureCap (min r (L*momentScale b j))
      from fun _ hz => ⟨hz.1,hz.2.trans hE⟩) hfin) (pow_pos (momentScale_pos hb _) p).le

theorem momentTest_eq (μ : Measure (ℝ × Spatial)) (p : ℕ)
    {K J : ℕ} (hk : 0 < K) (hb : 0 < b)
    (hr : 3*(K*momentScale b J) ≤ r) (i : ℕ) :
    momentTest μ p r b K (J+i)^2 =
      (K:ℝ)^p*(μ.real (futureCap (momentScale (K*momentScale b J) i)) /
        momentScale (K*momentScale b J) i^p) := by
  have he := momentScale_pos hb (J+i)
  have hk' : (0:ℝ) < K := by positivity
  have hs : momentScale (K*momentScale b J) i = K*momentScale b (J+i) := by
    unfold momentScale
    rw [pow_add]
    field_simp
  have hu : K*momentScale b (J+i) ≤ r := by
    have h := mul_le_mul_of_nonneg_left (momentScale_anti hb (by omega : J ≤ J+i)) hk'.le
    linarith [mul_pos hk' he]
  have hn : 0 ≤ μ.real (futureCap (K*momentScale b (J+i))) := measureReal_nonneg
  rw [hs,momentTest,min_eq_right hu,Real.sq_sqrt (by positivity),mul_pow]
  field_simp
  ring

theorem MassTransport.test_budget (T : MassTransport μ q A r)
    (hp : p = q+2+d) (hd : 0 < d) (hb : 0 < b)
    (coarse : ∀ s, 0 < s → s ≤ r → μ.real (futureCap s) ≤ C*s^p)
    (hu : 0 ≤ U) (rest : RestBudget μ p U r)
    {K J : ℕ} (hk : 0 < K) (hr : 3*(K*momentScale b J) ≤ r) (N : ℕ) :
    (∑ i ∈ Finset.range N, momentTest μ p r b K (J+i)^2) ≤
      (K:ℝ)^p*momentCost A U d := by
  have he : 0 < K*momentScale b J := mul_pos (by positivity) (momentScale_pos hb _)
  simp_rw [momentTest_eq μ p hk hb hr]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [zero_add] using T.low hp hd he hr coarse hu rest 0 N

#print axioms XuGap.MassTransport.low
#print axioms XuGap.MassTransport.weighted
#print axioms XuGap.MassTransport.test_mono
#print axioms XuGap.momentTest_eq
#print axioms XuGap.MassTransport.test_budget
end XuGap
