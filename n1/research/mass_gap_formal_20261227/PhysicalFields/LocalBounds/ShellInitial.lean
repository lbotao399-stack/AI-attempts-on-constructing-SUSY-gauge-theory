import LocalBounds.ShellDecay

/-!
# Initial energy degree and a constant tail

The full scaled word has the same polynomial order even if the
locality window varies. The window enters only the additive constant
for the dyadic tail.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 5500
variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

variable [CompleteSpace H] {ι : Type*} {m : ℕ} {C : ℝ}

theorem Compose.varying_cost {b : P → ContDiffBump (0:ℝ)}
    (S : ∀ w, SeparatedFields ι (E w) m C (b w)) (hc : 0 ≤ C)
    (f : TimeTest) (l : List ι) : PolynomialCost E (fun w => (S w).word f l) := by
  induction l with
  | nil => exact polynomial_one E
  | cons i l ih =>
    let c : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,by norm_num⟩
    simp_rw [SeparatedFields.word_cons]
    exact (TimeField.window (fun w => (S w).field i) hc c f).full.mul ih

theorem Compose.first_to_zero (h : PolynomialCost E A)
    (hδ : shellDecay E (fun w K => A w (2*K) - A w K)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w n (a : EnergyInput (E w) n) (U : H →L[ℂ] H),
      (∀ v, Tendsto (fun k : ℕ =>
        (E w).read n (A w (2^(k+firstShell n)) (a.includeBand v))) atTop (𝓝 (U v))) →
      ‖U‖ ≤ ‖h.compress w n a (firstShell n)‖ + M := by
  obtain ⟨L,hL,hL'⟩ := hδ
  refine ⟨2*L,by positivity,?_⟩
  intro w n a U hU
  have bound (j : ℕ) (hj : firstShell n ≤ j) :
      dist (h.compress w n a j) (h.compress w n a (j+1)) ≤ L*(1/2)^j := by
    have hk : (n:ℝ) ≤ 2^j := (firstShell_bounds n).1.trans
      (pow_le_pow_right₀ (by norm_num) hj)
    rw [dist_comm,dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.sub_apply,PolynomialCost.compress_apply,
      PolynomialCost.compress_apply,pow_succ']
    have hv := hL' w n a (2^j) (one_le_pow₀ (by norm_num)) hk v
    rw [LinearMap.sub_apply,map_sub] at hv
    rw [one_div,inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < (2:ℝ)^j),mul_comm _ ((2:ℝ)^j)]
    exact hv
  obtain ⟨V,hV,tail⟩ := dyadic_operator_limit hL (firstShell n) bound
  have eq : V = U := by
    ext v
    have t := hV.comp (tendsto_add_atTop_nat (firstShell n))
    exact tendsto_nhds_unique (((ContinuousLinearMap.apply ℂ H v).continuous.tendsto V).comp t)
      (hU v)
  have l := tail 0
  rw [zero_add,pow_zero,mul_one,eq,dist_comm,dist_eq_norm] at l
  linarith [norm_sub_norm_le U (h.compress w n a (firstShell n))]

#print axioms XuGap.Compose.varying_cost
#print axioms XuGap.Compose.first_to_zero
end XuGap
