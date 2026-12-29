import D4Bridge.LowerTail
import D4Bridge.RegulatorMarks

/-! A lower-tail condition in outer measure gives one strictly positive threshold for almost every coupling. The fine tail may start at a different cutoff for each fixed period and each requested accuracy. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (e D : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (hθ : 0 < θ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (me : ∀ i j, Measurable (e i j)) (md : ∀ i j, Measurable (D i j))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j,
      (∫⁻ x, ENNReal.ofReal |e i j x| ∂μ) ≤ ENNReal.ofReal ε)
    (expCost : ∀ i j, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * D i j x)) ∂μ) ≤ C)
    (P : Set ℕ) (live : ∃ᶠ i in atTop, i ∈ P)

def smallLowerTails (μ : Measure Ω) (P : Set ℕ) (b : ℕ → ℕ → Ω → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ᶠ i in atTop, i ∈ P → ∀ᶠ k in atTop, μ {x | b i k x < r} ≤ ENNReal.ofReal ε

include hθ hC me md small expCost live in
theorem lower_tail_regulators (b : ℕ → ℕ → Ω → ℝ) (smallB : smallLowerTails μ P b) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ u φ : ℕ → ℕ, StrictMono u ∧ StrictMono φ ∧
      (∀ n, u n ∈ P) ∧ (∀ j, Tendsto (fun n => e (u n) j x) atTop (𝓝 0)) ∧
      (∀ n j, D (u n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ᶠ k in atTop, r ≤ b (u n) (φ k) x := by
  choose r hr bound using (fun j => smallB _ (tail_allowance_pos j))
  obtain ⟨l,hl,hP,hE⟩ := common_error_periods μ e me small P live
  let bad (i k j : ℕ) := {x | b (l i) k x < r j}
  let w := fun i k x => deficitSum θ (D (l i)) x + tailCost μ (bad i k) x
  have mw (i k : ℕ) : Measurable (w i k) :=
    (deficit_measurable θ _ (md _)).add (tail_cost_bound μ _).1
  have cost (i : ℕ) : ∀ᶠ k in atTop, (∫⁻ x, w i k x ∂μ) ≤ C + 1 := by
    refine Eventually.of_forall fun k => ?_
    unfold w
    rw [lintegral_add_left (deficit_measurable θ _ (md _))]
    exact add_le_add (deficit_integral μ θ _ (md _) C (expCost _)) (tail_cost_bound μ _).2
  filter_upwards [hE,common_regulators w mw μ (C+1) (by simp [hC]) cost] with x he hx
  obtain ⟨B,hB,p,φ,hp,hφ,ok⟩ := hx
  obtain ⟨j,hj⟩ := exists_nat_gt B
  refine ⟨B,hB,l ∘ p,φ,hl.comp hp,hφ,fun n => hP _,fun i => (he i).comp hp.tendsto_atTop,
    fun n => deficit_log_bound hθ hB (D (l (p n))) x
      (le_self_add.trans_lt (ok n n le_rfl)),r j,hr j,?_⟩
  filter_upwards [(hl.comp hp).tendsto_atTop.eventually (bound j)] with n hn
  filter_upwards [hφ.tendsto_atTop.eventually (hn (hP (p n))),eventually_ge_atTop n] with k hk hnk
  have cheap : tailCost μ (bad (p n) (φ k)) x < ENNReal.ofReal B :=
    le_add_self.trans_lt (ok n k hnk)
  exact le_of_not_gt (cost_exclusion μ (bad (p n) (φ k)) (j:=j) hk
    (cheap.trans_le (ENNReal.ofReal_le_ofReal (hj.trans (lt_add_one _)).le)))

#print axioms XuGap.NativeSchwartz.smallLowerTails
#print axioms XuGap.NativeSchwartz.lower_tail_regulators
end XuGap.NativeSchwartz
