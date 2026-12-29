import D4Bridge.JointRatio

/-! The choice of periods precedes the choice of finite probes. Keep every inner cutoff limit on the full cutoff tail. A further cofinal outer sequence may depend on the physical construction. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

def rosterLower (g d : ℕ → ℕ → ℝ) (G : ℝ) (p : ℕ → ℕ) : Prop :=
  ∀ (u : ℕ → ℕ) (_hu : Tendsto u atTop atTop)
    (R : Type) [Fintype R] (κ δ : ℝ) (_hk : 0 < κ) (_hd : 0 < δ)
    (vac : ℕ → ℕ → ℝ) (pair : R → ℕ → ℕ → ℝ)
    (_raw : ∀ᶠ n in atTop, ∀ᶠ k in atTop, 0 < vac n k ∧
      δ * (κ - d (p (u n)) k) * Real.exp (-g (p (u n)) k) * vac n k ≤ ∑ j, pair j n k)
    (r : R → ℕ → ℝ)
    (_cut : ∀ᶠ n in atTop, ∀ j, Tendsto (fun k => pair j n k / vac n k) atTop (𝓝 (r j n)))
    (mass : R → ℝ) (_hn : ∀ j, 0 ≤ mass j) {ξ : ℂ}
    (_limit : ∀ j, Tendsto (fun n => (r j n : ℂ)) atTop (𝓝 (ξ * (mass j : ℂ)))),
    0 < ∑ j, mass j ∧ δ * (κ / 2) * Real.exp (-G) / (∑ j, mass j) ≤ ξ.re ∧
      0 < ξ.re ∧ ξ.im = 0

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e D : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (hθ : 0 < θ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (me : ∀ i j, Measurable (e i j)) (md : ∀ i j, Measurable (D i j))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j,
      (∫⁻ x, ENNReal.ofReal |e i j x| ∂μ) ≤ ENNReal.ofReal ε)
    (expCost : ∀ i j, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * D i j x)) ∂μ) ≤ C)
    (P : Set ℕ) (live : ∃ᶠ i in atTop, i ∈ P)
    (α : ℝ) (hα : 0 < α) (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i)
    (vanish : Tendsto ε atTop (𝓝 0))
    (g d : ℕ → ℕ → Ω → ℝ) (mg : ∀ i k, Measurable (g i k))
    (mf : ∀ i k, Measurable (d i k))
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (budget : ∀ i, liminf (fun k => ∫⁻ x, markedCost α ε g d i k x ∂μ) atTop ≤ M)

include hθ hC me md small expCost live hα hε vanish mg mf hM budget in
theorem common_scalar :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, p n ∈ P) ∧
      (∀ j, Tendsto (fun n => e (p n) j x) atTop (𝓝 0)) ∧
      (∀ n j, D (p n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ) ∧
      rosterLower (fun i k => g i k x) (fun i k => d i k x) (Real.log B / α) p := by
  filter_upwards [marked_periods μ e D θ hθ C hC me md small expCost P live
    α hα ε hε vanish g d mg mf M hM budget] with x hx
  obtain ⟨B,hB,p,hp,hP,hE,hD,hk⟩ := hx
  refine ⟨B,hB,p,hp,hP,hE,hD,?_⟩
  intro u hu R fR κ δ hκ hδ vac pair raw r cut mass hn ξ limit
  exact joint_ratio κ δ (Real.log B / α) hκ hδ
    (fun n k => g (p (u n)) k x) (fun n k => d (p (u n)) k x)
    vac pair (hu.eventually (hk κ hκ)) raw r cut mass hn limit

#print axioms XuGap.NativeSchwartz.rosterLower
#print axioms XuGap.NativeSchwartz.common_scalar
end XuGap.NativeSchwartz
