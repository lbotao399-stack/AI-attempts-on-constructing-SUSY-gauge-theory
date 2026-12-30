import HtFree
import HtSpectral

/-! At twice the heat time a mixed scalar coefficient is a squared norm. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace SectorHeat
variable {T : Theory} {B : T.U.BorelCalculus} {a : ℕ → ℝ} {Y : ℕ → T.H} {z : ℂ}

theorem heat_limits (ha : ∀ q, 0 ≤ a q) (uv : ScalarUV B a Y z) :
    ∃ L : ℝ → ℝ,
      (∀ t, 0 ≤ t → Tendsto (fun q => ‖propagate B a t q (Y q)‖ ^ 2)
        atTop (𝓝 (L t))) ∧ Tendsto L atTop (𝓝 (‖z‖ ^ 2)) := by
  obtain ⟨_,ν,fin,supp,atom,lim⟩ := uv
  refine ⟨fun t => (∫ p, heat (t + t) p ∂ν).re,?_,?_⟩
  · intro t ht
    have l := Complex.continuous_re.continuousAt.tendsto.comp (lim (t+t) (add_nonneg ht ht))
    apply l.congr
    intro q
    simp only [Function.comp_apply, propagate, add_mul]
    exact (heat_square B (mul_nonneg ht (ha q)) (Y q)).symm
  · have grow : Tendsto (fun t : ℝ => t + t) atTop atTop :=
      tendsto_id.atTop_add_atTop tendsto_id
    simpa only [Function.comp_def, Complex.ofReal_re,atom] using
      Complex.continuous_re.continuousAt.tendsto.comp ((free_limit ν supp).comp grow)

#print axioms SectorHeat.heat_limits
end SectorHeat
