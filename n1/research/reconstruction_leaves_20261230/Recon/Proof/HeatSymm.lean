import Recon.Stmt.Fields
import GoT.Proof.SymbolBound
import GoT.Lib.Deriv

/-! # The heat operators form a symmetric semigroup -/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform
namespace Recon
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)

include sp in
/-- Only the symbol on the cone matters. -/
theorem smear_eq_of_cone (f g : Test) (e : ∀ p ∈ forwardCone, PoincareRep.symbol f p = PoincareRep.symbol g p) (v : H) :
    Band.smear U f v = Band.smear U g v := by
  have := GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp (f - g) 0 (fun p hp => by rw [Band.symbol_sub, e p hp]; simp) v
  rw [zero_mul, norm_le_zero_iff, ← Band.smear_apply, Band.smear_sub, sub_eq_zero] at this
  exact this

include sp in
theorem smear_symm_of_cone (f : Test) (r : E4 → ℝ) (e : ∀ p ∈ forwardCone, PoincareRep.symbol f p = r p) (v w : H) :
    ⟪Band.smear U f v, w⟫_ℂ = ⟪v, Band.smear U f w⟫_ℂ := by
  have k := Smear.fn_adjoint U (𝓕 f) (Deriv.cj (𝓕 f)) (fun p => rfl) v w
  rw [Smear.fn_symbol] at k
  refine k.trans (congrArg _ ?_)
  refine smear_eq_of_cone U sp (𝓕⁻ (Deriv.cj (𝓕 f))) f (fun p hp => ?_) w
  have h := e p hp
  rw [Band.symbol_eq_fourier] at h ⊢
  rw [Band.symbol_eq_fourier, h]
  refine (congrArg (fun g : Test => g (Band.freq p)) (by simp : 𝓕 (𝓕⁻ (Deriv.cj (𝓕 f))) = Deriv.cj (𝓕 f))).trans ?_
  rw [Deriv.cj_apply, h, conj_ofReal]

include sp in
theorem heat_laws (κ) (hκ : IsHeat κ) : (∀ ε > 0, ∀ σ > 0, ∀ v, heat U κ ε (heat U κ σ v) = heat U κ (ε + σ) v) ∧
    ∀ ε > 0, ∀ u v, ⟪heat U κ ε u, v⟫_ℂ = ⟪u, heat U κ ε v⟫_ℂ := by
  obtain ⟨β, h1, h2⟩ := hκ
  refine ⟨fun ε hε σ hσ v => ?_, fun ε hε => smear_symm_of_cone U sp _ (fun p => Real.exp (-(ε * p 0))) fun p hp => ?_⟩
  · rw [heat, heat, ← Band.smear_conv]
    refine smear_eq_of_cone U sp _ _ (fun p hp => ?_) v
    rw [Band.symbol_conv, h2 ε hε, h2 σ hσ, h2 _ (add_pos hε hσ), h1 p hp, one_mul, one_mul, one_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [h2 ε hε, h1 p hp]; push_cast; simp

end Recon
