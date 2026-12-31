import ChargeLimit.UltravioletMesh

/-! A lower bound on a smeared observable forces a large value on
the actual sampled support. The number of lattice sites is unrestricted. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}

theorem witness (f : 𝓢(Points k,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ E : (Fin k → Lattice N) → ℂ,
        ε ≤ ‖Cubes.sum a (fun x => f (sample a x) * E x)‖ →
        ∃ x, f (sample a x) ≠ 0 ∧ δ < ‖E x‖ := by
  have hb : Bornology.IsVonNBounded ℂ ({f} : Set 𝓢(Points k,ℂ)) :=
    Bornology.isVonNBounded_singleton _
  obtain ⟨K,hk,hf⟩ := bounded_controls hb (degree k) 0
  let A := 3^degree k * K * mass k
  have hp : 0 ≤ A := mul_nonneg (by positivity) (mass_nonneg _)
  let δ := ε / (A+1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro N a ha hu E he
  by_contra! h
  have hl := localized ha hu hd.le (hf f (Set.mem_singleton f)) (E:=E) h
  have hh : ε ≤ A*δ := (he.trans hl).trans_eq (by unfold A; ring)
  have hx : (A+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith

end ChargeLimit.Ultraviolet
