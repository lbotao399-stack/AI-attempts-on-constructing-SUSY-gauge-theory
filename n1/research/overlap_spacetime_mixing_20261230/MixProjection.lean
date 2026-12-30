import MixClaim
import MixMove

/-!
# Identifying a fixed weak limit with the vacuum projection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem projected (U : PoincareRep H) {Ω : H} (p : ‖Ω‖ = 1)
    (a : ∀ x, U.trans x Ω = Ω) (b : Unique U Ω)
    {ι : Type} {F : Filter ι} [F.NeBot] (X : ι → E4) (v z : H)
    (h : Weak F (fun i => U.trans (X i) v) z) (e : ∀ x, U.trans x z = z) :
    z = ⟪Ω,v⟫_ℂ • Ω := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (b z e)
  have hv := h Ω
  simp only [Smear.trans_neg_inner,a] at hv
  have d : ⟪v,Ω⟫_ℂ = ⟪z,Ω⟫_ℂ := tendsto_nhds_unique tendsto_const_nhds hv
  have g : ⟪Ω,v⟫_ℂ = c := by
    rw [← inner_conj_symm,d,inner_conj_symm,← hc,inner_smul_right,
      inner_self_eq_norm_sq_to_K,p]
    simp
  rw [g,hc]

#print axioms SpacetimeMixing.projected
end SpacetimeMixing
