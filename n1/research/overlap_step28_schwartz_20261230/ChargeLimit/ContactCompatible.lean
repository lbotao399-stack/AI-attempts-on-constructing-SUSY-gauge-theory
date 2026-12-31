import ChargeLimit.ContactEngineering
import ChargeLimit.ContactSharp

/-! On one trajectory fixed before specifying a field normalization,
any polynomially bounded scalar renormalization admits the stated
diagonal subtraction in the selected channel. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

theorem compatible {a β : ℕ → ℝ} (ha : ∀ r, 0 < a r) (h₀ : Tendsto a atTop (𝓝 0))
    (hb : Tendsto β atTop atTop) :
    ∃ L : Regulators, L.a = a ∧ L.β = β ∧ L.Scaling ∧ Finite.Protected L ∧
      (∀ r, L.denominator r ≠ 0) ∧ (∀ r, (a r)⁻¹ < (L.N r:ℝ)*a r) ∧
      Tendsto (fun r => (L.N r:ℝ)*a r - (a r)⁻¹) atTop (𝓝 0) ∧
      ∀ z : ℕ → ℂ, ∀ p : ℕ, ∀ C : ℝ, (∀ᶠ r in atTop, ‖z r‖^2 * a r^(4+p) ≤ C) →
        ∀ i k : Fin 4, i ≠ k → (tune L z).Scaling ∧
          Tendsto (subtract ((tune L z).functional (doublet i k))
            (weight L.N a β L.c z i k)) atTop (𝓝 0) := by
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀,Eventually.of_forall ha⟩
  obtain ⟨L,hl,hb',_,hs,hp,hd,hw,he⟩ :=
    protected_sequence ha h₀ hb (Z:=fun _ => 1) (fun _ => id_graded)
      (t:=fun r => (a r)⁻¹) (fun r => (inv_pos.mpr (ha r)).le) ht.inv_tendsto_nhdsGT_zero
  rw [hl] at hw he
  refine ⟨L,hl,hb',hs,hp,hd,hw,he,fun z p C hz i k hne => ?_⟩
  refine ⟨⟨hs.cutoff,hs.positive,hs.spacing,hs.period,hs.coupling,fun _ => scalar_grade _⟩,?_⟩
  have hh : Protected atTop L.N a L.c :=
    ⟨⟨Eventually.of_forall ha,h₀,tendsto_atTop_mono (fun r => (hw r).le)
      ht.inv_tendsto_nhdsGT_zero⟩,hs.cutoff,Eventually.of_forall hp⟩
  have hv : ∀ᶠ r in atTop, (((L.N r:ℝ)*a r)^1)⁻¹ ≤ a r := by
    apply Eventually.of_forall
    intro r
    rw [pow_one]
    exact (inv_le_comm₀ (mul_pos (by positivity) (ha r)) (ha r)).mpr (hw r).le
  have hfun : (tune L z).functional (doublet i k) = distributionAt L.N a β L.c z i k := by
    rw [← hl,← hb']
    rfl
  rw [hfun]
  exact hh.engineering β hne hz hv

end ChargeLimit.Contact
