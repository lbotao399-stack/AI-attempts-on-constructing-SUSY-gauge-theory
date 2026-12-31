import ChargeLimit.UltravioletSites
import ChargeLimit.UltravioletScale
import ChargeLimit.UltravioletWitness

/-! The time separation and pointwise lower bound hold at the
same selected pair of sites, on the original lattice. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

def Large (b B δ r : ℝ) (L : Regulators) (n : ℕ) :=
  ∃ x : Fin 2 → Lattice (L.N n), Separated b B r (sample (L.a n) x) ∧
    δ < factor r * ‖point L n x‖

theorem locate (hg : Before g) {ε : ℝ} (hε : 0 < ε) :
    ∃ b B δ : ℝ, 0 < b ∧ 0 < B ∧ 0 < δ ∧
      ∀ {r : ℝ}, 0 < r → ∀ (L : Regulators) (n : ℕ), 0 < L.a n → L.a n ≤ r →
        ε ≤ ‖pairAt (L.finiteTable n) g 2 r‖ → Large b B δ r L n := by
  obtain ⟨b,B,hb,hB,hs⟩ := separated_profile hg
  obtain ⟨δ,hδ,hw⟩ := witness (profile g) hε
  refine ⟨b,B,δ,hb,hB,hδ,?_⟩
  intro r hr L n ha hu he
  rw [scaled_read L n hr] at he
  obtain ⟨x,hx,hd⟩ := hw (div_pos ha hr) ((div_le_one hr).mpr hu)
    (fun x => (factor r:ℂ) * point L n x) he
  rw [sample_scale] at hx
  refine ⟨x,hs hr _ hx,?_⟩
  rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (factor_nonneg hr)] at hd

end ChargeLimit.Ultraviolet
