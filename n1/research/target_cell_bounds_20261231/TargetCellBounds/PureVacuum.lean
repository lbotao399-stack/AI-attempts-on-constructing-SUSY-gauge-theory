import TargetCellBounds.VacuumRoots
import TargetCellBounds.BoardPrice
import TargetCellBounds.BoardLaw

/-! Bound fully reflected words with a common compensated vacuum and one uniform cost per occupied cell. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}


def byKind (Ty : T → X → Prop) (w : X → ℝ) (c : T → ℝ) : Prop :=
  ∀ t x, Ty t x → w x = c t

theorem kind_price {c : T → ℝ} (hw : byKind Ty w c) (H : ℕ) [NeZero H] {t : T}
    (ht : ∀ n, Ty t (a n)) :
    price H w a = (c t)^((2*H)^4) :=
  pure_price H fun n => hw _ _ (ht n)

theorem filled_estimate {N : (Index → X) → ℂ} {D : ℂ} {s : ℂ} {C E : ℝ}
    {K : T → ℝ} (hs : s ≠ 0) (hd : D ≠ 0) (hc : 0 ≤ C)
    (hk : ∀ t, 0 ≤ K t) (hv : 1 ≤ E^((2*H)^4) * ‖s*D‖)
    (hw : byKind Ty w (fun t => (E*C) * K t))
    (hm : ∀ a, Tiling H Ty a → ∀ t, (∀ n, Ty t (a n)) →
      ‖s*N a‖ ≤ (C*K t)^((2*H)^4)) :
    PureEstimate H Ty (fun a => ‖N a / D‖) w := by
  rintro a ha ⟨t,ht⟩
  have he := hm a ha t ht
  rw [norm_mul] at he hv
  change ‖N a / D‖ ≤ price H w a
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hd),mul_comm]
  rw [kind_price hw H ht]
  exact root_scale (norm_pos_iff.mpr hs) hc (hk t) he hv

end
end TargetReconstruction.Cells
