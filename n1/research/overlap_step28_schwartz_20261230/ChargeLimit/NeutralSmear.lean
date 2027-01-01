import ChargeLimit.ShellZero
import ChargeLimit.NeutralAmount
import ChargeLimit.SusceptibilityOne

/-! Smearing the improved estimate needs no count of exterior sites.
The bound holds in either position of the marked root. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

open Cubes (sample degree Controls)
open Finite (MatrixZ)
open Center (product read ext)
variable {Z : MatrixZ} {l : Fin 1 → Paper.Field} {β : ℝ} {κ : SU2 → ℝ}
  {K : Set (Points 2)} {e : Option Bool} {w : Fin 2 → Lattice N}

theorem smear_bound (hz : Finite.Graded Z) (hl : (l 0).fermionic) (u v : ℂ)
    (β : ℝ) (hc : IsCutoff κ) (hw : Finite.IndexWindow N κ)
    (α : Fin 4) (r : Fin 2) (ha : 0 < a) (ha' : a ≤ 1) (hr : 4*R < (N:ℝ)*a)
    (hb : ∀ x ∈ K, ∀ i, |x i 3| ≤ R)
    (hd : 0 < δ) (hg : SpaceGap K δ)
    {g : 𝓢(Points 2,ℂ)} {C : ℝ}
    (hs : tsupport g ⊆ K) (ht : Controls (degree 2) 0 g C) :
    ‖smear N a u v e β hc Z l α r g‖ ≤
      (3 ^ degree 2 * C * Cubes.mass 2) *
        (amount u v N β κ Z l α * Tail.ray (Separated.radius a δ)) := by
  have hn := mul_nonneg (amount_nonneg u v β hc hw Z l α) (Tail.ray_pos (Separated.radius a δ)).le
  refine (Ultraviolet.localized ha ha' hn ht ?_).trans_eq (by ring)
  intro w h'
  have h : sample a w ∈ K := hs (subset_tsupport g h')
  exact (bound hz hl u v β hc hw (Separated.far ha hr hb hg h r)
    (Separated.radius_pos ha hd) α e).bound

end ChargeLimit.Neutral
