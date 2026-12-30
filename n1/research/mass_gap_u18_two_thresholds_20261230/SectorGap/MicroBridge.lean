import SectorGap.MicroAxis
import SectorGap.TurnLink

/-!
# Two-point matrices after disintegration

Only approach the boundary at fixed spacelike separation. In the
radius limit the continuation functions are evaluated in the open
tube. No estimate on a reflected four-point matrix is used.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace SectorGap.Micro

variable {T : Theory} {D : Decomposition T}

open Turn

abbrev Tubes := (Fin 2 → Fin 4 → ℂ) → ℂ

theorem label_spaces (h : LabelSpaces T) (F : Sector T) : LabelSpaces F.theory :=
  ⟨h.dim_mono,h.dim_finite,h.dim_top,h.der_dim,h.star_dim⟩

theorem label_rotations (h : LabelRotations T) (F : Sector T) : LabelRotations F.theory :=
  ⟨h.rot_dim,h.rot_poly⟩

theorem transfer (fp : FieldAtPoint) (pc : ProductsConverge) (loc : Localization)
    (h : Operators T) (l : LabelSpaces T) (r : LabelRotations T) (hd : Decomposes D)
    {V W : T.L} (est : Sharp T (back T V) (back T W))
    {u v : ℕ → ℝ} {w : ℕ → ℂ}
    (lt : ∀ q, u q < v q) (shrink : Tendsto (fun q => v q - u q) atTop (𝓝 0))
    (hw : ∀ q, ‖w q‖ ≤ (v q - u q)^4)
    {G : Tubes} {Y : D.Λ → Tubes}
    (mix : Continues T ![V,W] G) (sec : ∀ᵐ a ∂D.μ, Continues (D.F a).theory ![V,W] (Y a))
    {z : ℂ} (limit : Tendsto (fun q => w q * G (euclid ![clock (u q),clock (v q)]))
      atTop (𝓝 z)) :
    ∀ᵐ a ∂D.μ, Tendsto (fun q => w q * Y a (euclid ![clock (u q),clock (v q)]))
      atTop (𝓝 z) := by
  let axis := fun q => euclid ![clock (u q),clock (v q)]
  have ac : ∀ᵐ a ∂D.μ, ∀ q,
      Tendsto (reading (D.F a).theory V W (u q) (v q)) atTop (𝓝 (Y a (axis q))) := by
    filter_upwards [hd.operators,sec] with a ha sa
    exact fun q => at_pair ha (label_spaces l _) (label_rotations r _) V W sa (lt q)
  have small := compare fp pc loc h hd (V := V) (W := W)
    (z := fun q => G (axis q)) (Z := fun a q => Y a (axis q))
    est lt shrink hw (fun q => at_pair h l r V W mix (lt q)) ac
  filter_upwards [small] with a ha
  have t := ha.add limit
  rw [zero_add] at t
  exact t.congr fun q => by dsimp [axis]; rw [mul_sub,sub_add_cancel]

end SectorGap.Micro

#print axioms SectorGap.Micro.label_spaces
#print axioms SectorGap.Micro.label_rotations
#print axioms SectorGap.Micro.transfer
