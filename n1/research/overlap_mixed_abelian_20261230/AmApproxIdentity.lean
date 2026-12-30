import AmNormPair
import AmApproaching

/-!
# Extend a paired identity by changing only projected test vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem pass_pair (s : Seed T)
    (p : ∀ X ∈ localPoly T, ∀ Y ∈ localPoly T, IsAdj X Y →
      Paired T (proj T (X T.Ω)) (proj T (Y T.Ω)))
    (l : ∀ X ∈ localPoly T, ∀ Y ∈ localPoly T, IsAdj X Y →
        ‖(proj T (Y T.Ω) : T.H)‖ = ‖(proj T (X T.Ω) : T.H)‖)
    {b d : T.H} (h : Paired T b d) (v w : T.H)
    (k : ∀ X ∈ localPoly T, ∀ Y ∈ localPoly T, IsAdj X Y →
      ⟪(proj T (Y T.Ω) : T.H),v⟫_ℂ = ⟪w,(proj T (X T.Ω) : T.H)⟫_ℂ) :
    ⟪d,v⟫_ℂ = ⟪w,b⟫_ℂ := by
  by_contra hn
  let δ := ‖⟪d,v⟫_ℂ - ⟪w,b⟫_ℂ‖
  have t : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have j : 0 < ‖v‖ + ‖w‖ + 1 := by positivity
  obtain ⟨X,r,o⟩ := approximate s h.1 (div_pos t j)
  obtain ⟨Y,q,e⟩ := dual s r
  have g := norm_pair s l (subtract (p X r Y q e) h)
  have f := k X r Y q e
  have c : δ ≤ ‖(proj T (X T.Ω) : T.H)-b‖ * (‖v‖ + ‖w‖) := by
    rw [show δ = ‖⟪w,(proj T (X T.Ω) : T.H)-b⟫_ℂ -
          ⟪(proj T (Y T.Ω) : T.H)-d,v⟫_ℂ‖ by
        rw [inner_sub_right,inner_sub_left,f]
        unfold δ
        congr 1
        abel]
    refine (norm_sub_le _ _).trans ?_
    rw [mul_add,add_comm (‖(proj T (X T.Ω) : T.H)-b‖ * ‖v‖), mul_comm _ ‖w‖]
    exact add_le_add (norm_inner_le_norm _ _)
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _)))
  have z := (lt_div_iff₀ j).mp o
  linarith [norm_nonneg ((proj T (X T.Ω) : T.H) - b)]

#print axioms MixedVacuum.pass_pair
end MixedVacuum
