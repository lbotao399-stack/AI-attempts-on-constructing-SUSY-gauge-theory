import TargetReconstruction.LabelTurns.Laws

/-!
# `StressFromQuarter` from `StressFromCurrent`

The two clauses on the labels come before the other laws of the stress tensor. With them `QuarterAngles` is `RightAngles`, and `StressFromCurrent` applies as it is.
-/

namespace TargetReconstruction
open LabelTurns

/-- The two clauses from the five laws `TurnLaws`. -/
def LabelsFromTurns : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    QuarterAngles o G → TurnLaws o G T S n →
      (∀ g v, IsNull G v → IsNull G (o.rot g v)) ∧
      ∀ A B A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))

theorem QuarterAngles.toRight {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} (h : QuarterAngles o G) (a : ∀ g v, IsNull G v → IsNull G (o.rot g v))
    (b : ∀ A B A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))) : RightAngles o G where
  empty := h.empty
  smooth := h.smooth
  even := h.even
  odd := h.odd
  translation := h.translation
  rotation := h.rotation
  positive := h.positive
  real := h.real
  bounded := h.bounded
  null_star := h.null_star
  null_rot := a
  star_star := h.star_star
  star_rot := b
  bound := h.bound

theorem labelsFromStress_of (h : LabelsFromTurns) : LabelsFromStress := fun V _ _ o G T S n Q L => h V o G T S n Q L.turn

theorem stressFromQuarter_of (h : LabelsFromTurns) (s : StressFromCurrent) : StressFromQuarter := by
  intro V _ _ o o' j d δ z y w G R S n Q t l f c
  have r := h V o G _ S n Q (turnLaws Q t f c)
  exact s V o o' j d δ z y w G R S n (Q.toRight r.1 r.2) t l f c

end TargetReconstruction
