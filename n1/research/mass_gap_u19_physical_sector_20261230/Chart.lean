import GapOfTheory
import WardLib.ModelPoint

/-! The Ward chart uses the reflected scalar. Keep its actual coefficient. -/

noncomputable section
open MeasureTheory GoT GoT.Ward
open GoT.WardLib GoT.WardLib.ModelCharges GoT.WardLib.StressCharge XuGap.NativeSchwartz
open scoped ComplexConjugate InnerProductSpace
namespace PhysicalSector

variable {T : Theory} {ξ w : ℂ}

/-- The chiral reading and the opposite chirality in the chart. -/
structure Matched (M : Model T) (ξ w : ℂ) : Prop where
  nonzero : M.C.mean M.s ≠ 0
  scalar : ∃ u : ℂ, u ≠ 0 ∧ T.star T.φ = u • T.φb ∧
    u * M.C.mean M.s = conj w ∧ (u * M.C.mean M.s)^2 = conj ξ
  identity : ∀ v y, M.C.point M.one v y = ⟪(v : T.H), (y : T.H)⟫_ℂ
  stress : ∀ j r (hr : 1 ≤ r) v,
    (stressForm M.C (2 * M.c) j 0 (fixedWindow r) v : T.H) =
      T.field (T.momentumDensity j) (win r hr) (low M v)

theorem matched (h : SYM T) (M : Model T) (hw : w ≠ 0) (sq : w^2 = ξ)
    (val : ∀ f : Test, ⟪(T.Ω : T.H), (T.field T.φ f T.Ω : T.H)⟫_ℂ = w * ∫ x, f x) :
    Matched M ξ w := by
  obtain ⟨L, value, _, _, _, star⟩ := Proof.VacuumValue Proof.RealFormDense T h
  obtain ⟨e, he⟩ := exists_shrinks 0
  have ep : L T.φ = w := by
    have t := (value T.φ (e 0)).symm.trans (val (e 0))
    rwa [(he 0).2.1, mul_one, mul_one] at t
  obtain ⟨u, hu⟩ := h.φ_star
  have link : u * M.C.mean M.s = conj w := by
    rw [ModelPoint.mean_s M (value T.φb), ← ep, ← star, hu, map_smul, smul_eq_mul]
  have ne : u * M.C.mean M.s ≠ 0 := by
    rw [link]
    exact (map_ne_zero _).mpr hw
  refine ⟨right_ne_zero_of_mul ne, ⟨u, left_ne_zero_of_mul ne, hu, link, ?_⟩,
    ModelPoint.unit_point M, WardProof.ChargeExists.stress_eq
      (Proof.LabelAlgebra Proof.FieldTranslation) h M⟩
  rw [link, ← map_pow, sq]

#print axioms PhysicalSector.Matched
#print axioms PhysicalSector.matched
end PhysicalSector
