import NeutralWord

/-!
# One reference product for every frame and spatial orientation

The invariant finite part in the centered sector has a primitive under
the specified charge. The separated test is retained without shifting.
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
namespace EnergyUnits

variable {V Z H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    {T : Separated H V} {S : DottedSpin V Z} {fp : FinitePart}

structure ReferenceMean (S : DottedSpin V Z) (T : Separated H V) (fp : FinitePart) where
  Φ : AngularWord T Unit
  one : V
  ξ : ℂ
  v : V
  scalar : Φ.part fp () - ξ • one = S.q v
  target : S.target (S.q v) = S.q v

variable {G E F Y I J : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y]
    {P : Separated I E} {Q : Separated J F}
    {M : MovingProbes P (atTop : Filter ℝ)} {N : MovingProbes Q (atTop : Filter ℝ)}
    {R : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    (C : PeriodicComparison R M N m ξ ξP) (fp : FinitePart) (S : DottedSpin V Z)

structure NeutralData (C : PeriodicComparison R M N m ξ ξP)
    (S : DottedSpin V Z) (T : Separated H V) where
  one : V
  even : E →ₗ[ℂ] V
  odd : Y →ₗ[ℂ] V
  a : H → ℝ → ℂ
  error : mean_error (T := T) C one even a
  charge : ∀ y, even (R.b y) = S.q (odd y)
  spin : ∀ x, (∀ g, R.act g x = x) → S.target (even x) = even x

variable {C fp S} (D : NeutralData C S T)

omit [NormedSpace ℝ F] [FiniteDimensional ℂ F] in
theorem neutral_invariant {x : E}
    (h : fp.HasValue (fun t => R.average (C.d t)) x) (g : G) : R.act g x = x := by
  have a := h.map (LinearMap.toContinuousLinearMap (R.act g))
  apply a.unique
  have e : (fun t => LinearMap.toContinuousLinearMap (R.act g) (R.average (C.d t))) =
      fun t => R.average (C.d t) := funext fun t => R.invariant (C.d t) g
  rwa [e]

def NeutralData.reference (fp : FinitePart) : ReferenceMean S T fp where
  Φ := mean_word C D.one D.even D.a D.error
  one := D.one
  ξ := ξ
  v := D.odd (exact_part C fp).choose
  scalar := by
    rw [mean_field C fp D.one D.even D.a D.error (exact_part C fp).choose_spec,
      add_sub_cancel_left, D.charge]
  target := by
    rw [← D.charge]
    exact D.spin _ (neutral_invariant (C := C) (fp := fp) (exact_part C fp).choose_spec)

theorem NeutralData.turn (fp : FinitePart) (r : Module.End ℂ V)
    (he : ∀ x, (∀ g, R.act g x = x) → r (D.even x) = D.even x) :
    r (S.q (D.reference fp).v) = S.q (D.reference fp).v := by
  change r (S.q (D.odd _)) = S.q (D.odd _)
  rw [← D.charge]
  exact he _ (neutral_invariant (C := C) (fp := fp) (exact_part C fp).choose_spec)

#print axioms XuGap.EnergyUnits.neutral_invariant
#print axioms XuGap.EnergyUnits.NeutralData.turn
end EnergyUnits
end XuGap
