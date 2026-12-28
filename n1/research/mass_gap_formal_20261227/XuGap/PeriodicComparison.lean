import XuGap.NeutralOrbit

/-!
# Equality of the periodic and four-space separated chiral coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {G E F Y I J α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J F}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}

/-- The empty insertion has been subtracted with the four-space
coefficient ξ in both geometries. a is the resulting four-space
product with separated spectators, in the rotated profiles.
u is the common expansion for those profiles. d belongs to the
unrotated expansion. Only four-space covariance is required. -/
structure PeriodicComparison (R : NeutralRing G E F Y)
    (M : MovingProbes P l) (N : MovingProbes Q l)
    (m : E →ₗ[ℂ] ℂ) (ξ ξP : ℂ) where
  a : G → I → α → ℂ
  u : G → α → E
  d : α → E
  common : ∀ g i, Tendsto (fun r => a g i r - M.read r i (u g r)) l (𝓝 0)
  rotated : ∀ g i, Tendsto
    (fun r => a g i r - M.read r i (R.act g (d r))) l (𝓝 0)
  periodic : ∀ g, Tendsto (fun r => ξP - ξ - m (u g r)) l (𝓝 0)
  move : J → I
  ward : ∀ j x, ∀ᶠ r in l, N.read r j (R.q x) = -M.read r (move j) x
  chiral : ∀ g j, ∀ᶠ r in l, a g (move j) r = 0

variable (C : PeriodicComparison R M N m ξ ξP)

omit [FiniteDimensional ℂ F] in
theorem PeriodicComparison.rotated_mean (g : G) :
    Tendsto (fun r => m (R.act g (C.d r))) l (𝓝 (ξP - ξ)) := by
  have h := M.unique (C.common g) (C.rotated g)
  have a := (m.continuous_of_finiteDimensional.tendsto _).comp h
  have b : Tendsto (fun r => m (C.u g r)) l (𝓝 (ξP - ξ)) := by
    have c : Tendsto (fun _ : α => ξP - ξ) l (𝓝 (ξP - ξ)) := tendsto_const_nhds
    simpa only [sub_sub_cancel,sub_zero] using c.sub (C.periodic g)
  simpa only [Function.comp_def,map_sub,map_zero,sub_sub_cancel,sub_zero] using b.sub a

omit [FiniteDimensional ℂ F] in
/-- Choose a basis once to make the shell identity simultaneous
for all local coefficients, including an unbounded moving one. -/
theorem PeriodicComparison.ward_all (j : J) :
    ∀ᶠ r in l, ∀ x, N.read r j (R.q x) = -M.read r (C.move j) x := by
  let b := Module.finBasis ℂ E
  have h := eventually_all.mpr fun i => C.ward j (b i)
  filter_upwards [h] with r hr
  have e : (N.read r j).comp R.q = -M.read r (C.move j) := b.ext hr
  exact fun x => LinearMap.congr_fun e x

theorem PeriodicComparison.rotated_closed (g : G) :
    Tendsto (fun r => R.q (R.act g (C.d r))) l (𝓝 0) := by
  apply N.zero
  intro j
  apply (C.rotated g (C.move j)).congr'
  filter_upwards [C.ward_all j,C.chiral g j] with r hr e
  rw [hr,e,zero_sub]

variable [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F] [l.NeBot]

include C in
theorem PeriodicComparison.equal
    (S : ∀ y, Nonempty (ClosedShell M (R.b y) m)) : ξP = ξ :=
  sub_eq_zero.mp (R.local_constant C.rotated_closed C.rotated_mean (periodic_variation S))

#print axioms XuGap.PeriodicComparison.rotated_mean
#print axioms XuGap.PeriodicComparison.ward_all
#print axioms XuGap.PeriodicComparison.rotated_closed
#print axioms XuGap.PeriodicComparison.equal

end XuGap
