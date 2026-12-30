import Recovered.Signs

/-! Approximate Ward and chiral identities are tested on the actual moving contact. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {G E D Y I J α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J D}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R : NeutralRing G E D Y} {m : E →ₗ[ℂ] ℂ} {ξ : ℂ}
    {S : MagneticScales} {F : Boxes S} {B : ℕ → ℕ} {z₀ : SectorLimits F B}
    {R₀ : ℕ → ℝ} {P₀ : ∀ k, 0 < R₀ k} (Z : ShellSelection P₀ z₀)
    (H : Holding z₀) (p : PatchChoice)


structure Residuals (R : NeutralRing G E D Y) (M : MovingProbes P l) (N : MovingProbes Q l)
    (m : E →ₗ[ℂ] ℂ) (ξ : ℂ) (z : SectorLimits F B) where
  test : G → I → α → ℂ
  field : G → α → E
  contact : α → E
  common : ∀ g i, Tendsto (fun r => test g i r - M.read r i (field g r)) l (𝓝 0)
  rotated : ∀ g i, Tendsto (fun r => test g i r - M.read r i (R.act g (contact r))) l (𝓝 0)
  periodic : ∀ g, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in l, ∃ y : UnitProfiles S,
    ∃ᶠ t in inOrder, ‖y.read (z.stage t) - (ξ + m (field g r))‖ ≤ ε
  move : J → I
  ward : ∀ g j, Tendsto (fun r => N.read r j (R.q (R.act g (contact r))) +
    M.read r (move j) (R.act g (contact r))) l (𝓝 0)
  chiral : ∀ g j, Tendsto (test g (move j)) l (𝓝 0)
  shells : ∀ y, Nonempty (ClosedShell M (R.b y) m)

variable (C : Residuals R M N m ξ z₀)

include H in
theorem read_unit (y : UnitProfiles S) :
    Tendsto (fun t => y.read (z₀.stage t)) inOrder (𝓝 (amplitude Z p:ℂ)) := by
  have a := fixed_signed Z H p y.separated y.cf y.cg y.pf y.pg
  rw [y.unit,mul_one] at a
  exact a

include H C in
omit [FiniteDimensional ℂ D] in
theorem periodic_error (g : G) :
    Tendsto (fun r => (amplitude Z p:ℂ) - ξ - m (C.field g r)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [C.periodic g (ε/2) (half_pos hε)] with r u
  obtain ⟨y,e⟩ := u
  rw [dist_zero_right,sub_sub]
  exact (le_of_tendsto_of_frequently ((read_unit Z H p y).sub_const _).norm e).trans_lt
    (half_lt_self hε)

include C in
theorem closed_error (g : G) :
    Tendsto (fun r => R.q (R.act g (C.contact r))) l (𝓝 0) := by
  apply N.zero
  intro j
  have u := ((C.ward g j).add (C.rotated g (C.move j))).sub (C.chiral g j)
  rw [zero_add,sub_zero] at u
  exact u.congr fun _ => by ring

#print axioms XuGap.MagneticGrid.Recovered.Residuals
#print axioms XuGap.MagneticGrid.Recovered.read_unit
#print axioms XuGap.MagneticGrid.Recovered.periodic_error
#print axioms XuGap.MagneticGrid.Recovered.closed_error

end XuGap.MagneticGrid.Recovered
end
