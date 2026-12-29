import PhysicalSelection.GroundRead
import CommonRing.HeatPair
/-! The two charge Ward tests are stable under the same spectral calculus.
Only the two legs on which the charge acts must be smooth. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} (S : Superalgebra J.resolution.smooth)
    (gen : ∀ j, IsTranslationGenerator J j (S.P j))
local notation "D" => J.resolution.smooth

def boundedChiral (X : H →L[ℂ] H) : Prop :=
  ∀ i (u v : D), ⟪(S.Q i u:H),X v⟫_ℂ = ⟪(u:H),X (S.bar i v)⟫_ℂ

include gen in
theorem spectral_ward {a : FourMomentum → ℂ} (ha : BoundedSymbol a) :
    boundedChiral S (J.read a) := by
  intro i u v
  refine actualSectorsSameRead J _ _ _ _ (fun x => ?_) ha
  change ⟪S.Q i u,J.translate (jointVector x) v⟫_ℂ =
    ⟪u,J.translate (jointVector x) (S.bar i v)⟫_ℂ
  rw [S.adj,actualPresectorBar_move J S (gen 0).cutoff gen]

include gen in
theorem spectral_smoothed (i : Fin 2) {r : ℝ} (hr : 0 < r) (v : D) :
    smoothed J hr (S.Q i v) = S.Q i (smoothed J hr v) ∧
    smoothed J hr (S.bar i v) = S.bar i (smoothed J hr v) := by
  constructor
  · apply Subtype.ext
    apply sub_eq_zero.mp
    apply J.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
    intro u
    rw [inner_sub_right,sub_eq_zero]
    change ⟪u,smoothed J hr (S.Q i v)⟫_ℂ = ⟪u,S.Q i (smoothed J hr v)⟫_ℂ
    rw [← S.adj_bar]
    refine actualSectorsSameRead J _ _ _ _ (fun x => ?_) (heat_bounded hr.le)
    change ⟪u,J.translate (jointVector x) (S.Q i v)⟫_ℂ =
      ⟪S.bar i u,J.translate (jointVector x) v⟫_ℂ
    rw [S.adj_bar,actualPresectorQ_move J S (gen 0).cutoff gen]
  · apply Subtype.ext
    apply sub_eq_zero.mp
    apply J.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
    intro u
    rw [inner_sub_right,sub_eq_zero]
    change ⟪u,smoothed J hr (S.bar i v)⟫_ℂ = ⟪u,S.bar i (smoothed J hr v)⟫_ℂ
    rw [← S.adj]
    exact (spectral_ward S gen (heat_bounded hr.le) i u v).symm

include gen in
theorem heat_ward (A : PointForm J.resolution.pieces)
    (ha : ∀ i (u v : D), A.read 0 (S.Q i u) v = A.read 0 u (S.bar i v))
    {r : ℝ} (hr : 0 < r) : boundedChiral S (heatInsert A hr) := by
  intro i u v
  rw [heat_entry,heat_entry,(spectral_smoothed S gen i hr u).1,
    (spectral_smoothed S gen i hr v).2,ha]

#print axioms XuGap.NativeSchwartz.boundedChiral
#print axioms XuGap.NativeSchwartz.spectral_ward
#print axioms XuGap.NativeSchwartz.spectral_smoothed
#print axioms XuGap.NativeSchwartz.heat_ward
end XuGap.NativeSchwartz
