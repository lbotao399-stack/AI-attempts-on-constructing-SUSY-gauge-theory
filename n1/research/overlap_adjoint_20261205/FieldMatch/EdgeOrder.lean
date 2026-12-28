import EdgeEnds

/-! # The two ordered analytic continuations of the same band product -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

def edgeColumn (X : Ops J.resolution.smooth) :=
  (edge_column_exists s hc hd X).choose

theorem edgeColumn_apply (X : Ops J.resolution.smooth) (u : H) :
    edgeColumn hc hd X u = (X.act (s.cut.core hd.le u) : H) :=
  (edge_column_exists s hc hd X).choose_spec u

def edgeOrder (X Y : Ops J.resolution.smooth) (z : ℂ) :=
  ContinuousLinearMap.adjoint (edgeColumn hc hd X.dagger) * (edgeWave J z * edgeColumn hc hd Y)

def edgeReverse (X Y : Ops J.resolution.smooth) (z : ℂ) :=
  edgeEnd J d z * edgeOrder hc hd Y X (-z) * edgeEnd J d z

def edgeProduct (X Y : Ops J.resolution.smooth) :=
  byOrder (edgeOrder hc hd X Y) (edgeReverse hc hd X Y)

theorem edgeOrder_deriv (hG : IsTranslationGenerator J 0 G)
    (X Y : Ops J.resolution.smooth) (z : ℂ) (hz : 0 ≤ z.re) :
    ∃ u, HasDerivWithinAt (edgeOrder hc hd X Y) u {w | 0 ≤ w.re} z := by
  obtain ⟨B,D,h⟩ := edge_moments hG (edgeColumn hc hd Y)
    (fun u => Y.act (s.cut.core hd.le u)) (edgeColumn_apply hc hd Y)
  exact ⟨_, ((hasDerivAt_const z (ContinuousLinearMap.adjoint (edgeColumn hc hd X.dagger))
    ).hasDerivWithinAt.mul (edgeWave_deriv J hz _ B D h))⟩

theorem edgeReverse_deriv (hG : IsTranslationGenerator J 0 G)
    (X Y : Ops J.resolution.smooth) (z : ℂ) (hz : z.re ≤ 0) :
    ∃ u, HasDerivWithinAt (edgeReverse hc hd X Y) u {w | w.re ≤ 0} z := by
  obtain ⟨u,hu⟩ := edgeOrder_deriv hc hd hG Y X (-z) (by simpa using hz)
  have hn : HasDerivWithinAt (fun w : ℂ => -w) (-1) {w | w.re ≤ 0} z :=
    (hasDerivAt_id' z).neg.hasDerivWithinAt
  have k := hu.scomp z hn (fun w hw => by simpa using (show w.re ≤ 0 from hw))
  have t := (edgeEnd_deriv J hd.le z).hasDerivWithinAt (s := {w | w.re ≤ 0})
  exact ⟨_,(t.mul k).mul t⟩

theorem edgeProduct_diff (hG : IsTranslationGenerator J 0 G)
    (X Y : Ops J.resolution.smooth)
    (axis : ∀ z : ℂ, z.re = 0 → ‖z‖ < r → edgeOrder hc hd X Y z = edgeReverse hc hd X Y z)
    (hz : ‖z‖ < r) :
    DifferentiableAt ℂ (edgeProduct hc hd X Y) z :=
  byOrder_differentiable (edgeOrder_deriv hc hd hG X Y)
    (edgeReverse_deriv hc hd hG X Y) axis hz

theorem edgeOrder_zero (X Y : Ops J.resolution.smooth) :
    edgeProduct hc hd X Y 0 = cutAt s d (X * Y) := by
  have h : edgeWave J 0 = 1 := by
    rw [edgeWave,show edgePhase 0 = fun _ => 1 from funext fun p => by simp [edgePhase],J.one]
  rw [edgeProduct,byOrder,if_pos (by simp),edgeOrder,h,one_mul]
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    edgeColumn_apply,edgeColumn_apply,word_matrix s hd]
  have t := X.dagger.pair
  rw [Ops.involution] at t
  exact t _ _

#print axioms XuGap.EnergyUnits.edgeColumn_apply
#print axioms XuGap.EnergyUnits.edgeOrder_deriv
#print axioms XuGap.EnergyUnits.edgeReverse_deriv
#print axioms XuGap.EnergyUnits.edgeProduct_diff
#print axioms XuGap.EnergyUnits.edgeOrder_zero

end EnergyUnits
end XuGap
