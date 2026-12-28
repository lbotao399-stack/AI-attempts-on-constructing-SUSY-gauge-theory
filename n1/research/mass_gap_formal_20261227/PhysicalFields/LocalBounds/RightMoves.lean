import LocalBounds.ActualStrong
import LocalBounds.LineLocal

/-!
# Spatial translates with the cutoff at the input alone

These are bounded columns on the full Hilbert space. No assertion
of operator norm continuity of the unsandwiched motion is used.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {b : ContDiffBump (0:ℝ)} {a c : Λ} {x y : Spacetime} {R : ℝ}
    {L : Spatial →L[ℝ] Spacetime}

theorem Compose.right_move (m : Motion s) (he : 0 ≤ e) (A : Ops D) (x : Spacetime) (v : H) :
    s.right he (translateOp m x A) v = m.U (-x) (s.right he A (m.U x v)) := by
  have k : s.cut.core he (m.U x v) = m.move x (s.cut.core he v) :=
    Subtype.ext (DFunLike.congr_fun (ambient_reduce m he x).eq v)
  change m.U (-x) (A.act (m.move x (s.cut.core he v))) = m.U (-x) (A.act (s.cut.core he _))
  rw [k]

theorem Compose.right_move_bound (m : Motion s) (he : 0 ≤ e) (A : Ops D) (x : Spacetime) :
    ‖s.right he (translateOp m x A)‖ ≤ ‖s.right he A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [right_move m he,m.unit_norm]
  simpa only [m.unit_norm] using (s.right he A).le_opNorm (m.U x v)

theorem Compose.moving_vector (m : Motion s) {I : Type*} [TopologicalSpace I]
    {x : I → Spacetime} {v : I → H} (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun t => m.U (x t) (v t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have a : Tendsto (fun r => m.U (x r) (v r) - m.U (x r) (v t)) (𝓝 t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [← map_sub,m.unit_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hv.tendsto t)
  have b := ((m.strong (v t)).comp hx).tendsto t
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using a.add b

theorem Compose.right_move_cont (m : Motion s) (he : 0 ≤ e) (A : Ops D)
    (L : Spatial →L[ℝ] Spacetime) (v : H) :
    Continuous (fun x => s.right he (translateOp m (L x) A) v) := by
  simp_rw [right_move m he]
  exact moving_vector m L.continuous.neg
    ((s.right he A).continuous.comp ((m.strong v).comp L.continuous))

theorem Compose.right_odd_pair (loc : F.Local g pos t) (he : 0 ≤ e)
    (ho : IsOpen O) (ho' : IsOpen O') (sep : Apart O O')
    (ha : LinePoly F g pos O true A) (hb : LinePoly F g pos O' true B) (v : H) :
    ⟪s.right he A v,s.right he B v⟫_ℂ +
      ⟪s.right he B.dagger v,s.right he A.dagger v⟫_ℂ = 0 := by
  let u := s.cut.core he v
  have h := poly_local g pos loc ho ho' sep (poly_dagger g pos ha) hb
  have k : A.dagger.act (B.act u) = -(B.act (A.dagger.act u)) := by
    change (A.dagger * B).act u = _
    rw [h]
    exact neg_one_smul ℂ _
  change ⟪A.act u,B.act u⟫_ℂ + ⟪B.dagger.act u,A.dagger.act u⟫_ℂ = 0
  rw [A.pair,B.dagger.pair,B.involution,k,inner_neg_right,neg_add_cancel]

#print axioms XuGap.Compose.right_move
#print axioms XuGap.Compose.right_move_bound
#print axioms XuGap.Compose.moving_vector
#print axioms XuGap.Compose.right_move_cont
#print axioms XuGap.Compose.right_odd_pair
end XuGap
