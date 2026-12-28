import LocalBounds.OddBumps

/-!
# The odd columns of a genuine limiting word

Averaging in time is done before passing to the limit. We apply the
same limit theorem to the two columns and only use continuity of a
finite collection of matrix elements on their product space.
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

theorem Compose.right_pair_zero (s : Sector D) (he : 0 ≤ e)
    (h : A.dagger * B = gradePhase true true • (B * A.dagger)) (v : H) :
    ⟪s.right he A v,s.right he B v⟫_ℂ +
      ⟪s.right he B.dagger v,s.right he A.dagger v⟫_ℂ = 0 := by
  let u := s.cut.core he v
  have k : A.dagger.act (B.act u) = -(B.act (A.dagger.act u)) := by
    change (A.dagger * B).act u = _
    rw [h]
    exact neg_one_smul ℂ _
  change ⟪A.act u,B.act u⟫_ℂ + ⟪B.dagger.act u,A.dagger.act u⟫_ℂ = 0
  rw [A.pair,B.dagger.pair,B.involution,k,inner_neg_right,neg_add_cancel]

theorem Compose.translated_bumps (loc : F.Local g pos t) (hL : spatialAxes L)
    (hp : LinePoly F g pos (diamond 0 R) true A) (h : cutGrowth s A M n)
    (he : 0 ≤ e) {X Y : Spatial}
    (sep : (R+b.rOut)+(R+b.rOut) < ‖Y-X‖) (v : H) :
    let U := lineOperator g pos (actualPoint h) (timeBump b) 0
    ⟪s.right he (translateOp m (L X) U) v,s.right he (translateOp m (L Y) U) v⟫_ℂ +
    ⟪s.right he (translateOp m (L Y) U.dagger) v,s.right he (translateOp m (L X) U.dagger) v⟫_ℂ = 0 := by
  intro U
  have hd (z : Spacetime) : translateOp m z U.dagger = (translateOp m z U).dagger :=
    (pull_adjoint _ U).symm
  rw [hd,hd]
  apply right_pair_zero
  unfold U
  rw [shift_line,shift_line,zero_add,zero_add]
  exact odd_bumps g pos loc hL hp h sep

theorem Compose.word_columns (loc : F.Local g pos t) (hL : spatialAxes L)
    (hp : ∀ i, LinePoly F g pos (diamond 0 R) true (W i)) (h : wholeBounds s W M n)
    (he : 0 ≤ e) {X Y : Spatial}
    (sep : (R+b.rOut)+(R+b.rOut) < ‖Y-X‖) (v : H) :
    let U := lineOperator g pos (limitPoint m h) (timeBump b) 0
    ⟪s.right he (translateOp m (L X) U) v,s.right he (translateOp m (L Y) U) v⟫_ℂ +
    ⟪s.right he (translateOp m (L Y) U.dagger) v,s.right he (translateOp m (L X) U.dagger) v⟫_ℂ = 0 := by
  intro U
  let V (x : Spatial) (A : OpH) := m.U (-(L x)) (A (m.U (L x) v))
  let Z (p : (OpH) × (OpH)) :=
    ⟪V X p.1,V Y p.1⟫_ℂ + ⟪V Y p.2,V X p.2⟫_ℂ
  have hc : Continuous Z := by
    unfold Z V
    fun_prop
  simp only [right_move m he]
  change Z (s.right he U,s.right he U.dagger) = 0
  refine tendsto_nhds_unique (((hc.tendsto _).comp
    (word_right g pos h he (timeBump b))).congr' ?_) (tendsto_const_nhds (x:=(0:ℂ)))
  filter_upwards with i
  have hu : cutGrowth s (W i) M n := ⟨h.1,fun d hd => (h.2 d hd).2 i⟩
  have k := translated_bumps g pos loc hL (hp i) hu he sep v
  dsimp only at k
  simp only [right_move m he] at k
  exact k

#print axioms XuGap.Compose.right_pair_zero
#print axioms XuGap.Compose.translated_bumps
#print axioms XuGap.Compose.word_columns
end XuGap
