import LocalBounds.UnitLocal
import LocalBounds.WordColumns

/-!
# Anticommutation of rescaled local operators in the original domain

The two translates are at arbitrary spacelike separated centers.
Each cutoff and each regularization still uses the original D.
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

theorem Compose.unit_translate (m : Motion s) (hr : 0 < r) (x : Spacetime) (A : Ops D) :
    translateOp (unitMotion m hr) x A = translateOp m (r • x) A := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(translateOp (unitMotion m hr) x A).act v⟫_ℂ = ⟪u,(translateOp m (r • x) A).act v⟫_ℂ
  rw [translate_form,translate_form]
  rfl

theorem Compose.scale_locality (loc : F.Local g pos t) (hr : 0 < r)
    (hp : LinePoly F g pos (diamond 0 (r*R)) true A)
    (x y : Spacetime) (sep : Apart (diamond x R) (diamond y R)) :
    translateOp (unitMotion m hr) x A.dagger * translateOp (unitMotion m hr) y A =
      gradePhase true true • (translateOp (unitMotion m hr) y A * translateOp (unitMotion m hr) x A.dagger) := by
  have ap := unit_apart hr sep
  rw [unit_diamond hr,unit_diamond hr] at ap
  rw [unit_translate,unit_translate]
  exact poly_local g pos loc (diamond_open _ _) (diamond_open _ _) ap
    (shift_diamond g pos (poly_dagger g pos hp) _) (shift_diamond g pos hp _)

theorem Compose.local_bumps (hL : spatialAxes L)
    (hp : ∀ x y : Spacetime, Apart (diamond x R) (diamond y R) →
      translateOp m x A.dagger * translateOp m y A =
        gradePhase true true • (translateOp m y A * translateOp m x A.dagger)) (h : cutGrowth s A M n)
    {X Y : Spatial} (sep : (R+b.rOut)+(R+b.rOut) < ‖Y-X‖) :
    let U := lineOperator g pos (actualPoint h) (timeBump b) (L X)
    let V := lineOperator g pos (actualPoint h) (timeBump b) (L Y)
    U.dagger * V = gradePhase true true • (V * U.dagger) := by
  dsimp only
  rw [bump_adjoint]
  have flip {U V : Module.End ℂ D} (e : U * V = gradePhase true true • (V * U)) :
      V * U = gradePhase true true • (U * V) := by
    rw [e,smul_smul,show gradePhase true true * gradePhase true true = 1 by
      simp [gradePhase],one_smul]
  apply Subtype.ext
  apply time_integral_commute (timeBump b) _ _ (time_core_pair g pos _ _ _)
    (adjoint_weak g pos h (L X) _)
  intro u hu
  apply flip
  apply time_integral_commute (timeBump b) _ _ ⟨_,(translateOp m (L X+u • basis 0) A.dagger).pair⟩
    (actual_weak g pos h (L Y) _)
  intro v hv
  apply flip
  exact congrArg Ops.act (hp _ _ (bumps_separated hL sep hu hv))

theorem Compose.bump_inner (hL : spatialAxes L)
    (hp : ∀ x y : Spacetime, Apart (diamond x R) (diamond y R) →
      translateOp m x A.dagger * translateOp m y A =
        gradePhase true true • (translateOp m y A * translateOp m x A.dagger)) (h : cutGrowth s A M n)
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
  exact local_bumps g pos hL hp h sep

theorem Compose.local_columns (hL : spatialAxes L)
    (hp : ∀ i, ∀ x y : Spacetime, Apart (diamond x R) (diamond y R) →
      translateOp m x (W i).dagger * translateOp m y (W i) =
        gradePhase true true • (translateOp m y (W i) * translateOp m x (W i).dagger)) (h : wholeBounds s W M n)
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
  have k := bump_inner g pos hL (hp i) hu he sep v
  dsimp only at k
  simp only [right_move m he] at k
  exact k

#print axioms XuGap.Compose.unit_translate
#print axioms XuGap.Compose.scale_locality
#print axioms XuGap.Compose.local_bumps
#print axioms XuGap.Compose.bump_inner
#print axioms XuGap.Compose.local_columns
end XuGap
