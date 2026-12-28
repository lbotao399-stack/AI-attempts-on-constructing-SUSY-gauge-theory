import SpacelikeBox
import PhysicalSector
import LocalBounds.ActualLocal

/-!
# Locality of an actual word in changed energy units

Both the word and its domain adjoint are translated and smeared
before any compression. Graded locality is used in the original
theory at every pair of times in the supports.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {p : Bool} {A : Ops D} {W : ℕ → Ops D}
    {M R : ℝ} {d : ℕ}
    (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

theorem translate (m : Motion s) (hr : 0 < r) (x : Spacetime) (A : Ops D) :
    translateOp (motion m hr) x A = shifted m (r • x) A := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(translateOp _ _ _).act v⟫_ℂ = ⟪u,(shifted _ _ _).act v⟫_ℂ
  rw [translate_form,shifted_form]
  rfl

theorem cut_dagger (s : Sector D) (he : 0 < e) (A : Ops D) :
    cutAt s e A.dagger = ContinuousLinearMap.adjoint (cutAt s e A) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [word_matrix s he,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (cutAt s e A x),word_matrix s he,inner_conj_symm,A.pair]

theorem growth_dagger (h : cutGrowth s A M d) : cutGrowth s A.dagger M d := by
  refine ⟨h.1,fun e he => ?_⟩
  rw [cut_dagger s he,ContinuousLinearMap.adjoint.norm_map]
  exact h.2 e he

theorem actual_dagger (h : cutGrowth s A M d) (b : ContDiffBump (0:ℝ)) (x : Spacetime) :
    (lineOperator g pos (actualPoint h) (timeBump b) x).dagger.act =
      (Chart.line x).smear g pos (actualPoint (growth_dagger h)) (timeBump b) := by
  have eq : Chart.conjugateTest (timeBump b) = timeBump b := by
    ext u
    rw [Chart.conjugate_value]
    exact Complex.conj_ofReal _
  apply (lineOperator g pos (actualPoint h) (timeBump b) x).pair.unique
  have e : ∀ u v, (actualPoint (growth_dagger h)).form u v =
      conj ((actualPoint h).form v u) := by
    intro u v
    change ⟪u,A.dagger.act v⟫_ℂ = conj ⟪v,A.act u⟫_ℂ
    rw [inner_conj_symm,A.pair]
  have ha := Chart.pair (Chart.line x) g pos e (timeBump b)
  rwa [eq] at ha

theorem outer_support {u : ℝ} (h : timeBump outerTime u ≠ 0) : |u| < 1/4 := by
  have hs : u ∈ Function.support (outerTime.normed volume) := by
    intro hz
    exact h (by change (outerTime.normed volume u : ℂ) = 0; rw [hz,Complex.ofReal_zero])
  rw [outerTime.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  change |u| < 1/8 at hs
  linarith

theorem poly_crossing (loc : F.Local g pos t) (hr : 0 < r)
    (h : LinePoly F g pos (diamond 0 (r*R)) true A)
    (T : Spatial ≃ₗᵢ[ℝ] Spatial) {z y : Spatial}
    (sep : 2*(R+1) < ‖y-z‖) {a b : ℝ} (ha : |a| < 1/4) (hb : |b| < 1/4) :
    let X := translateOp (motion m hr) (merge (0,T z)+a • basis 0) A.dagger
    let Y := translateOp (motion m hr) (merge (0,T y)+b • basis 0) A
    X * Y = gradePhase true true • (Y * X) := by
  dsimp only
  rw [translate,translate]
  exact poly_local g pos loc (diamond_open _ _) (diamond_open _ _) (spacelike hr T sep ha hb)
    (shift_diamond g pos _ (poly_dagger g pos h)) (shift_diamond g pos _ h)

#print axioms XuGap.EnergyUnits.translate
#print axioms XuGap.EnergyUnits.cut_dagger
#print axioms XuGap.EnergyUnits.growth_dagger
#print axioms XuGap.EnergyUnits.actual_dagger
#print axioms XuGap.EnergyUnits.outer_support
#print axioms XuGap.EnergyUnits.poly_crossing
end EnergyUnits
end XuGap
