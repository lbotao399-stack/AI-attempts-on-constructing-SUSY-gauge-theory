import HeatLinear
import LocalBounds.WindowControl
import LocalBounds.OrderWords

/-!
# Locality of a limiting word after a compact common time smear
-/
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

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open Continuum (Chart basis)
variable {ρ r R M : ℝ} {n : ℕ} {W : ℕ → Ops D}

theorem heat_translate (m : Motion s) (x : Spacetime) (A B : Ops D) :
    translateOp m x (A*B) = translateOp m x A * translateOp m x B := by
  let R := (coreIso (translation_bands m x)).symm
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change R.symm (A.act (B.act (R v))) = R.symm (A.act (R (R.symm (B.act (R v)))))
  rw [R.apply_symm_apply]

theorem heat_site_translate (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (A : Point s) (x y : Spacetime) (j : ℕ) :
    translateOp m y (siteRead g pos A j x) = siteRead g pos A j (x+y) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(translateOp m y (siteRead g pos A j x)).act v⟫_ℂ = _
  rw [translate_form]
  change ⟪m.move y u,(Chart.line x).smear g pos A (siteTest j) (m.move y v)⟫_ℂ =
    ⟪u,(Chart.line (x+y)).smear g pos A (siteTest j) v⟫_ℂ
  rw [Chart.weak,Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  rw [move_sum,move_sum,show (Chart.line x).eval t + y =
    (Chart.line (x+y)).eval t from add_right_comm _ _ _]

theorem heat_word_smear (h : wholeBounds s W M n) (j : ℕ) (ho : IsOpen O) (f : TimeTest)
    (loc : ∀ t : ℝ, f t ≠ 0 → LinePoly P g q.positive O p
      (translateOp m (t • basis 0) (W j))) :
    heatAt P q O p (lineOperator g q.positive (wordPoint h j) f 0) := by
  intro i U hu hu'
  have k : cutGrowth s (W j) M n := ⟨h.1,fun d hd => (h.2 d hd).2 j⟩
  apply Subtype.ext
  apply time_integral_commute f (gradePhase p i)
    (fun t => (translateOp m (0+t • basis 0) (W j)).act) ⟨_,U.pair⟩
    (actual_weak g q.positive k 0 f)
  intro t ht
  rw [zero_add]
  exact congrArg Ops.act (heatAt_lines (q := q) ho (loc t ht) i U hu hu')

theorem heat_words (h : wholeBounds s W M n)
    (loc : ∀ r R : ℝ, 0 < r → ρ+r < R → ∀ᶠ j in atTop,
      ∀ t : ℝ, |t| ≤ r → LinePoly P g q.positive (diamond 0 R) p
        (translateOp m (t • basis 0) (W j))) :
    heatField P q p ρ (fun d => limUnder atTop (fun j => cutAt s d (W j))) := by
  refine ⟨limitPoint m h,fun _ hd => limit_point_value m h hd,fun r R hr hR f hf => ?_⟩
  apply heatAt_limit (Y := fun j => lineOperator g q.positive (wordPoint h j) f 0)
  · filter_upwards [loc r R hr hR] with j hj
    exact heat_word_smear h j (diamond_open 0 R) f (fun t ht =>
      hj t (le_of_not_gt fun k => ht (hf t k)))
  intro u v
  have w := weighted_weak g q.positive f (n+3) u v
  refine ((w.tendsto _).comp (word_table_limit m h)).congr' (Eventually.of_forall fun j => ?_)
  have eq : weightedMap g q.positive f (n+3) (tableValue m (wordPoint h j) 0) =
      lineOperator g q.positive (wordPoint h j) f 0 := table_read g q.positive (wordPoint h j) f 0
  exact congrArg (fun U : Ops D => ⟪u,U.act v⟫_ℂ) eq

#print axioms XuGap.EnergyUnits.heat_translate
#print axioms XuGap.EnergyUnits.heat_site_translate
#print axioms XuGap.EnergyUnits.heat_word_smear
#print axioms XuGap.EnergyUnits.heat_words

end EnergyUnits
end XuGap
