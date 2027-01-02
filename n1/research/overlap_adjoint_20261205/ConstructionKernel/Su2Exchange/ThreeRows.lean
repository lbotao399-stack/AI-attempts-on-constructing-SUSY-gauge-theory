import Su2Exchange.ThermalLift

/-! Add the gauge, determinant and bad-site contributions without paying for a separate ball at each bad factor. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable [Fintype E] [MeasurableSpace Y] {γ : Measure Y} {b : E → (I → Y) → ℝ} {c : ℝ}
variable {t L g K : ℝ} {X : E → Finset I} {v : E → ℝ}
variable {D' : Free n → I → ℝ}

variable {B : ℕ}

theorem combined_row (hs : 0 < s) (hp : multiplicity (n:=n) p s D) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ)
    (hpf : 4 * smallCoeff s δ N * rowCost s D J ≤ 1/4)
    (htail : badCost s D B * (L^2 * Real.exp (-t*R^2)) ≤ 1/4)
    (i : I) (hX : Row X (fun e => 4*v e) (rho (n:=n) p) (2*(s/8)) i ≤ 1/2) :
    Row (Sum.elim (Sum.elim X (expandedShell p J)) (nearby p B))
      (activity L t R (Sum.elim v (uniformFactors n s (smallCoeff s δ N))))
      (rho (n:=n) p) (2*(s/8)) i ≤ 1 := by
  have ha := (factor_row hs hδ hp hD J N i).trans hpf
  have hb := (near_row hs.le hp hD B (q:=L^2 * Real.exp (-t*R^2)) (by positivity) i).trans htail
  have he : (fun e => 4 * Sum.elim v (uniformFactors n s (smallCoeff s δ N)) e) =
      Sum.elim (fun e => 4*v e) (fun e => 4 * uniformFactors n s (smallCoeff s δ N) e) := by
    funext e
    cases e <;> rfl
  rw [activity,split_row,he,split_row]
  exact (add_le_add (add_le_add hX ha) hb).trans (by norm_num)

omit [Fintype E] [MeasurableSpace Y] [DecidableEq I] in
theorem combined_controls (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1) (hδ : 0 ≤ δ)
    (h : Extension β m V s f) (hP : SmallImage p J P u R δ z) (hl : 2*(N+J) ≤ B)
    (hr : Controlled b u R X ∅ v) (hX : BallCover X (nearby p B) ∅)
    (hv : ∀ e, 0 ≤ v e) (ha : Supported X b) (hmap : LocalMap p J P) :
    let Z := Sum.elim X (expandedShell p J)
    let H := (∅ : Finset E).disjSum (longShells n N)
    let q := Sum.elim v (uniformFactors n s (smallCoeff s δ N))
    Supported Z (withPfaffian b f z P) ∧ BallCover Z (nearby p B) H ∧
      Controlled (withPfaffian b f z P) u R Z H q ∧ ∀ e, 0 ≤ q e := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rintro (e|e)
    · exact ha e
    · exact transformed_support hmap f z e
  · rintro (e|e) he
    · exact hX e (fun h => he (inl_mem_disjSum.mpr h))
    · exact covers_small p hl e (fun h => he (inr_mem_disjSum.mpr h))
  · rintro (e|e) w hw
    · exact hr e w (hw.imp_left inl_mem_disjSum.mp)
    · exact small_interaction hs hm hm' hδ h hP N e w (hw.imp_left inr_mem_disjSum.mp)
  rintro (e|e)
  · exact hv e
  · exact mul_nonneg (smallCoeff_nonneg hs hδ N) (Real.exp_pos _).le

end XuGap.Su2Construction.Exchange
end
