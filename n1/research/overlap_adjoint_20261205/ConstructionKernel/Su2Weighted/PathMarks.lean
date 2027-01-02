import Su2Weighted.Majorana

/-! An actual average entry depends only on its own ordered path. A single missing mark annihilates the entire ordered derivative, at any position. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {e : Link n} {A : Config n → E}

def ignores (e : Link n) (A : Config n → E) : Prop :=
  ∀ U V, (∀ b, b ≠ e → U b = V b) → A U = A V

theorem ignores_word (h : ignores e A) (L : List (Rotation n)) :
    ignores e (original L A) := by
  induction L with
  | nil => exact h
  | cons d L ih =>
    intro U V he
    rw [original,original,Measured.velocity,Measured.velocity]
    congr 1
    funext t
    apply ih
    intro b hb
    change d.path.g t b * U b = d.path.g t b * V b
    rw [he _ hb]

theorem absent (h : ignores e A) (L : List (Rotation n)) (hl : e ∈ L.map Rotation.site)
    (U : Config n) : original L A U = 0 := by
  induction L generalizing U with
  | nil => simp at hl
  | cons d L ih =>
    rw [original,Measured.velocity]
    rcases List.mem_cons.mp hl with he|he
    · have hv (t : ℝ) : original L A (d.path.flow.move t U) = original L A U := by
        apply ignores_word h
        intro b hb
        change d.path.g t b * U b = U b
        rw [d.off b (he ▸ hb),one_mul]
      simp only [hv]
      exact (hasDerivAt_const _ _).deriv
    simp only [ih he]
    exact (hasDerivAt_const _ _).deriv

theorem avg_path (V : Config (n*3)) (x : Site n) (u : Site 3) (s t : Fin 4) (i j : Fin 3)
    (L : List (Rotation (n*3))) (e : Link (n*3)) (hl : e ∈ L.map Rotation.site)
    (he : e ∉ route x u) :
    original L (fun U => average U (x,s,i) (cells n (x,u),t,j)) V = 0 := by
  apply absent _ L hl V
  intro U W huw
  have ha : word (actual U) (route x u) = word (actual W) (route x u) := by
    unfold word
    congr 1
    apply List.map_congr_left
    intro b hb
    rw [actual,actual,huw b (by rintro rfl; exact he hb)]
  dsimp only
  rw [← avg_actual,← avg_actual,avg_at,avg_at]
  simp [branch,ha]

end XuGap.Su2Construction.Weighted
end
