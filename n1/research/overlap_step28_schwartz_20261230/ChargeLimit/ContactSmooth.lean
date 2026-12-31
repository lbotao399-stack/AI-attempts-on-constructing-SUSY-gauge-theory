import ChargeLimit.ContactProduct
import ChargeLimit.CutoffPartition

/-! Actual integrability for every order, with or without the
simultaneous contact transformation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open MeasureTheory

lemma smooth_bare (x : Lattice N) (l : Paper.Field) :
    Smooth fun U : GaugeField (N*2) => bare x U l := by
  cases l with
  | bilinear u => exact smooth_const (plainBilinear x u)
  | strength i j s => exact field_smooth x (.strength i j s)

lemma smooth_mixed (M : MatrixZ) (x : Lattice N) (l : Paper.Field) :
    Smooth fun U : GaugeField (N*2) => Finite.mixed M x U l :=
  Smooth.sum _ fun m => Smooth.smul (smooth_const (M l m)) (field_smooth x m)

lemma smooth_raw (M : MatrixZ) (x : Lattice N) (l : Paper.Field) :
    Smooth fun U : GaugeField (N*2) => raw M x U l :=
  Smooth.sum _ fun m => Smooth.smul (smooth_const (M l m)) (smooth_bare x m)

lemma smooth_literal (M : MatrixZ) (w : Sites N) :
    Smooth fun U : GaugeField (N*2) => literal M U w := by
  induction w using List.reverseRecOn with
  | nil => simpa [literal] using (smooth_const (N:=N*2) (1 : Grassmann N))
  | append_singleton w i ih =>
    simp_rw [literal_snoc]
    exact ih.mul (smooth_mixed M i.1 i.2)

lemma smooth_word (M : MatrixZ) (w : Sites N) :
    Smooth fun U : GaugeField (N*2) => rawWord M U w := by
  induction w using List.reverseRecOn with
  | nil => simpa [rawWord] using (smooth_const (N:=N*2) (1 : Grassmann N))
  | append_singleton w i ih =>
    simp_rw [raw_snoc]
    exact ih.mul (smooth_raw M i.1 i.2)

lemma smooth_complete (M : MatrixZ) (w : Sites N) :
    Smooth fun U : GaugeField (N*2) => complete M U w :=
  (smooth_word M w).map (average N)

def weighted (β : ℝ) (c : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N)
    (U : GaugeField (N*2)) :=
  (wilsonWeight β c U : ℂ) *
    berezin (gaussian (C N * overlap (opposite N) (fermionLinks U)) * O U)

theorem smooth_integrable (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {O : GaugeField (N*2) → Grassmann N} (h : Smooth O) :
    Integrable (weighted β c O) (gaugeMeasure (N*2)) :=
  Paper.step03.2.2.2 β c hc O h.tame

theorem words_integrable (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (M : MatrixZ) (w : Sites N) :
    Integrable (weighted β c (fun U => literal M U w)) (gaugeMeasure (N*2)) ∧
    Integrable (weighted β c (fun U => complete M U w)) (gaugeMeasure (N*2)) :=
  ⟨smooth_integrable β hc (smooth_literal M w),smooth_integrable β hc (smooth_complete M w)⟩

end ChargeLimit.Contact
