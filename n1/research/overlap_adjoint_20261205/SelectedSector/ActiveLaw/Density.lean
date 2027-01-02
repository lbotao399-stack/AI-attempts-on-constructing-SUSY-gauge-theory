import ActiveLaw.Tilt

/-! The active change of variables is an equality of finite-dimensional measures. Keep g to the actual number of regular coordinates and the full covariance determinant with identity completion. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}
open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open WindowLog (energy mean linear Inactive)
variable {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)
    {O : ActualPhysicalWindowResidual851.NativeWindowRoster G}
open ActualPhysicalWindowResidual851
open WindowLog (quadratic_sum row_ratio)
variable {w : G → ℝ}

def Law (W : Windows I G) (Y : Rows G R) (C : Matrix G G ℝ) (w : G → ℝ) (g : ℝ) : Prop :=
  let Q := (active W.active C)⁻¹
  IsProbabilityMeasure (originalGaussianMeasure944 Q) ∧
  C.det = (active W.active C).det ∧
  Measurable (tilt W Y C w g) ∧
  (∀ z, weight W Y g (translate W w g z) = originalGaussianDensity944 Q z * tilt W Y C w g z) ∧
  volume.withDensity (weight W Y g) =
    ENNReal.ofReal (Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det) •
      Measure.map (translate W w g) ((originalGaussianMeasure944 Q).withDensity (tilt W Y C w g))

theorem law (small : ‖fullSelectedGram W Y*C-1‖ < 1)
    (zero : ∀ i, i ∉ W.active → w i = 0) (split : ∀ i, i ∉ W.active → Split C i 1)
    (c : C.PosDef) (hg : 0 < g) : Law W Y C w g := by
  have e := pointwise W Y small zero split c hg
  have b := tilt_measurable W Y small zero split c hg
  have p := active_pos c W.active
  refine ⟨originalGaussianProbability944 _ p.inv,determinant split,b,e,?_⟩
  have a := change p hg (fun i : W.active => w i) (weight_measurable W Y g) b e
  rw [Fintype.card_coe,← determinant split] at a
  exact a

theorem from_rows (p : (fullSelectedGram W Y).PosDef) (c : C.PosDef)
    (small : ‖fullSelectedGram W Y*C-1‖ < 1)
    (e : C = actualSymCovariance (fullSelectedGram W Y) O) (hg : 0 < g) :
    Law W Y C (mean (fullSelectedGram W Y) O (fullSelectedSource W Y)) g := by
  subst C
  have a (i : G) (hi : i ∉ W.active) := WindowLog.inactive_rows W Y O p hi
  exact law W Y small (fun i hi => (a i hi).2.2.2.1) (fun i hi => (a i hi).2.2.1) c hg

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.Law
#print axioms XuGap.ActiveLaw.law
#print axioms XuGap.ActiveLaw.from_rows
