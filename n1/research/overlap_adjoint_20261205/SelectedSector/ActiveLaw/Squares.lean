import ActiveLaw.Restriction

/-! Write the physical Gaussian input on regular coordinates alone. The constant, every affine row, and the entire active mask are inherited from the same fixed sector. -/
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

def squares (W : Windows I G) (Y : Rows G R) (x : W.active → ℝ) :=
  (∑ r, ((∑ i : W.active, Y.L r i*x i) + Y.f r)^2) / 2

omit [Fintype R] in
theorem rows (r : R) (x : W.active → ℝ) :
    selectedLinearValue W Y r (fill W.active x) = ∑ i : W.active, Y.L r i*x i := by
  rw [selectedLinearValue,support_sum W.active _ (by intro i hi; simp [fill,hi])]
  exact Finset.sum_congr rfl fun i _ => by simp [fill_inside,Windows.coeff,i.property]

theorem energy_fill (x : W.active → ℝ) :
    energy W Y (fill W.active x) = squares W Y x := by
  have z : (∑ i ∈ Finset.univ \ W.active, fill W.active x i ^ 2) = 0 := by
    exact Finset.sum_eq_zero fun i hi => by simp [fill,(Finset.mem_sdiff.mp hi).2]
  simp only [energy,rows,z,add_zero,squares]

omit [Fintype G] [DecidableEq G] in
theorem continuous_squares : Continuous (squares W Y) := by
  unfold squares
  fun_prop

def weight (W : Windows I G) (Y : Rows G R) (g : ℝ) (x : W.active → ℝ) :=
  ENNReal.ofReal (Real.exp (-squares W Y x / g^2))

omit [Fintype G] [DecidableEq G] in
theorem weight_measurable (g : ℝ) : Measurable (weight W Y g) := by
  have e := (continuous_squares W Y).measurable
  unfold weight
  fun_prop

def translate (W : Windows I G) (w : G → ℝ) (g : ℝ) (z : W.active → ℝ) :=
  (fun i : W.active => w i) + g • z

omit [Fintype G] in
theorem fill_translate {w : G → ℝ} (e : ∀ i, i ∉ W.active → w i = 0) (g : ℝ)
    (z : W.active → ℝ) : fill W.active (translate W w g z) = w + g • fill W.active z := by
  rw [translate,affine,restore e]

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.squares
#print axioms XuGap.ActiveLaw.rows
#print axioms XuGap.ActiveLaw.energy_fill
#print axioms XuGap.ActiveLaw.continuous_squares
#print axioms XuGap.ActiveLaw.weight
#print axioms XuGap.ActiveLaw.weight_measurable
#print axioms XuGap.ActiveLaw.translate
#print axioms XuGap.ActiveLaw.fill_translate
