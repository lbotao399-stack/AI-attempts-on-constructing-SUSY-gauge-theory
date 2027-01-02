import YM.CF.Continuum.Billhead
import MeshPath

/-! # Compensation at level zero controls all retained Fock vectors -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
open YM.CF.Vale YM.CF.Vale.Grace
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
open scoped Topology ComplexOrder

theorem price_chain (v : ℕ → ℂ) (c : ℕ → ℝ) (i : ℕ)
    (h : ∀ j < i, |(v j).re - (v (j+1)).re| ≤ c j) :
    (v i).re - (v 0).re ≤ ∑ j ∈ Finset.range i, c j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih (fun j hj => h j (by omega)), (abs_le.mp (h i (by omega))).1]

theorem path_price_upper (s : Side) {β b t D A : ℝ}
    (hβ : 0 ≤ β) (hb : β ≤ b) (ht : 0 ≤ t) :
    Graph.taxY s β t D A ≤ Graph.taxY s b t |D| A := by
  unfold Graph.taxY
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left ?_ hβ).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)

variable {J : Robes N V W} {q : Chi} {k i : ℕ}
local notation "Ω" => cell m B R.L
theorem mesh_compensated_bound (H : MeshPath J q m k)
    (G : ∀ j, GramM (Ω j)) (he : H.v i = denZ (G i) U (H.S i))
    (c : ℕ → ℝ) (hc : ∀ j < i, |(G j).v.re - (G (j+1)).v.re| ≤ c j)
    {h a b r C d D A t : ℝ}
    (hl : Graph.Ledger h a a r C (G i))
    (hp : (G i).path.Bounds (G i).funds d D A)
    (hr : 0 ≤ r) (hh : 1 ≤ h) (hC : 0 ≤ C)
    (hβ : 0 ≤ (G i).beta) (hb : (G i).beta ≤ b)
    (ht : (G i).p.threshold = t) (y : Orbit (Ω i)) :
    ‖Complex.exp (-(G 0).v) • H.v i y‖ ≤
      Real.exp ((∑ j ∈ Finset.range i, c j) + Graph.taxY (More (Ω i)) b t |D| A +
        Window.flagBill (Ω i) a a C) := by
  have hf : Roof _ J.k δ J.n (H.S i) :=
    {(H.roof i) with paid := fun x => ((H.roof i).paid x).shrink J.hr.le}
  have hu := Window.extensive_price (G i) (H.S i) hf U (J.gran.trans (H.size i))
    hl hp hr hh hC hβ y
  have hv := price_chain (fun j => (G j).v) c i hc
  have hg := path_price_upper (More (Ω i)) (D:=D) (A:=A) hβ hb (G i).p.threshold_pos.le
  rw [ht] at hg
  rw [he]
  change ‖Complex.exp (-(G 0).v) • denZ (G i) U (H.S i) y‖ ≤ _
  rw [show -(G 0).v = ((G i).v - (G 0).v) + (-(G i).v) by ring,
    Complex.exp_add, mul_smul, norm_smul, Complex.norm_exp, Complex.sub_re]
  refine (mul_le_mul (Real.exp_monotone hv) hu (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_monotone
  rw [ht]
  linarith only [hg]

end
end Paper.Occupied
