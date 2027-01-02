import LocalRows.Local

/-! Agreement on the union of the directed reads gives both frame means, all connector arguments and the gauge-rotated impulse. Repeated reads retain their multiplicities. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open PatchGap (value tangent word linear impulse adj)
open PhysicalWindows (Coordinate)
variable {n : ℕ} {V : E → Config n}
    {p : List (Link n × Bool)} {q : Link n × Bool} {z : Coordinate n}

open PatchGap (Fan Predictor Input Pairs)
variable [NeZero n] {S T J K I : Type} [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I] {m F C : ℕ}
    {u : Fan n S J} {a : Predictor n S T J K I}
variable (h : ∀ e, Jet N x t D A (fun y => fundamental (V y e)))

open PatchGap (wrap gauge coord)
open AxialCopies (predict orient)
variable (g : Site n → SU2) (w : ℝ) (forward : Bool)

open PatchGap (vary vary_zero slope rightRead)
variable {U : Config n}

variable {W : Config n}

theorem input_eq (p : ∀ e ∈ a.links, U e = W e) : a.input U = a.input W := by
  have l (i j : S) (k : J) := same_value p (a.left_read i j k)
  have r (i j : T) (k : K) := same_value p (a.right_read i j k)
  have d (i : I) := same_value p (a.connector_read i)
  simp only [Predictor.input,Fan.inputs,l,r,d]

theorem diff_eq (p : ∀ e ∈ a.links, U e = W e) (z : Coordinate n) :
    a.diff U z = a.diff W z := by
  have l (i j : S) (k : J) := (same_word p (a.left_read i j k) z).2
  have r (i j : T) (k : K) := (same_word p (a.right_read i j k) z).2
  have d (i : I) := (same_word p (a.connector_read i) z).2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    simp only [Predictor.diff,Fan.variation,l]
  · funext i j
    simp only [Predictor.diff,Fan.variation,r]
  exact funext d

theorem gauge_eq (p : ∀ e ∈ a.links, U e = W e) :
    ∀ e ∈ a.links, gauge g U e = gauge g W e := by
  intro e he
  rw [PatchGap.gauge,PatchGap.gauge,p e he]

theorem turned_eq (p : ∀ e ∈ a.links, U e = W e) (z : Coordinate n) :
    a.turned U z g = a.turned W z g := by
  simp only [Predictor.turned,diff_eq (a := a) (gauge_eq g p)]

theorem no_read (bad : z.1 ∉ a.links) (c : Fin 3) :
    reading (m := m) g w forward a U c z = 0 := by
  have e (i : Fin 3) : a.diff (gauge g U) (z.1,i) = 0 := a.none _ _ bad
  simp only [reading,project,impulseAt,Predictor.turned,e,smul_zero,Finset.sum_const_zero,
    map_zero,PatchGap.wrap,mul_zero,zero_mul,face,ite_self]

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.input_eq
#print axioms XuGap.LocalRows.diff_eq
#print axioms XuGap.LocalRows.gauge_eq
#print axioms XuGap.LocalRows.turned_eq
#print axioms XuGap.LocalRows.no_read
