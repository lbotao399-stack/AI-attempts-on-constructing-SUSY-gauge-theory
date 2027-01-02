import PatchGap.Average
import PatchGap.Support

/-! A common bound on both physical frame inputs and the connecting sample family. The same marked link is used in all three entries. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)
variable {N F C : ℕ} {δ : ℝ}

theorem Fan.size (f : Fan n S J) {u : Finset (Link n)} (h : closeOn V u δ)
    (a : ∀ x y j, possible (f.list x y j) ⊆ u)
    (len : ∀ x y j, (f.route x y j).length ≤ N)
    (hd : 0 ≤ δ) (s : flipCost*δ ≤ 1) :
    Size (unitCost^N) (price N*δ) (f.inputs V) (f.variation V z) (f.variation 1 z) := by
  have nn := mul_nonneg (price_nn N) hd
  refine Size.pi (unit_pos _).le nn fun x => Size.pi (unit_pos _).le nn fun y => ?_
  have t (j : J) := size_word h (a x y j)
    ((letters_length _ _).le.trans (len x y j)) hd s z
  have b := Size.avg f.nn f.total t
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,f.total,one_smul] at b
  exact b

structure Predictor.Length (p : Predictor n S T J K I) (F C : ℕ) : Prop where
  left : ∀ x y j, (p.l.route x y j).length ≤ F
  right : ∀ x y j, (p.r.route x y j).length ≤ F
  conn : ∀ i, (p.conn i).length ≤ C

theorem Predictor.size (l : p.Length F C) (h : closeOn V p.links δ)
    (hd : 0 ≤ δ) (s : flipCost*δ ≤ 1) :
    Size (unitCost^(max F C)) (price (max F C)*δ) (p.input V) (p.diff V z) (p.diff 1 z) := by
  have a := p.l.size V z h p.left_read (fun x y j => (l.left x y j).trans (le_max_left F C)) hd s
  have b := p.r.size V z h p.right_read (fun x y j => (l.right x y j).trans (le_max_left F C)) hd s
  refine a.prod (b.prod (Size.pi (unit_pos _).le (mul_nonneg (price_nn _) hd) ?_))
  intro i
  exact size_word h (p.connector_read i)
    ((letters_length _ _).le.trans ((l.conn i).trans (le_max_right F C))) hd s z

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Fan.size
#print axioms XuGap.PatchGap.Predictor.Length
#print axioms XuGap.PatchGap.Predictor.size
