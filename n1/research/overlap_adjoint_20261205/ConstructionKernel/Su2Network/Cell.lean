import Su2Network.Overlap

/-! Transport along every leg stays inside its original factor-three cell. Every occurrence of every internal link is expanded. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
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

variable [NeZero n] {d : Window}

theorem cell_distance (x : Site n) (y : Site (n*3)) (hy : ((cells n).symm y).1 = x) :
    (length (cells n (x,0)) y:ℝ) ≤ 8 := by
  have hh := root_slope (show (0:ℝ) ≤ 1 by norm_num)
    (incline (cells n (x,0)) (by norm_num)) x ((cells n).symm y).2
  unfold coarse at hh
  rw [show cells n (x,((cells n).symm y).2) = y by rw [← hy]; simp] at hh
  simpa using hh

def cellCost (s : ℝ) := 3 * (Real.exp (s*16) * linkCost s)

theorem cellCost_pos (s : ℝ) : 0 < cellCost s := by
  have := linkCost_pos s
  unfold cellCost
  positivity

theorem on_cell (U : Config (n*3)) (x : Site n) (e : Link (n*3))
    (he : ((cells n).symm e.1).1 = x) (hs : chargeRate d.rate * d.radius ≤ 1/2) :
    Rows d (color (cells n (x,0))) (color (cells n (x,0)))
      (fun u => move U u e - actual U e) (cellCost d.rate * d.radius) := by
  have hb := cell_distance x e.1 he
  refine ⟨fun _ _ => Real.exp (d.rate*16) * (linkCost d.rate * d.radius),?_,?_⟩
  · intro i j
    apply reposition ((link_rows U e hs).entry i j)
    unfold color
    rw [flip e.1]
    linarith
  intro i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by unfold cellCost; ring)

omit [NeZero n] in
theorem normal_word (U : Config n) (L : List (Link n)) : ‖word (actual U) L‖ ≤ 1 := by
  induction L with
  | nil => simp [word]
  | cons e L ih =>
    rw [show word (actual U) (e::L) = actual U e * word (actual U) L by simp [word]]
    apply (norm_mul_le _ _).trans
    rwa [link_norm,one_mul]

theorem path_cost (U : Config (n*3)) (x : Site n) (L : List (Link (n*3)))
    (he : ∀ e ∈ L, ((cells n).symm e.1).1 = x)
    (hs : chargeRate d.rate * d.radius ≤ 1/2) (hp : cellCost d.rate * d.radius ≤ 1) :
    Rows d (color (cells n (x,0))) (color (cells n (x,0)))
      (fun u => word (move U u) L - word (actual U) L)
      ((L.length:ℝ) * 4^L.length * (cellCost d.rate * d.radius)) := by
  induction L with
  | nil => simpa [word] using Rows.zero d (color (cells n (x,0))) (color (cells n (x,0)))
  | cons e L ih =>
    have hk := on_cell U x e (he e (by simp)) hs
    have ha := from_color d (cells n (x,0)) _ (link_norm U e).le
    have hb := from_color d (cells n (x,0)) _ (normal_word U L)
    have hf := (hk.add ha).congr (G:=fun u => move U u e) fun _ _ => sub_add_cancel _ _
    have hh := ((hf.mono (by linarith : cellCost d.rate*d.radius + 3 ≤ 4)).mul
      (ih (fun f h => he f (by simp [h])))).add (hk.mul hb)
    refine (hh.congr ?_).mono ?_
    · intro u _
      rw [Matrix.mul_sub,Matrix.sub_mul]
      simp only [word,List.map_cons,List.prod_cons]
      abel
    rw [List.length_cons,Nat.cast_succ,pow_succ]
    have hr := mul_nonneg (cellCost_pos d.rate).le d.radius_pos.le
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
      (n:=L.length)) hr]

end XuGap.Su2Construction.Network
end
