import Su2Network.Tree

/-! One row sees at most 81 sites. A row of the transpose sees only one coarse site. -/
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

def block (x : Site n) := Finset.univ.image (fun y : Site 3 => cells n (x,y))

omit [NeZero n] in
theorem block_count (x : Site n) : ((block x).card:ℝ) ≤ 81 := by
  have hh : (block x).card ≤ 81 :=
    Finset.card_image_le.trans (by simp [Site,Fintype.card_prod])
  exact_mod_cast hh

omit [NeZero n] in
theorem block_member (y : Site (n*3)) : y ∈ block (homeSite y) := by
  refine Finset.mem_image.mpr ⟨((cells n).symm y).2,Finset.mem_univ _,?_⟩
  simp [homeSite]

def avgFee (s b : ℝ) := 12 * 81 * localFee s b

theorem avgFee_pos (s : ℝ) {b : ℝ} (hb : 0 < b) : 0 < avgFee s b := by
  unfold avgFee localFee
  norm_num
  positivity

theorem average_rows {F : Chart (n*3) → Matrix (Slot n) (Slot (n*3)) ℂ}
    {A : Chart (n*3) → Site (n*3) → ColorM} {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ y, Rows d (color (originSite (homeSite y))) (color (originSite (homeSite y)))
      (fun u => A u y) b)
    (hf : ∀ u i j, F u i j = if i.1 = homeSite j.1 ∧ i.2.1 = j.2.1 then
      (1/9:ℂ) * A u j.1 i.2.2 j.2.2 else 0) :
    Rows d root point F (avgFee d.rate b) ∧
    Rows d point root (fun u => (F u)ᵀ) (avgFee d.rate b) := by
  have hh := average_pair hb ha hf
  have hl := localFee_nonneg d.rate hb
  constructor
  · apply fiber_rows (fun i => block i.1) (fun _ => block_count _) hl
    · exact fun i j _ => (hh i j).1
    intro i j hj u
    rw [hf,if_neg]
    exact fun h => hj (by rw [h.1]; exact block_member _)
  apply Rows.mono _ (mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ) ≤ 12*81) hl)
  apply one_fiber (fun j => homeSite j.1) hl
  · exact fun j i _ => (hh i j).2
  intro j i hi u
  rw [Matrix.transpose_apply,hf,if_neg]
  exact fun h => hi h.1

theorem average_base (d : Window) (U : Config (n*3)) :
    Rows d root point (fun _ => avg (actual U)) (avgFee d.rate 3) ∧
    Rows d point root (fun _ => (avg (actual U))ᵀ) (avgFee d.rate 3) :=
  average_rows (A:=fun _ => branch (actual U)) (by norm_num)
    (fun _ => from_color d _ _ (normal_word _ _)) (fun _ => avg_at _)

theorem average_delta (U : Config (n*3)) (hs : chargeRate d.rate * d.radius ≤ 1/2)
    (hp : cellCost d.rate * d.radius ≤ 1) :
    Rows d root point (fun u => avg (move U u) - avg (actual U))
      (avgFee d.rate (treeCost d.rate)*d.radius) ∧
    Rows d point root (fun u => (avg (move U u))ᵀ - (avg (actual U))ᵀ)
      (avgFee d.rate (treeCost d.rate)*d.radius) := by
  have hh := average_rows (A:=fun u y => branch (move U u) y - branch (actual U) y)
    (F:=fun u => avg (move U u) - avg (actual U))
    (mul_nonneg (treeCost_pos _).le d.radius_pos.le) (fun y => tree_rows U y hs hp)
    (by intro u i j; simp only [Matrix.sub_apply,avg_at,homeSite]; split <;> simp [mul_sub])
  rw [show avgFee d.rate (treeCost d.rate)*d.radius =
      avgFee d.rate (treeCost d.rate*d.radius) by unfold avgFee localFee; ring]
  simpa only [Matrix.transpose_sub] using hh

end XuGap.Su2Construction.Network
end
