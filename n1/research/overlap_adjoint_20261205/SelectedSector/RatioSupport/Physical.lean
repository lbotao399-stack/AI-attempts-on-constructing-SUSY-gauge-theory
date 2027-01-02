import RatioSupport.Late

/-! The site sum uses the actual positive-link and color multiplicities and the original coarse projection. No volume occurs in the coupling threshold. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open Filter Topology
open OccupiedCover ActualNativeFaceSelectorBall851 Step17Source.Occupied.Marked
open PhysicalWindows (Coordinate cell geometry total total_nn volume)
variable {σ α D c M B T : ℝ}

theorem physical (l : ℕ) [NeZero l] (hσ : 0 < σ) (ha : 0 ≤ α)
    (H : ℕ) (D c M B T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ r : ℕ, (r:ℝ) = R →
      ∀ {m : ℕ} [NeZero m] (o : Index) {I : Type} [Fintype I] [DecidableEq I]
        (loc : I ↪ Coordinate (l*m)) (y : Site m),
        let p := uniform (cell l m o) loc σ R D c M B T
        let f := hit (cell l m o) H r loc y α p
        Summable f ∧ (∑' q, f q) ≤ Real.exp (-(σ/200)*R) := by
  have v := (rate hσ H).1
  filter_upwards [late hσ zero_lt_one (total_nn l (σ/4)) (total_nn l (weight σ H))
    (show 0 ≤ linearCost D c M B T from Real.sqrt_nonneg _)
    (Real.sqrt_nonneg D) (Real.sqrt_nonneg M) (abs_nonneg (M*B)) H (α*tilesPerRead H) α]
    with R price
  intro r hr m _ o I _ _ loc y
  subst R
  obtain ⟨pr,w,s,b⟩ := price
  have rr : 0 < r := by exact_mod_cast ((zero_lt_one : (0:ℝ) < 1).trans_le pr)
  have h := global (cell l m o) loc (σ:=σ) (H:=H)
    (mul_nonneg (show 0 ≤ linearCost D c M B T from Real.sqrt_nonneg _)
      (Real.exp_nonneg (-(σ/100)*r))) (Real.sqrt_nonneg D) (Real.sqrt_nonneg M)
    (mul_nonneg (abs_nonneg (M*B)) (Real.exp_nonneg (-(σ/50)*r)))
    (geometry _ _ _) (total_nn l (σ/4)) (volume o (by positivity : 0 < σ/4))
    (injection o v y loc) ha v.le rr w s
  rw [one_mul] at b
  exact ⟨h.1,h.2.trans b⟩

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.physical
