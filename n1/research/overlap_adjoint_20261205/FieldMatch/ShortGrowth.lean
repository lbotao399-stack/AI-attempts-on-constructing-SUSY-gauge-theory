import ShortWindow

/-! # Uniform polynomial prices on the tail of both short-distance site smears -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose Continuum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {w : Momentum} {r : ℝ}

theorem short_site_growth (q : Charges g P.grade) (A : Point s) (hr : 0 < r) (hu : r ≤ 1)
    (j : ℕ) (x : Spacetime) :
    cutGrowth (sector s hr)
      ((↑(r^A.order) : ℂ) • siteRead g q.positive A j x) A.cost A.order := by
  refine ⟨A.nonneg,fun e he => ?_⟩
  rw [cut_units s hr he,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hr.le _)]
  apply (mul_le_mul_of_nonneg_left
    ((site_single_bound g q.positive A (div_pos he hr) x j).trans (A.bound (div_pos he hr)))
    (pow_nonneg hr.le _)).trans
  rw [mul_left_comm,← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ hr.ne']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg hr.le he.le) (by linarith) _) A.nonneg

def shortIndex := {k : ℝ × ℕ // k.1 ∈ Ioc (0:ℝ) 1 ∧ innerTime.rOut / 2^k.2 ≤ k.1/16}

theorem short_growth (loc : P.Local g q.positive hookTests) (hw : w 0 = 0)
    (hu : ‖w‖ = 1) (a b : Λ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r : ℝ, ∀ hr : r ∈ Ioc (0:ℝ) 1,
      ∀ᶠ j in atTop, cutGrowth (sector s hr.1)
        ((↑(r ^ ((P.point a).order + (P.point b).order)) : ℂ) •
           orderedWord g q.positive P a b w r j) C n := by
  let l := fun i : Bool => if i then b else a
  let z := fun r : ℝ => fun i : Bool => (↑(r^(P.point (l i)).order) : ℂ)
  let A := fun k : shortIndex => fun i : Bool => z k.val.1 i •
    siteRead g q.positive (P.point (l i)) k.val.2 (sitePosition w k.val.1 i)
  let M := max (P.point a).cost (P.point b).cost
  let d := max (P.point a).order (P.point b).order
  have growth (k : shortIndex) (i : Bool) :
      cutGrowth (sector s k.property.1.1) (A k i) M d := by
    cases i
    · exact enlarge_growth (short_site_growth (P := P) q (P.point a) k.property.1.1
        k.property.1.2 k.val.2 (sitePosition w k.val.1 false)) (le_max_left _ _) (le_max_left _ _)
    · exact enlarge_growth (short_site_growth (P := P) q (P.point b) k.property.1.1
        k.property.1.2 k.val.2 (sitePosition w k.val.1 true)) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨N,C,hC⟩ := products (fun k : shortIndex => sector s k.property.1.1)
    (fun k => motion m k.property.1.1) (fun k => generators g k.property.1.1)
    (fun k => positive k.property.1.1 q.positive)
    (p := fun _ i => P.parity (l i)) ((P.point a).nonneg.trans (le_max_left _ _)) growth
    (fun k => short_window (q:=q) loc hw hu k.property.1.1 l (z k.val.1) k.property.2)
  obtain ⟨j,hj⟩ := (short_tail zero_lt_one).exists
  refine ⟨N,C,(hC ⟨(1,j),⟨zero_lt_one,le_rfl⟩,hj⟩).1,fun r hr => ?_⟩
  filter_upwards [short_tail hr.1] with j hj
  have h := hC ⟨(r,j),hr,hj⟩
  simpa only [A,l,z,Bool.false_eq_true,if_false,if_true,orderedWord,pow_add,
    smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_mul,
    mul_comm (↑(r^(P.point b).order) : ℂ) (↑(r^(P.point a).order) : ℂ)] using h

#print axioms XuGap.EnergyUnits.short_site_growth
#print axioms XuGap.EnergyUnits.short_growth

end EnergyUnits
end XuGap
