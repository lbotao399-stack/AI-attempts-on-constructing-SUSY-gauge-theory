import ChargeLimit.SectorPhase

/-! Integer axial charge of each uncontracted letter, with both
chiralities and every strength label in the article convention. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

def charge : Paper.Field → ℤ
  | .bilinear u => if u then 2 else -2
  | .strength _ _ α => if α.val < 2 then 1 else -1

lemma charge_abs (l : Paper.Field) : |charge l| ≤ 2 := by
  cases l <;> rw [charge] <;> split <;> norm_num

lemma spin_sum (u : Bool) (x : Lattice N) (α β : Fin 4) (a : Fin 3)
    (h : Finite.coefficient u α β ≠ 0) :
    chirality (x,α,a) + chirality (x,β,a) = charge (.bilinear u) := by
  fin_cases α <;> fin_cases β <;> cases u <;>
    simp [Finite.coefficient,chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.one_apply,chirality,charge] at h ⊢

lemma spin (t : ℝ) (p : Component N) :
    Paper.subst (siteRotation t) (gluino p) = phase t (chirality p) • gluino p := by
  rw [diagonal_spin]
  exact subst_diagonal _ p

theorem letter (t : ℝ) (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    Paper.subst (siteRotation t) (bare x U l) = phase t (charge l) • bare x U l := by
  cases l with
  | bilinear u =>
    simp only [bare,map_sum,map_smul,map_mul,spin,smul_mul_smul_comm,Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun a _ => ?_
    by_cases h : Finite.coefficient u α β = 0
    · rw [h,zero_smul,zero_smul,smul_zero]
    rw [← phase_add,← Int.cast_add,spin_sum u x α β a h,smul_comm]
  | strength i j α =>
    simp only [bare,latticeField,map_sum,map_smul,spin,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

end ChargeLimit.Sector
