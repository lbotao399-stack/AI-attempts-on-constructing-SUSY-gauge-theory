import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A sharp comparison for any prescribed subtraction on P

The ratio limit is finite in the iterated boxes filter. Once the response
has a strict lower margin, a strict lower bound on the compensated
inserted integral is equivalent to a strict floor on the compensated
vacuum. The upper vacuum constant is unchanged in both directions.
-/

noncomputable section
open Filter
open scoped Topology
namespace SectorGap.Prices

variable {J : Type*} {l : Filter J} {Z N w : J → ℝ} {C δ t : ℝ}

def Vacuum (l : Filter J) (Z w : J → ℝ) (C : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in l, a ≤ Real.exp (-(w j)) * Z j ∧ Real.exp (-(w j)) * Z j ≤ C

def Insert (l : Filter J) (Z N w : J → ℝ) (C : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ j in l, 0 < Real.exp (-(w j)) * Z j ∧
    Real.exp (-(w j)) * Z j ≤ C ∧ b ≤ Real.exp (-(w j)) * N j

theorem insert_of_vacuum (hd : 0 < δ) (hm : ∀ᶠ j in l, δ * Z j ≤ N j)
    (v : Vacuum l Z w C) : Insert l Z N w C := by
  obtain ⟨a,ha,h⟩ := v
  refine ⟨δ*a,mul_pos hd ha,?_⟩
  filter_upwards [h,hm] with j hj h₀
  refine ⟨ha.trans_le hj.1,hj.2,(mul_le_mul_of_nonneg_left hj.1 hd.le).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le

theorem vacuum_of_insert (h : Tendsto (fun j => N j / Z j) l (𝓝 t))
    (u : Insert l Z N w C) : Vacuum l Z w C := by
  obtain ⟨b,hb,k⟩ := u
  have ha : t < |t|+1 := (le_abs_self t).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hp : 0 < |t|+1 := by positivity
  refine ⟨b / (|t|+1),div_pos hb hp,?_⟩
  filter_upwards [k,h.eventually (gt_mem_nhds ha)] with j hj r
  have hz : 0 < Z j := pos_of_mul_pos_right hj.1 (Real.exp_pos _).le
  have en : N j ≤ (|t|+1)*Z j := ((div_lt_iff₀ hz).mp r).le
  refine ⟨(div_le_iff₀ hp).mpr (hj.2.2.trans ?_),hj.2.1⟩
  rw [mul_assoc,mul_comm (Z j)]
  exact mul_le_mul_of_nonneg_left en (Real.exp_pos _).le

theorem equivalent (hd : 0 < δ) (hm : ∀ᶠ j in l, δ * Z j ≤ N j)
    (h : Tendsto (fun j => N j / Z j) l (𝓝 t)) :
    Vacuum l Z w C ↔ Insert l Z N w C :=
  ⟨insert_of_vacuum hd hm,vacuum_of_insert h⟩

/-- Raw finite data with a common fixed subtraction give the margin
before either limit, with constant b/C. -/
theorem raw (c : 0 < C) {b : ℝ} (a : 0 < b)
    (d : ∀ᶠ j in l, 0 < Real.exp (-(w j)) * Z j ∧
      Real.exp (-(w j)) * Z j ≤ C ∧ b ≤ Real.exp (-(w j)) * N j) :
    ∀ᶠ j in l, 0 < Z j ∧ (b/C) * Z j ≤ N j := by
  filter_upwards [d] with j hj
  have he := Real.exp_pos (-(w j))
  refine ⟨pos_of_mul_pos_right hj.1 he.le,le_of_mul_le_mul_left ?_ he⟩
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hj.2.1 (div_pos a c).le).trans
    ((div_mul_cancel₀ b c.ne').trans_le hj.2.2)

end SectorGap.Prices

#print axioms SectorGap.Prices.equivalent
#print axioms SectorGap.Prices.raw
