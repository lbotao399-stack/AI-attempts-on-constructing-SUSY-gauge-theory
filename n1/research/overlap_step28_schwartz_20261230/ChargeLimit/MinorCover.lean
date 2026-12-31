import ChargeLimit.MinorHadamard

/-! A bound stable under concatenating local insertions in their
original order. It is tested on all remaining linear factors. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

structure Tested (X : Grassmann N) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  estimate : ∀ {A : FieldOp N}, Aᵀ = -A → ‖A‖ ≤ 1 → ∀ v : List (Vector N),
    ‖value A (X * (v.map (field N)).prod)‖ ≤ r * (v.map (fun x => ‖x‖)).prod

structure Cover (X : Grassmann N) (r : ℝ) : Prop where
  along : ∀ {Y : Grassmann N} {s : ℝ}, Tested Y s → Tested (Y * X) (s*r)

variable {X Y : Grassmann N} {r s : ℝ}

lemma one_tested (N : ℕ+) : Tested (1 : Grassmann N) 1 := by
  refine ⟨zero_le_one,fun ha h v => ?_⟩
  rw [one_mul,one_mul]
  exact products ha h _

lemma Cover.tested (hx : Cover X r) : Tested X r := by
  simpa only [one_mul] using hx.along (one_tested N)

lemma Cover.nonneg (hx : Cover X r) : 0 ≤ r := hx.tested.nonneg

theorem Cover.bound (hx : Cover X r) {A : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) :
    ‖value A X‖ ≤ r := by
  simpa only [List.map_nil,List.prod_nil,mul_one] using hx.tested.estimate ha h []

lemma Cover.one : Cover (1 : Grassmann N) 1 := by
  constructor
  intro Y s hy
  simpa only [mul_one] using hy

lemma Cover.linear (x : Vector N) : Cover (field N x) ‖x‖ := by
  constructor
  intro Y s hy
  refine ⟨mul_nonneg hy.nonneg (norm_nonneg _),fun ha h v => ?_⟩
  simpa only [List.map_cons,List.prod_cons,mul_assoc] using hy.estimate ha h (x::v)

lemma Cover.mul (hx : Cover X r) (hy : Cover Y s) : Cover (X*Y) (r*s) := by
  constructor
  intro Z d hz
  rw [← mul_assoc,← mul_assoc]
  exact hy.along (hx.along hz)

lemma Cover.mono (hx : Cover X r) (h : r ≤ s) : Cover X s := by
  constructor
  intro Y d hy
  have hb := mul_le_mul_of_nonneg_left h hy.nonneg
  refine ⟨(hx.along hy).nonneg.trans hb,fun ha ht v => ((hx.along hy).estimate ha ht v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb (List.prod_nonneg (by simp))

end ChargeLimit.Minor
