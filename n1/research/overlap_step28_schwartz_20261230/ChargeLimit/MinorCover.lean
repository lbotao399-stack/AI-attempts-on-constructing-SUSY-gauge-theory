import ChargeLimit.MinorHadamard

/-! A bound stable under concatenating local insertions in their
original order. The test has a fixed matrix and a price per linear
factor. Price one recovers the uniform contraction estimate. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

structure Tested (A : FieldOp N) (ρ : ℝ) (X : Grassmann N) (r : ℝ) : Prop where
  price : 0 ≤ ρ
  nonneg : 0 ≤ r
  estimate : ∀ v : List (Vector N),
    ‖value A (X * (v.map (field N)).prod)‖ ≤ r * (v.map (fun x => ρ * ‖x‖)).prod

structure Cover (X : Grassmann N) (r : ℝ) (ρ : ℝ := 1) : Prop where
  along : ∀ {A : FieldOp N} {Y : Grassmann N} {s : ℝ}, Tested A ρ Y s → Tested A ρ (Y*X) (s*r)

variable {X Y : Grassmann N} {r s ρ : ℝ} {A : FieldOp N}

lemma one_tested (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) : Tested A 1 1 1 := by
  refine ⟨zero_le_one,zero_le_one,fun v => ?_⟩
  simpa only [one_mul] using products ha h v

lemma Cover.tested (hx : Cover X r) (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) : Tested A 1 X r := by
  simpa only [one_mul] using hx.along (one_tested ha h)

lemma Cover.nonneg (hx : Cover X r) : 0 ≤ r :=
  (hx.tested (A:=0) (by simp) (by simp)).nonneg

theorem Tested.bound (hx : Tested A ρ X r) : ‖value A X‖ ≤ r := by
  simpa only [List.map_nil,List.prod_nil,mul_one] using hx.estimate []

theorem Cover.bound (hx : Cover X r) (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) :
    ‖value A X‖ ≤ r := (hx.tested ha h).bound

lemma Cover.one : Cover (1 : Grassmann N) 1 ρ := by
  constructor
  intro A Y s hy
  simpa only [mul_one] using hy

lemma Cover.priced (x : Vector N) : Cover (field N x) (ρ * ‖x‖) ρ := by
  constructor
  intro A Y s hy
  refine ⟨hy.price,mul_nonneg hy.nonneg (mul_nonneg hy.price (norm_nonneg _)),fun v => ?_⟩
  simpa only [List.map_cons,List.prod_cons,mul_assoc] using hy.estimate (x::v)

lemma Cover.linear (x : Vector N) : Cover (field N x) ‖x‖ := by
  simpa only [one_mul] using Cover.priced (ρ:=1) x

lemma Cover.mul (hx : Cover X r ρ) (hy : Cover Y s ρ) : Cover (X*Y) (r*s) ρ := by
  constructor
  intro A Z d hz
  rw [← mul_assoc,← mul_assoc]
  exact hy.along (hx.along hz)

lemma Cover.mono (hx : Cover X r ρ) (h : r ≤ s) : Cover X s ρ := by
  constructor
  intro A Y d hy
  have hb := mul_le_mul_of_nonneg_left h hy.nonneg
  refine ⟨hy.price,(hx.along hy).nonneg.trans hb,fun v => ((hx.along hy).estimate v).trans ?_⟩
  apply mul_le_mul_of_nonneg_right hb
  apply List.prod_nonneg
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg hy.price (norm_nonneg _)

end ChargeLimit.Minor
