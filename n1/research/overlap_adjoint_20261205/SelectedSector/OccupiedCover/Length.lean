import RetainedPaths.WordCover

/-! Keep the original fine length on every individual long label. The same recorded chains pay unit exponential price and satisfy the length inequality. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualFiniteSU2OverlapU01
variable {Ω Y : Type} {m n k a : ℕ} [NeZero m] {i : Fin n} {α : ℝ}
    {A : Paths Ω α (Fin n) Y} {C : Paths Ω α (Fin n) (Fin n)}
    {U : Ω → Config m} {X : Fin n → Site m} {Z : Y → Site m}

def travel (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))
    (k : ℕ) : label A C k i → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim
    (fun t => (A.get i t.1).length t.2.val)
    (fun t => (C.get i t.1).length t.2.val))

theorem long_count {d r u : ℝ} (hp : 0 < α) (h : 8 ≤ α*r) (hd : 0 ≤ d)
    (p : α*r/8*u + α*d/4 ≤ 2*(α*r/8)+α*d/2) :
    u*r ≤ 2*r+2*d ∧ 1*u + α*d/4 ≤ 2*1+α*d/2 := by
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [p]
  · rcases le_total u 2 with t|t
    · linarith only [t,mul_nonneg hp.le hd]
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr t),p]

theorem cheap [LinearOrder Y] {l : label A C k i} {D : chains m}
    (hp : 0 < α) (h : 8 ≤ α*a) (z : located U X Z a (α*a/8) l D) :
    located U X Z a 1 l D ∧ (D.size:ℝ)*a ≤ 2*a+2*travel A C k l := by
  suffices v : (D.size:ℝ)*a ≤ 2*a+2*travel A C k l ∧
      Real.exp (1*D.size + remainder A C k l) ≤ fee A C k 1 l from
    ⟨⟨z.joined,v.2,z.opened,z.paired,z.target,z.partner⟩,v.1⟩
  have e := z.paid
  rcases l with r|(t|t) <;>
    simp only [travel,remainder,fee,Sum.elim_inl,Sum.elim_inr,Real.exp_le_exp] at e ⊢
  · have b : (D.size:ℝ) ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < α*a/8 by linarith only [h])
      linarith only [e]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) a),Nat.cast_nonneg (α := ℝ) a]
    · linarith only [b]
  · exact long_count hp h ((A.get i t.1).len t.2.val) e
  · exact long_count hp h ((C.get i t.1).len t.2.val) e

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.travel
#print axioms XuGap.OccupiedCover.long_count
#print axioms XuGap.OccupiedCover.cheap
