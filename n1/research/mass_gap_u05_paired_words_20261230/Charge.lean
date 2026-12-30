import PairedWords.Within

/-! Use an enlarged majorant b for a factor of size a and change at most (b-a) times the small parameter. Products are noncommutative. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A I : Type} [NormedRing A] {a b c d ε : ℝ} {x y u v : A}

def Charge (ε a b : ℝ) (x y : A) : Prop :=
  a ≤ b ∧ Within a ((b-a)*ε) x y

theorem Charge.relax (h : Charge ε a b x y) (he : 0 ≤ ε) (hc : b ≤ c) :
    Within c (c * ε) x y :=
  h.2.weaken (h.1.trans hc)
    (mul_le_mul_of_nonneg_right ((sub_le_self _ h.2.size).trans hc) he)

theorem Charge.one (h : ‖(1 : A)‖ ≤ 1) (ε : ℝ) :
    Charge ε 1 1 (1 : A) 1 := by
  rw [Charge,sub_self,zero_mul]
  exact ⟨le_rfl,Within.same h⟩

theorem Charge.mul (h : Charge ε a b x y) (k : Charge ε c d u v) (he : 0 ≤ ε) :
    Charge ε (a*c) (b*d) (x*u) (y*v) := by
  refine ⟨mul_le_mul h.1 k.1 k.2.size (h.2.size.trans h.1),
    (norm_mul_le _ _).trans (mul_le_mul h.2.left k.2.left (norm_nonneg _) h.2.size),
    (norm_mul_le _ _).trans (mul_le_mul h.2.right k.2.right (norm_nonneg _) h.2.size),?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub (x*u) (y*u) (y*v)).trans
  rw [← sub_mul,← mul_sub]
  apply (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h.2.bound k.2.left (norm_nonneg _) h.2.radius))
    ((norm_mul_le _ _).trans (mul_le_mul h.2.right k.2.bound (norm_nonneg _) h.2.size))).trans
  have hpos := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr k.1)) he
  linarith

theorem Charge.pow (h : Charge ε a b x y) (he : 0 ≤ ε) (h₁ : ‖(1 : A)‖ ≤ 1) (n : ℕ) :
    Charge ε (a^n) (b^n) (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Charge.one h₁ ε
  | succ n ih => simpa only [pow_succ] using ih.mul h he

theorem Charge.list {f g : I → A} {a b : I → ℝ}
    (h : ∀ i, Charge ε (a i) (b i) (f i) (g i)) (he : 0 ≤ ε) (h₁ : ‖(1 : A)‖ ≤ 1)
    (l : List I) :
    Charge ε (l.map a).prod (l.map b).prod (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => exact Charge.one h₁ ε
  | cons i l ih => exact (h i).mul ih he

#print axioms PairedWords.Charge
#print axioms PairedWords.Charge.relax
#print axioms PairedWords.Charge.one
#print axioms PairedWords.Charge.mul
#print axioms PairedWords.Charge.pow
#print axioms PairedWords.Charge.list

end PairedWords
end
