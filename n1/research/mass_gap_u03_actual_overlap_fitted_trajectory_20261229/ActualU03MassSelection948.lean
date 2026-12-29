import Mathlib

/-! Exact residual Z4 charge of centered occupied excitation words.
No additive gluino mass: both same-type degree-two coordinates are
forbidden by the actual preserved charge selection. -/
noncomputable section
namespace XuGap.ActualU03MassSelection948

def slotCharge (b:Bool):ZMod 4 := if b then 1 else -1
def charge (w:List Bool):ZMod 4 := (w.map slotCharge).sum

theorem charge_append (p q:List Bool):charge (p++q)=charge p+charge q := by
  simp [charge,List.map_append,List.sum_append]

theorem opposite_remove (p q r:List Bool) (s:Bool) :
    charge (p++[s]++q++[!s]++r)=charge (p++q++r) := by
  cases s <;> simp [charge_append,charge,slotCharge] <;> ring

def neutral (a:List Bool→ℂ):Prop:=∀ w,charge w≠0→a w=0

theorem same_type_mass_zero (a:List Bool→ℂ) (h:neutral a) :
    a [true,true]=0 ∧ a [false,false]=0 := by
  exact ⟨h _ (by decide),h _ (by decide)⟩

theorem neutral_linear (a b:List Bool→ℂ) (ha:neutral a) (hb:neutral b) (c d:ℂ) :
    neutral (fun w=>c*a w+d*b w) := by
  intro w h
  simp [ha w h,hb w h]

theorem product_neutral (a b:List Bool→ℂ) (ha:neutral a) (hb:neutral b)
    (p q:List Bool) (h:charge (p++q)≠0) : a p*b q=0 := by
  by_cases hp:charge p=0
  · have hq:charge q≠0:=by intro e; exact h (by rw [charge_append,hp,e,add_zero])
    rw [hb q hq,mul_zero]
  · rw [ha p hp,zero_mul]

theorem contraction_neutral (a:List Bool→ℂ) (ha:neutral a)
    (p q r:List Bool) (s:Bool) (h:charge (p++q++r)≠0) :
    a (p++[s]++q++[!s]++r)=0 := by
  apply ha
  rwa [opposite_remove]

theorem indexed_transfer_neutral {I:Type*} [Fintype I] (a:List Bool→ℂ) (ha:neutral a)
    (f:List Bool→I→List Bool) (C:List Bool→I→ℂ)
    (hcharge:∀ w j,charge (f w j)=charge w) :
    neutral (fun w=>∑ j,C w j*a (f w j)) := by
  intro w h
  apply Finset.sum_eq_zero
  intro j _
  rw [ha (f w j) (by simpa [hcharge] using h),mul_zero]

end XuGap.ActualU03MassSelection948
end
#print axioms XuGap.ActualU03MassSelection948.same_type_mass_zero
#print axioms XuGap.ActualU03MassSelection948.opposite_remove
#print axioms XuGap.ActualU03MassSelection948.neutral_linear
#print axioms XuGap.ActualU03MassSelection948.product_neutral
#print axioms XuGap.ActualU03MassSelection948.contraction_neutral
#print axioms XuGap.ActualU03MassSelection948.indexed_transfer_neutral
