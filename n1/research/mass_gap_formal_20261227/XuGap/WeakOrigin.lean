import XuGap.PointProbe

/-!
# Reading a point from all its compact coefficient tests

The reading is linear even if no linear choice of the witnessing
continuous functions has been made. Equality of the test actions
determines the value at zero.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

def OriginValue (u : SpaceTest → ℂ) (z : ℂ) : Prop :=
  ∃ k : Momentum → ℂ, Continuous k ∧ k 0 = z ∧
    ∀ f : SpaceTest, HasCompactSupport ⇑f → (∫ x, f x * k x) = u f

variable {u v : SpaceTest → ℂ} {a b : ℂ}

theorem OriginValue.eq (h : OriginValue u a) (g : OriginValue v b)
    (e : ∀ f : SpaceTest, HasCompactSupport ⇑f → u f = v f) : a = b := by
  obtain ⟨j,cj,rfl,sj⟩ := h
  obtain ⟨k,ck,rfl,sk⟩ := g
  apply sub_eq_zero.mp
  apply point_by_tests (fun x => j x - k x) (cj.sub ck)
  intro f hf _
  simp_rw [mul_sub]
  rw [integral_sub ((f.continuous.mul cj).integrable_of_hasCompactSupport hf.mul_right)
    ((f.continuous.mul ck).integrable_of_hasCompactSupport hf.mul_right),
    sj f hf,sk f hf,e f hf,sub_self]

theorem OriginValue.plus (h : OriginValue u a) (g : OriginValue v b) :
    OriginValue (fun f => u f + v f) (a+b) := by
  obtain ⟨j,cj,rfl,sj⟩ := h
  obtain ⟨k,ck,rfl,sk⟩ := g
  refine ⟨fun x => j x + k x,cj.add ck,rfl,?_⟩
  intro f hf
  simp_rw [mul_add]
  rw [integral_add ((f.continuous.mul cj).integrable_of_hasCompactSupport hf.mul_right)
    ((f.continuous.mul ck).integrable_of_hasCompactSupport hf.mul_right),sj f hf,sk f hf]

theorem OriginValue.times (h : OriginValue u a) (c : ℂ) :
    OriginValue (fun f => c * u f) (c * a) := by
  obtain ⟨k,ck,rfl,sk⟩ := h
  refine ⟨fun x => c * k x,continuous_const.mul ck,rfl,?_⟩
  intro f hf
  simp_rw [mul_left_comm (f _) c]
  rw [integral_const_mul,sk f hf]

theorem OriginValue.minus (h : OriginValue u a) (g : OriginValue v b) :
    OriginValue (fun f => u f - v f) (a-b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.plus (g.times (-1))

theorem OriginValue.empty : OriginValue (fun _ => 0) 0 := by
  refine ⟨fun _ => 0,continuous_const,rfl,?_⟩
  intro f _
  simp

#print axioms XuGap.OriginValue.eq
#print axioms XuGap.OriginValue.plus
#print axioms XuGap.OriginValue.times
#print axioms XuGap.OriginValue.minus
#print axioms XuGap.OriginValue.empty

end XuGap
