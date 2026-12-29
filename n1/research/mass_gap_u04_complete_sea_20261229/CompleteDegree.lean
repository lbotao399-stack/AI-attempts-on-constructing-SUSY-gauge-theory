import XuGap.CenteredAction

/-!
# Homogeneous words in the centered operators

Degree counts centered insertions. Exterior coordinates of a fixed
centered degree generally include lower raw degrees.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {I : Type} [Fintype I]

inductive Degree (C : Matrix I I ℂ) : ℕ → Bra I → Prop
  | unit : Degree C 0 1
  | zero (k : ℕ) : Degree C k 0
  | add {k : ℕ} {a b : Bra I} : Degree C k a → Degree C k b → Degree C k (a+b)
  | scale {k : ℕ} {a : Bra I} (s : ℂ) : Degree C k a → Degree C k (s • a)
  | next {k : ℕ} {a : Bra I} (u : Test I) : Degree C k a → Degree C (k+1) (centered C u a)

variable {C : Matrix I I ℂ} {k : ℕ} {a b : Bra I}

theorem Degree.sub (h : Degree C k a) (g : Degree C k b) : Degree C k (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.scale (-1))

theorem Degree.bottom (h : Degree C k a) (hk : k = 0) (z : Test I) : remove z a = 0 := by
  induction h with
  | unit => exact remove_empty _
  | zero k => exact map_zero _
  | add _ _ ih ig => rw [map_add,ih hk,ig hk,zero_add]
  | scale s _ ih => rw [map_smul,ih hk,smul_zero]
  | next _ _ _ => contradiction

theorem Degree.lower (h : Degree C k a) (z : Test I) : Degree C (k-1) (remove z a) := by
  induction h with
  | unit =>
    rw [remove_empty]
    exact .zero _
  | zero k =>
    rw [map_zero]
    exact .zero _
  | add _ _ ih ig =>
    rw [map_add]
    exact ih.add ig
  | scale s _ ih =>
    rw [map_smul]
    exact ih.scale _
  | @next k a u h ih =>
    rw [remove_centered,Nat.add_sub_cancel]
    apply (h.scale _).sub
    cases k with
    | zero =>
      rw [h.bottom rfl,map_zero]
      exact .zero _
    | succ j => exact ih.next _

theorem Degree.compare (h : Degree C k a) (F G : Bra I →ₗ[ℂ] ℂ) (s t : ℂ)
    (empty : k = 0 → s * F 1 = t * G 1)
    (more : ∀ j, k = j+1 → ∀ u b, Degree C j b →
      s * F (centered C u b) = t * G (centered C u b)) :
    s * F a = t * G a := by
  induction h with
  | unit => exact empty rfl
  | zero k => rw [map_zero,map_zero,mul_zero,mul_zero]
  | add _ _ ih ig =>
    rw [map_add,map_add,mul_add,mul_add,ih empty more,ig empty more]
  | scale r _ ih =>
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm s,
      mul_left_comm t,ih empty more]
  | next u h _ => exact more _ rfl u _ h

#print axioms XuGap.OriginalMeasure.Occupied.Mass.Degree
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Degree.sub
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Degree.bottom
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Degree.lower
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Degree.compare

end XuGap.OriginalMeasure.Occupied.Mass
