import Lean

/-!
# Finite reweighting certificate

Weighted arrays use nonnegative integer weights and nonnegative integer endpoints.
Positive rational inputs reduce to these algebraic inequalities by clearing
denominators. The measure-theoretic argument is separate.
-/

namespace WindingReweighting

abbrev Sample := Int × Int

private theorem square_nonnegative (t : Int) : 0 ≤ t*t := by
  by_cases ht : 0 ≤ t
  · exact Int.mul_nonneg ht ht
  · have hn : 0 ≤ -t := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg hn hn


def mass (xs : List Sample) : Int := (xs.map Prod.fst).sum

def first (xs : List Sample) : Int := (xs.map fun (w, x) => w * x).sum

def second (xs : List Sample) : Int := (xs.map fun (w, x) => w * (x*x)).sum

def chord (u v W M S : Int) : Int := (u+v)*M - S - u*v*W

private theorem chord_step (u v W M S w x : Int) :
    chord u v (w+W) (w*x+M) (w*(x*x)+S)
      = chord u v W M S + w*((x-u)*(v-x)) := by
  simp only [chord, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
    Int.neg_mul, Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  simp only [← Int.mul_assoc]
  omega

theorem nonnegative_chord (u v : Int) (xs : List Sample)
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ u ≤ a.2 ∧ a.2 ≤ v) :
    0 ≤ chord u v (mass xs) (first xs) (second xs) := by
  induction xs with
  | nil => simp [mass, first, second, chord]
  | cons a xs ih =>
    obtain ⟨w,x⟩ := a
    obtain ⟨hw,hux,hxv⟩ := h (w,x) (List.mem_cons_self)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hp : 0 ≤ w*((x-u)*(v-x)) :=
      Int.mul_nonneg hw (Int.mul_nonneg (Int.sub_nonneg_of_le hux) (Int.sub_nonneg_of_le hxv))
    change 0 ≤ chord u v (w+mass xs) (w*x+first xs) (w*(x*x)+second xs)
    rw [chord_step]
    exact Int.add_nonneg ht hp

theorem gap_identity (u v W M S : Int) :
    (v-u)*(v-u)*(M*M) - 4*u*v*(W*S-M*M)
      = ((u+v)*M-2*u*v*W)*((u+v)*M-2*u*v*W) + 4*u*v*W*chord u v W M S := by
  simp only [chord, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
    Int.neg_mul, Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  simp only [show (2 : Int)*2 = 4 by decide, ← Int.mul_assoc]
  omega

private theorem mass_nonnegative (xs : List Sample)
    (h : ∀ a ∈ xs, 0 ≤ a.1) : 0 ≤ mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    change 0 ≤ a.1 + mass xs
    exact Int.add_nonneg (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem finite_bound (u v : Int) (xs : List Sample) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ u ≤ a.2 ∧ a.2 ≤ v) :
    4*u*v*(mass xs * second xs - first xs * first xs)
      ≤ (v-u)*(v-u)*(first xs * first xs) := by
  apply Int.le_of_sub_nonneg
  rw [gap_identity]
  exact Int.add_nonneg (square_nonnegative _) (Int.mul_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hv)
      (mass_nonnegative xs (fun a ha => (h a ha).1)))
    (nonnegative_chord u v xs h))

/-- Four units of mass on 1 and one on 4 attain equality. -/
theorem two_point_sharp :
    let xs : List Sample := [(4,1),(1,4)]
    4*1*4*(mass xs * second xs - first xs * first xs)
      = (4-1)*(4-1)*(first xs * first xs) := by decide

#print axioms nonnegative_chord
#print axioms gap_identity
#print axioms finite_bound
#print axioms two_point_sharp

end WindingReweighting
