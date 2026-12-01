import Lean

/-! Denominator-free affine exactness of a finite moment-matched tail stencil. -/

namespace WardFirstMoments

abbrev Offset (d : Nat) := Fin d → Int
abbrev Kernel (d : Nat) := List (Int × Offset d)

def eval {d : Nat} (xs : Kernel d) (f : Offset d → Int) : Int :=
  (xs.map fun x => x.1 * f x.2).sum

def axis {d : Nat} (r : Int) (j : Fin d) : Offset d :=
  fun i => if i = j then r else 0

def affine {d : Nat} (js : List (Fin d)) (b : Int) (s : Offset d)
    (n : Offset d) : Int :=
  b + (js.map fun j => s j * n j).sum

def moment {d : Nat} (xs : Kernel d) (j : Fin d) : Int :=
  eval xs (fun n => n j)

def stencil {d : Nat} (js : List (Fin d)) (r : Int) (xs : Kernel d) : Kernel d :=
  ((2*r) * eval xs (fun _ => 1), fun _ => 0) ::
    js.flatMap (fun j => [(moment xs j, axis r j), (-moment xs j, axis (-r) j)])

private theorem eval_append {d : Nat} (xs ys : Kernel d) (f : Offset d → Int) :
    eval (xs ++ ys) f = eval xs f + eval ys f := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih =>
    simp only [eval, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem eval_add {d : Nat} (xs : Kernel d) (f g : Offset d → Int) :
    eval xs (fun n => f n + g n) = eval xs f + eval xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [eval, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    omega

private theorem eval_smul {d : Nat} (xs : Kernel d) (c : Int) (f : Offset d → Int) :
    eval xs (fun n => c * f n) = c * eval xs f := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih =>
    simp only [eval, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]
    ac_rfl

private theorem eval_sum {d : Nat} (xs : Kernel d) (js : List (Fin d))
    (f : Fin d → Offset d → Int) :
    eval xs (fun n => (js.map fun j => f j n).sum)
      = (js.map fun j => eval xs (f j)).sum := by
  induction js with
  | nil =>
    have h := eval_smul xs 0 (fun _ => 1)
    simpa only [Int.zero_mul, List.map_nil, List.sum_nil] using h
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [eval_add, ih]

private theorem eval_affine {d : Nat} (xs : Kernel d) (js : List (Fin d))
    (b : Int) (s : Offset d) :
    eval xs (affine js b s) =
      b * eval xs (fun _ => 1) + (js.map fun j => s j * moment xs j).sum := by
  unfold affine
  rw [eval_add, eval_sum]
  congr 1
  · simpa only [Int.mul_one] using eval_smul xs b (fun _ => 1)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact eval_smul xs (s j) (fun n => n j)

private theorem dipole_zero {d : Nat} (js : List (Fin d)) (r : Int) (xs : Kernel d) :
    eval (js.flatMap (fun j => [(moment xs j, axis r j), (-moment xs j, axis (-r) j)]))
      (fun _ => 1) = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons, eval_append, ih]
    simp [eval, Int.add_right_neg]

theorem stencil_mass {d : Nat} (js : List (Fin d)) (r : Int) (xs : Kernel d) :
    eval (stencil js r xs) (fun _ => 1) = (2*r) * eval xs (fun _ => 1) := by
  change ((2*r) * eval xs (fun _ => 1)) * 1 +
    eval (js.flatMap (fun j => [(moment xs j, axis r j), (-moment xs j, axis (-r) j)]))
      (fun _ => 1) = _
  rw [dipole_zero, Int.add_zero, Int.mul_one]

private theorem dipole_coord {d : Nat} (js : List (Fin d)) (r : Int) (xs : Kernel d)
    (i : Fin d) (h : js.Nodup) :
    eval (js.flatMap (fun j => [(moment xs j, axis r j), (-moment xs j, axis (-r) j)]))
      (fun n => n i) = if i ∈ js then (2*r) * moment xs i else 0 := by
  induction js with
  | nil => simp [eval]
  | cons j js ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    simp only [List.flatMap_cons, eval_append, ih ht]
    by_cases hij : i = j
    · subst i
      simp [eval, axis, hn]
      rw [show (2*r) * moment xs j = r * moment xs j + r * moment xs j by
        rw [show (2 : Int) = 1+1 by decide, Int.add_mul, Int.one_mul, Int.add_mul]]
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm (moment xs j) r]
    · simp [eval, axis, hij]

theorem stencil_moment {d : Nat} (js : List (Fin d)) (r : Int) (xs : Kernel d)
    (i : Fin d) (h : js.Nodup) (hi : i ∈ js) :
    moment (stencil js r xs) i = (2*r) * moment xs i := by
  change ((2*r) * eval xs (fun _ => 1)) * 0 +
    eval (js.flatMap (fun j => [(moment xs j, axis r j), (-moment xs j, axis (-r) j)]))
      (fun n => n i) = _
  rw [dipole_coord js r xs i h, if_pos hi, Int.mul_zero, Int.zero_add]

theorem stencil_affine {d : Nat} (js : List (Fin d)) (r : Int) (xs : Kernel d)
    (b : Int) (s : Offset d) (h : js.Nodup) :
    eval (stencil js r xs) (affine js b s) = (2*r) * eval xs (affine js b s) := by
  rw [eval_affine, eval_affine, stencil_mass, Int.mul_add]
  congr 1
  · ac_rfl
  · have hm : (js.map fun j => s j * moment (stencil js r xs) j).sum =
        (js.map fun j => (2*r) * (s j * moment xs j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      rw [stencil_moment js r xs j h hj]
      ac_rfl
    rw [hm]
    clear h hm
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

/-- Replacing the tail leaves every tested affine output unchanged after scaling. -/
theorem corrected_affine {d : Nat} (js : List (Fin d)) (r : Int) (keep tail : Kernel d)
    (b : Int) (s : Offset d) (h : js.Nodup) :
    (2*r) * eval keep (affine js b s) + eval (stencil js r tail) (affine js b s)
      = (2*r) * eval (keep ++ tail) (affine js b s) := by
  rw [stencil_affine js r tail b s h, eval_append, Int.mul_add]

theorem stencil_support {d : Nat} (js : List (Fin d)) (r : Int)
    (xs : Kernel d) (x : Int × Offset d) (hx : x ∈ stencil js r xs) (i : Fin d) :
    (x.2 i).natAbs ≤ r.natAbs := by
  rcases List.mem_cons.mp hx with h0 | ht
  · subst x
    exact Nat.zero_le _
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h <;> subst x <;>
      by_cases hij : i = j <;> simp [axis, hij]

private def fixture : Kernel 2 := [(3, fun i => if i = 0 then 5 else -7)]
example : eval (stencil [0,1] 2 fixture) (fun n => n 0) = 60 := by decide
example : eval (stencil [0,1] 2 fixture) (fun n => n 1) = -84 := by decide

#print axioms stencil_mass
#print axioms stencil_moment
#print axioms corrected_affine
#print axioms stencil_support

end WardFirstMoments
