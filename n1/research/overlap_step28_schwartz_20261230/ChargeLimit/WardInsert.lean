import ChargeLimit.WardLetter

/-! One replaced factor in the original ordered product and
the sign from its strictly later positions. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
open Physical (sign parity)

def suffix (l : Fin k → Paper.Field) (i : Fin k) : ℂ :=
  ∏ j, if i < j then sign (parity (l j)) else 1

def marked (β : ℝ) (α : Fin 4) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (i : Fin k) : Observable N := fun U =>
  (List.ofFn fun j => if j = i then tangent β α Z (x j) (l j) U
    else Finite.mixed Z (x j) U (l j)).prod

lemma tame_list (F : Fin k → Observable N) (h : ∀ i, Tame (F i)) :
    Tame fun U => (List.ofFn fun i => F i U).prod := by
  induction k with
  | zero => simpa using (tame_const (X:=GaugeField (N*2)) (1 : Grassmann N))
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (h 0).mul (ih (fun i => F i.succ) fun i => h _)

theorem marked_tame (β : ℝ) (α : Fin 4) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (i : Fin k) : Tame (marked β α Z l x i) := by
  apply tame_list (fun j U => if j = i then tangent β α Z (x j) (l j) U
    else Finite.mixed Z (x j) U (l j))
  intro j
  by_cases h : j = i
  · simp only [if_pos h]
    exact tangent_tame _ _ _ _ _
  simp only [if_neg h]
  exact (smooth_mixed _ _ _).tame

variable (l' : Fin (k+1) → Paper.Field) (x' : Fin (k+1) → Lattice N)

lemma suffix_zero : suffix l' 0 = wordSign (fun i => l' i.succ) := by
  simp [suffix,Fin.prod_univ_succ,wordSign]

lemma suffix_succ (i : Fin k) : suffix l' i.succ = suffix (fun i => l' i.succ) i := by
  simp [suffix,Fin.prod_univ_succ]

lemma marked_zero (β : ℝ) (α : Fin 4) (Z : MatrixZ) (U : GaugeField (N*2)) :
    marked β α Z l' x' 0 U = tangent β α Z (x' 0) (l' 0) U *
      letters Z (fun i => l' i.succ) (fun i => x' i.succ) U := by
  simp [marked,letters,List.ofFn_succ]

lemma marked_succ (β : ℝ) (α : Fin 4) (Z : MatrixZ) (U : GaugeField (N*2)) (i : Fin k) :
    marked β α Z l' x' i.succ U = Finite.mixed Z (x' 0) U (l' 0) *
      marked β α Z (fun j => l' j.succ) (fun j => x' j.succ) i U := by
  simp [marked,List.ofFn_succ,Ne.symm (Fin.succ_ne_zero i)]

end ChargeLimit.LatticeWard
