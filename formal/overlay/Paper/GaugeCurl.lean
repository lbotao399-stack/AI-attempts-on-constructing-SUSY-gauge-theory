import Paper.GaugeDecay

/-! # A field on the links is controlled by its curls, by the links of the tree, and by its averages

This is the inequality behind the mass gap of the gauge field in a fixed background. The gauge field `U` has small curvature. The constant depends
only on the side `b` of the cells. -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- The curvature of the gauge field is at most `ε`. -/
def Small (ε : ℝ) (U : GaugeField N) : Prop := ∀ x i j, ‖(plaquette U x i j).val-1‖ ≤ ε
abbrev Links (N : ℕ+) := Lattice N × Fin 4 → Two
/-- The sum of the four transported changes around a plaquette. -/
def curl (U : GaugeField N) (X : Links N) (x : Lattice N) (i j : Fin 4) : Two :=
  X (x,i)+turn (U (x,i)) (X (x+unitStep i,j))-turn (U (x,i)*U (x+unitStep i,j)*(U (x+unitStep j,i))⁻¹) (X (x+unitStep j,i))-turn (plaquette U x i j) (X (x,j))
def curls (U : GaugeField N) (X : Links N) (x : Lattice N) : ℝ := ∑ i, ∑ j, if i<j then ‖curl U X x i j‖ else 0
def mass (X : Links N) (x : Lattice N) : ℝ := ∑ i, ‖X (x,i)‖
def nearby (X : Links N) (x : Lattice N) : ℝ := mass X x+∑ j, mass X (x+unitStep j)
open Classical in
def tree (b : ℕ) (X : Links N) (x : Lattice N) : ℝ := ∑ i, if TreeLink b x i then ‖X (x,i)‖ else 0
/-- The links in direction `i` that stay inside a cell. -/
def inner (b : ℕ) (X : Links N) (i : Fin 4) (x : Lattice N) : ℝ := if offset b x i+1<b then ‖X (x,i)‖ else 0
open Classical in
def average (b : ℕ) (U : GaugeField N) (X : Links N) (y : Lattice N) (i : Fin 4) : Two :=
  if ∀ j, offset b y j=0 then ((b:ℝ)^4)⁻¹ • ∑ d : Fin 4 → Fin b, ∑ k ∈ Finset.range b,
    turn (frame b U (y+cellPoint d)*line U (y+cellPoint d) i k) (X (y+cellPoint d+k • unitStep i,i)) else 0

/-! ## Elementary bounds -/
section
variable (U : GaugeField N) (X : Links N) (x : Lattice N)
lemma curls_nonneg : 0 ≤ curls U X x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
lemma mass_nonneg : 0 ≤ mass X x := Finset.sum_nonneg fun i _ => norm_nonneg _
lemma nearby_nonneg : 0 ≤ nearby X x := add_nonneg (mass_nonneg X x) (Finset.sum_nonneg fun j _ => mass_nonneg X _)
lemma tree_nonneg (b) : 0 ≤ tree b X x := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
lemma inner_nonneg (b i) : 0 ≤ inner b X i x := by unfold inner; split_ifs <;> positivity
lemma le_curls {i j : Fin 4} (h : i<j) : ‖curl U X x i j‖ ≤ curls U X x := by
  have a : (if i<j then ‖curl U X x i j‖ else 0) ≤ ∑ j, if i<j then ‖curl U X x i j‖ else 0 :=
    Finset.single_le_sum (f:=fun j => if i<j then ‖curl U X x i j‖ else 0) (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j)
  rw [if_pos h] at a
  exact a.trans (Finset.single_le_sum (f:=fun i => ∑ j, if i<j then ‖curl U X x i j‖ else 0)
    (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i))
lemma le_mass (i) : ‖X (x,i)‖ ≤ mass X x := Finset.single_le_sum (f:=fun i => ‖X (x,i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
lemma le_nearby (i) : ‖X (x,i)‖ ≤ nearby X x := (le_mass X x i).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mass_nonneg X _))
lemma le_nearby' (i j) : ‖X (x+unitStep j,i)‖ ≤ nearby X x :=
  (le_mass X _ i).trans ((Finset.single_le_sum (f:=fun j => mass X (x+unitStep j)) (fun j _ => mass_nonneg X _) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left (mass_nonneg X x)))
lemma le_tree {b i} (h : TreeLink b x i) : ‖X (x,i)‖ ≤ tree b X x := by
  classical
  have := Finset.single_le_sum (f:=fun i => if TreeLink b x i then ‖X (x,i)‖ else 0) (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  rw [if_pos h] at this; exact this
lemma ell_nearby : ell (nearby X) ≤ 5*ell (mass X) := by
  refine (ell_add _ _).trans ?_
  have : ell (fun x => ∑ j, mass X (x+unitStep j)) ≤ 4*ell (mass X) := by
    refine (ell_sum _ _).trans (le_of_eq ?_)
    simp only [ell_shift (mass X)]; simp
  change ell (mass X)+_ ≤ _; linarith
end
lemma turn_near (g h : SU2) (Y : Two) : ‖turn g Y-turn h Y‖ ≤ 2*‖g.val-h.val‖*‖Y‖ := by
  have e : turn g Y-turn h Y=(g.val-h.val)*Y*star g.val+h.val*Y*star (g.val-h.val) := by unfold turn; rw [star_sub]; noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a : ‖(g.val-h.val)*Y*star g.val‖ ≤ ‖g.val-h.val‖*‖Y‖ := by
    refine (norm_mul_le _ _).trans ?_; rw [norm_star,su_norm,mul_one]; exact norm_mul_le _ _
  have c : ‖h.val*Y*star (g.val-h.val)‖ ≤ ‖Y‖*‖g.val-h.val‖ := by
    refine (norm_mul_le _ _).trans ?_; rw [norm_star]
    gcongr; refine (norm_mul_le _ _).trans ?_; rw [su_norm,one_mul]
  linarith
section
variable {ε : ℝ} {U : GaugeField N} (h : Small ε U) (X : Links N)
include h
lemma turn_small (x i j) (Y : Two) : ‖turn (plaquette U x i j) Y-Y‖ ≤ 2*ε*‖Y‖ := by
  have := turn_near (plaquette U x i j) 1 Y
  rw [turn_one] at this
  exact this.trans (by gcongr; exact h x i j)
/-- Two parallel links differ, after transport, by the curl and by the two links that connect them. -/
lemma parallel {i j : Fin 4} (n : i ≠ j) (x : Lattice N) : ‖turn (U (x,j)) (X (x+unitStep j,i))-X (x,i)‖ ≤
    curls U X x+2*ε*nearby X x+‖X (x+unitStep i,j)‖+‖X (x,j)‖ := by
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h x i j)
  rcases lt_or_gt_of_ne n with l | l
  · have p : turn (U (x,i)*U (x+unitStep i,j)*(U (x+unitStep j,i))⁻¹) (X (x+unitStep j,i))=turn (plaquette U x i j) (turn (U (x,j)) (X (x+unitStep j,i))) := by
      rw [← turn_mul]; congr 1; unfold plaquette; group
    have e : turn (U (x,j)) (X (x+unitStep j,i))-X (x,i)=-curl U X x i j+turn (U (x,i)) (X (x+unitStep i,j))-turn (plaquette U x i j) (X (x,j))-
        (turn (plaquette U x i j) (turn (U (x,j)) (X (x+unitStep j,i)))-turn (U (x,j)) (X (x+unitStep j,i))) := by
      unfold curl; rw [p]; abel
    have t := turn_small h x i j (turn (U (x,j)) (X (x+unitStep j,i)))
    rw [turn_norm] at t
    have m := mul_le_mul_of_nonneg_left (le_nearby' X x i j) (by positivity : 0 ≤ 2*ε)
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have u := norm_sub_le (-curl U X x i j+turn (U (x,i)) (X (x+unitStep i,j))) (turn (plaquette U x i j) (X (x,j)))
    have v := norm_add_le (-curl U X x i j) (turn (U (x,i)) (X (x+unitStep i,j)))
    rw [norm_neg] at v; rw [turn_norm] at u v
    linarith [le_curls U X x l]
  · have e : turn (U (x,j)) (X (x+unitStep j,i))-X (x,i)=curl U X x j i-X (x,j)+turn (U (x,j)*U (x+unitStep j,i)*(U (x+unitStep i,j))⁻¹) (X (x+unitStep i,j))+
        (turn (plaquette U x j i) (X (x,i))-X (x,i)) := by
      unfold curl; abel
    have t := turn_small h x j i (X (x,i))
    have m := mul_le_mul_of_nonneg_left (le_nearby X x i) (by positivity : 0 ≤ 2*ε)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have u := norm_add_le (curl U X x j i-X (x,j)) (turn (U (x,j)*U (x+unitStep j,i)*(U (x+unitStep i,j))⁻¹) (X (x+unitStep i,j)))
    have v := norm_sub_le (curl U X x j i) (X (x,j))
    rw [turn_norm] at u
    linarith [le_curls U X x l]
omit X in
/-- Transport along a line and one step to the side: the order matters little. -/
lemma line_step (i j : Fin 4) (x : Lattice N) : ∀ k : ℕ, ‖(U (x,j)*line U (x+unitStep j) i k).val-(line U x i k*U (x+k • unitStep i,j)).val‖ ≤ k*ε
  | 0 => by simp [line]
  | k+1 => by
    have ih := line_step i j x k
    set w := x+k • unitStep i with hw
    have a : x+unitStep j+k • unitStep i=w+unitStep j := by rw [hw]; abel
    have c : x+(k+1) • unitStep i=w+unitStep i := by rw [hw,succ_nsmul]; abel
    rw [line,line,a,c,← hw]
    have p : U (w,i)*U (w+unitStep i,j)=plaquette U w i j*(U (w,j)*U (w+unitStep j,i)) := by unfold plaquette; group
    have q : (U (x,j)*(line U (x+unitStep j) i k*U (w+unitStep j,i))).val-(line U x i k*U (w,i)*U (w+unitStep i,j)).val=
        ((U (x,j)*line U (x+unitStep j) i k).val-(line U x i k*U (w,j)).val)*(U (w+unitStep j,i)).val-
        (line U x i k).val*((plaquette U w i j).val-1)*(U (w,j)*U (w+unitStep j,i)).val := by
      have p' : (U (w,i)).val*(U (w+unitStep i,j)).val=(plaquette U w i j).val*((U (w,j)).val*(U (w+unitStep j,i)).val) := congrArg Subtype.val p
      change (U (x,j)).val*((line U (x+unitStep j) i k).val*(U (w+unitStep j,i)).val)-(line U x i k).val*(U (w,i)).val*(U (w+unitStep i,j)).val=
        ((U (x,j)).val*(line U (x+unitStep j) i k).val-(line U x i k).val*(U (w,j)).val)*(U (w+unitStep j,i)).val-
        (line U x i k).val*((plaquette U w i j).val-1)*((U (w,j)).val*(U (w+unitStep j,i)).val)
      rw [mul_assoc (line U x i k).val,p']; noncomm_ring
    rw [q]
    refine (norm_sub_le _ _).trans ?_
    have m1 : ‖((U (x,j)*line U (x+unitStep j) i k).val-(line U x i k*U (w,j)).val)*(U (w+unitStep j,i)).val‖ ≤ k*ε := by
      refine (norm_mul_le _ _).trans ?_; rw [su_norm,mul_one]; exact ih
    have m2 : ‖(line U x i k).val*((plaquette U w i j).val-1)*(U (w,j)*U (w+unitStep j,i)).val‖ ≤ ε := by
      refine (norm_mul_le _ _).trans ?_; rw [su_norm,mul_one]
      refine (norm_mul_le _ _).trans ?_; rw [su_norm,one_mul]; exact h w i j
    refine (add_le_add m1 m2).trans (le_of_eq ?_); push_cast; ring
end
end
end Paper
