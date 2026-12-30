import Std

/- Independent supplier for #1655. No Mathlib import. The integration notes
   give the actual arguments on the f16318c1 port and their source ranges. -/
set_option autoImplicit false
namespace Port1655

abbrev Label := Fin 2
abbrev Axis := Fin 4
abbrev Color := Fin 1 × Fin 3
abbrev Hat := Axis → Label

/- In the orthonormal symmetric square, each entry is a sum of products
   of two matrix entries times fixed scalars. The center sign disappears
   before any path, spin sign or functional is applied. -/
def products {K : Type} [Mul K] (A : Label → Label → K) :=
  fun (i j k l : Label) => A i j * A k l

theorem products_sign {K : Type} [Mul K] [Neg K]
    (cancel : ∀ x y : K, (-x) * (-y) = x * y) (A : Label → Label → K) :
    products (fun i j => -A i j) = products A := by
  funext i j k l
  exact cancel _ _

theorem symSquare_client {K V L R : Type} [Mul K] [Neg K]
    (cancel : ∀ x y : K, (-x) * (-y) = x * y)
    (read : (Label → Label → Label → Label → K) → V)
    (links : L → Label → Label → K) (signs : L → Bool) (f : (L → V) → R) :
    f (fun e => read (products (if signs e then (fun i j => -links e i j) else links e))) =
      f (fun e => read (products (links e))) := by
  apply congrArg f
  funext e
  cases signs e
  · rfl
  · exact congrArg read (products_sign cancel _)

/- Normalized diagonal SU(2) holonomy diag(i^h,i^(-h)), h read mod 4.
   Shifting by a center element adds 2 to h. Each component of h is
   the full loop, not a per-link angle. Color order is ++, +-, --. -/
def weight (i : Color) : Int := 2 - 2 * (i.2.val : Int)
def phase (i : Color) (h : Int) := (weight i * h) % 4
def shifted (h : Axis → Int) (u : Hat) (a : Axis) := h a + 2 * (u a).val
def signedPhase (i : Color) (h : Int) := (phase i h + 2) % 4

theorem phase_fixed (i : Color) (x t : Int) :
    phase i (x + 2*t) = phase i x := by
  have e : weight i = 2 ∨ weight i = 0 ∨ weight i = -2 := by
    unfold weight
    omega
  unfold phase
  rcases e with e | e | e <;> rw [e] <;> omega

theorem no_injection (i : Color) :
    ¬ (∀ x y : Label, phase i (2 * x.val) = phase i (2 * y.val) → x = y) := by
  intro inj
  have e : phase i (2 * ((0 : Label).val : Int)) = phase i (2 * ((1 : Label).val : Int)) := by
    simpa using (phase_fixed i 0 1).symm
  exact (by decide : (0 : Label) ≠ 1) (inj 0 1 e)

def Margin {R : Type} [LE R] (dist : Int → R) (r : R) (h : Axis → Int) :=
  ∀ i : Color, ∃ a : Axis, r ≤ dist (signedPhase i (h a))

/- 'dist j' can be read as ‖exp(π i j / 2) - 1‖. No property except at
   zero is required. The all-four AP signs are already included. -/
theorem no_clearing {R : Type} [LE R] (dist : Int → R) (r : R)
    (pos : ¬ r ≤ dist 0) :
    ¬ (∀ h : Axis → Int, ∃ u : Hat, Margin dist r (shifted h u)) := by
  intro clear
  obtain ⟨u,hu⟩ := clear (fun _ => 1)
  obtain ⟨a,ha⟩ := hu (0,0)
  unfold signedPhase shifted at ha
  rw [phase_fixed] at ha
  exact pos ha

/- A pointwise replacement for the comparison-bias argument. 'Rows'
   and 'Call' keep the off-band freedom of the original inputs. -/
section
variable {I S V X : Type}
def matchRows (rows : I → Prop) (bright : I → Bool) (A B : S) (C : I → S) :=
  ∀ i, rows i → C i = if bright i then A else B

theorem same_rows {rows : I → Prop} {bright : I → Bool} {A : S}
    {B : Label → S} {C : I → S} (fixed : ∀ z, B z = A) (z : Label)
    (h : matchRows rows bright A (B z) C) :
    matchRows rows bright A A C := by
  rw [fixed z] at h
  exact h

theorem neutral_cost {rows : I → Prop} {bright : I → Bool} {A : S}
    {B : Label → S} (fixed : ∀ z, B z = A) (z : Label)
    (C : I → S) (h : matchRows rows bright A (B z) C)
    (off : (I → S) → V) (v0 : V)
    (vac : ∀ D, matchRows rows bright A A D → off D = v0)
    (cost : V → X) : cost (off C) = cost v0 :=
  congrArg cost (vac C (same_rows fixed z h))

/- Abstracts exactly the final existential of ScopeP.claim, after the
   geometry and Portrait hypotheses have been furnished. 'lift y' is
   the constant site on the original torus. -/
theorem no_strict_window {T R : Type} [LE R] (time : I → T) (lift : T → I)
    (right : ∀ t, time (lift t) = t) (window : T → Prop)
    (bias : I → R) (zero negPay : R) (strict : ¬ zero ≤ negPay)
    (neutral : ∀ x, bias x = zero) :
    ¬ (∃ y, window y ∧ ∀ x, time x = y → bias x ≤ negPay) := by
  rintro ⟨y,_,h⟩
  have b := h (lift y) (right y)
  rw [neutral] at b
  exact strict b
end

/- Counting variables in BPress.House.Bank. Keep the actual flag and
   label, including their correlations at different sites. -/
abbrev Bank (P : Type) := P → Bool × Label
def uniform {P : Type} (z : Label) : Bank P := fun _ => (false,z)
def toggle (z u : Label) : Label := if z = u then 0 else 1
def flip {P : Type} (z : Label) (b : Bank P) : Bank P :=
  fun p => ((b p).1, toggle z (b p).2)
def Residual {P : Type} (p : P) := { b : Bank P // (b p).2 = 0 }
def split {P : Type} (p : P) (b : Bank P) : Label × Residual p :=
  ((b p).2, ⟨flip (b p).2 b, by simp [flip,toggle]⟩)
def join {P : Type} {p : P} (x : Label × Residual p) : Bank P := flip x.1 x.2.val

theorem reassemble {P : Type} (p : P) (b : Bank P) : join (split p b) = b := by
  have h : ∀ z t : Label, toggle z (toggle z t) = t := by decide
  funext i
  simp [join, split, flip, h]

theorem recover {P : Type} (p : P) (x : Label × Residual p) : split p (join x) = x := by
  have e : ∀ z : Label, toggle z 0 = z := by decide
  have d : (join x p).2 = x.1 := by simp [join,flip,x.2.property,e]
  apply Prod.ext
  · exact d
  · apply Subtype.ext
    change flip (join x p).2 (join x) = x.2.val
    rw [d]
    have h : ∀ z t : Label, toggle z (toggle z t) = t := by decide
    funext i
    simp [join, flip, h]

theorem uniform_iff {P : Type} (p : P) (b : Bank P) :
    (∃ z : Label, b = uniform z) ↔ (split p b).2.val = uniform 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    funext i
    simp [split, uniform, flip, toggle]
  · intro h
    refine ⟨(split p b).1, ?_⟩
    have e : ∀ z : Label, toggle z 0 = z := by decide
    calc
      b = join (split p b) := (reassemble p b).symm
      _ = uniform (split p b).1 := by rw [join,h]; funext i; simp [flip,uniform,e]

theorem tags_distinct {P : Type} (p : P) :
    (uniform (P := P) 0) ≠ uniform 1 := by
  intro e
  exact (by decide : (0 : Label) ≠ 1) (congrArg (fun b => (b p).2) e)

/- Applied after the elementary cardinality-of-function-space rule. -/
theorem bankC_obstruction (L : Nat) (positive : 0 < L) :
    (2 * 2 : Nat)^(L^3) < 10^(L^3) :=
  Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt (Nat.pow_pos positive))

/- Evaluate an arbitrary coefficient on a label fiber. Zero means a
   tagged input is outside the selected piece, never division by mass. -/
def takeIf {V : Type} [Zero V] (p : Bool) (v : V) : V := if p then v else 0

theorem regroup {V : Type} [Zero V] [Add V] (l : ∀ v : V, 0 + v = v)
    (r : ∀ v : V, v + 0 = v) (fresh : Bool) (f : Label → V) :
    (takeIf fresh (f 0) + (takeIf (!fresh) (f 0) + f 1)) =
      (takeIf fresh (f 0 + f 1) + takeIf (!fresh) (f 0 + f 1)) := by
  cases fresh <;> simp [takeIf,l,r]

/- Cross-multiplied prices for a rational tube probability good / total.
   BProof counts both tags, BPress counts only the nonzero tag.
   Regrouping both pure tags moves the residual price below either one. -/
theorem price_bounds (good total : Nat) (alive : 0 < good)
    (half : total ≤ 2*good) (prob : good ≤ total) :
    (good ≤ 2*total-good ∧ 2*total-good ≤ 3*good) ∧
    (good ≤ total ∧ total ≤ 2*good) ∧
    (2*total-2*good = 2*(total-good)) ∧
    (2*total-good) - total = total-good ∧ 0 < 2*good := by
  omega

theorem no_discount (good total target den : Nat) (alive : 0 < good)
    (prob : good ≤ total) (cheap : target < den) :
    target*good < den*(2*total-good) ∧ target*good < den*total := by
  have e := Nat.mul_lt_mul_of_pos_right cheap alive
  exact ⟨Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left den (by omega)),
         Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left den prob)⟩

#print axioms products_sign
#print axioms symSquare_client
#print axioms phase_fixed
#print axioms no_injection
#print axioms no_clearing
#print axioms same_rows
#print axioms neutral_cost
#print axioms no_strict_window
#print axioms reassemble
#print axioms recover
#print axioms uniform_iff
#print axioms tags_distinct
#print axioms bankC_obstruction
#print axioms regroup
#print axioms price_bounds
#print axioms no_discount
end Port1655
