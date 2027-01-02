import OriginalActualNativeSignedPathStokes948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.ActualNativePathEdit948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeNonabelianPathStokes948 ActualNativeSignedPathStokes948
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n : ℕ} [NeZero n]

theorem signedTransport_append (U : Config n) (x : Site n) (p q : List Step) :
    signedTransport U x (p++q) =
      signedTransport U x p*signedTransport U (endSigned x p) q := by
  induction p generalizing x with
  | nil => simp [signedTransport,endSigned]
  | cons s p ih =>
    simp only [List.cons_append,signedTransport,endSigned]
    rw [ih (stepEnd x s),mul_assoc]

/-- Literal actual adjacent inverse step, not an abstract quotient
of paths. -/
def reverseStep : Step → Step
  | .inl j => .inr j
  | .inr j => .inl j

theorem cancel_end (x : Site n) (s : Step) : stepEnd (stepEnd x s) (reverseStep s)=x := by
  rcases s with j|j
  · exact retreat_advance _ _
  · exact advance_retreat _ _

theorem cancel_unit (U : Config n) (x : Site n) (s : Step) :
    stepUnit U x s*stepUnit U (stepEnd x s) (reverseStep s)=1 := by
  rcases s with j|j
  · simp [stepUnit,stepEnd,reverseStep,retreat_advance]
  · simp [stepUnit,stepEnd,reverseStep]

theorem cancel_path (U : Config n) (x : Site n) (p q : List Step) (s : Step) :
    signedTransport U x (p++s::reverseStep s::q)=signedTransport U x (p++q) := by
  rw [signedTransport_append,signedTransport_append]
  simp only [signedTransport]
  rw [← mul_assoc (stepUnit U (endSigned x p) s), cancel_unit, one_mul, cancel_end]

/-- Actual single local swap of signed steps in their original
ordered path. Prefix and suffix are unitary, and the suffix begins
at precisely the same native endpoint. -/
theorem swap_chord (U : Config n) (x : Site n) (p q : List Step) (s t : Step) :
    chord (signedTransport U x (p++s::t::q)) (signedTransport U x (p++t::s::q)) =
      squarePrice U (endSigned x p) s t := by
  rw [signedTransport_append,signedTransport_append,chord_left]
  simp only [signedTransport]
  rw [signed_step_comm (endSigned x p) s t]
  rw [← mul_assoc, ← mul_assoc, chord_right, elementary_signed_chord]

/-- Every actual finite sorting/cancellation instruction retains its
current prefix, suffix, and the actual anchor of the one square.
A cancellation or its reverse has no plaquette cost. -/
inductive Edit : List Step → List Step → Type
  | swap (p q : List Step) (s t : Step) : Edit (p++s::t::q) (p++t::s::q)
  | cancel (p q : List Step) (s : Step) : Edit (p++s::reverseStep s::q) (p++q)
  | insert (p q : List Step) (s : Step) : Edit (p++q) (p++s::reverseStep s::q)

def editPrice (U : Config n) (x : Site n) {p q : List Step} : Edit p q → ℝ
  | .swap a _ s t => squarePrice U (endSigned x a) s t
  | .cancel _ _ _ => 0
  | .insert _ _ _ => 0

theorem editChord (U : Config n) (x : Site n) {p q : List Step} (e : Edit p q) :
    chord (signedTransport U x p) (signedTransport U x q) ≤ editPrice U x e := by
  cases e with
  | swap a b s t => exact (swap_chord U x a b s t).le
  | cancel a b s => rw [cancel_path]; simp [editPrice,chord]
  | insert a b s => rw [cancel_path]; simp [editPrice,chord]

/-- A genuine finite edit program. No cost or curvature predicate is
chosen from the resulting gauge numerator. -/
inductive Chain : List Step → List Step → Type
  | nil (p : List Step) : Chain p p
  | cons {p q r : List Step} (e : Edit p q) (t : Chain q r) : Chain p r

def chainPrice (U : Config n) (x : Site n) {p q : List Step} : Chain p q → ℝ
  | .nil _ => 0
  | .cons e t => editPrice U x e+chainPrice U x t

def editSwaps {p q : List Step} : Edit p q → ℕ
  | .swap _ _ _ _ => 1
  | .cancel _ _ _ => 0
  | .insert _ _ _ => 0

def chainSwaps {p q : List Step} : Chain p q → ℕ
  | .nil _ => 0
  | .cons e t => editSwaps e+chainSwaps t

theorem chainChord (U : Config n) (x : Site n) {p q : List Step} (t : Chain p q) :
    chord (signedTransport U x p) (signedTransport U x q) ≤ chainPrice U x t := by
  induction t with
  | nil p => simp [chainPrice,chord]
  | @cons p q r e t ih =>
    exact (chord_triangle _ (signedTransport U x q) _).trans (add_le_add (editChord U x e) ih)

theorem squarePrice_le (U : Config n) (d : ℝ)
    (h : ∀ x j i, ‖plaquette U x j i-1‖ ≤ d)
    (x : Site n) (s t : Step) : squarePrice U x s t ≤ d := by
  rcases s with j|j <;> rcases t with i|i <;> exact h _ _ _

theorem chainPrice_le (U : Config n) (x : Site n) (d : ℝ)
    (h : ∀ x j i, ‖plaquette U x j i-1‖ ≤ d)
    {p q : List Step} (t : Chain p q) :
    chainPrice U x t ≤ (chainSwaps t:ℝ)*d := by
  induction t with
  | nil p => simp [chainPrice,chainSwaps]
  | @cons p q r e t ih =>
    cases e with
    | swap a b s w =>
      simp only [chainPrice,editPrice,chainSwaps,editSwaps,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add (squarePrice_le U d h _ _ _) ih
    | cancel a b s =>
      simpa only [chainPrice,editPrice,chainSwaps,editSwaps,zero_add] using ih
    | insert a b s =>
      simpa only [chainPrice,editPrice,chainSwaps,editSwaps,zero_add] using ih

theorem chainChord_cap (U : Config n) (x : Site n) (d : ℝ)
    (h : ∀ x j i, ‖plaquette U x j i-1‖ ≤ d)
    {p q : List Step} (t : Chain p q) :
    chord (signedTransport U x p) (signedTransport U x q) ≤ (chainSwaps t:ℝ)*d :=
  (chainChord U x t).trans (chainPrice_le U x d h t)

end
end XuGap.ActualNativePathEdit948
#print axioms XuGap.ActualNativePathEdit948.signedTransport_append
#print axioms XuGap.ActualNativePathEdit948.cancel_path
#print axioms XuGap.ActualNativePathEdit948.swap_chord
#print axioms XuGap.ActualNativePathEdit948.chainChord
#print axioms XuGap.ActualNativePathEdit948.chainChord_cap
