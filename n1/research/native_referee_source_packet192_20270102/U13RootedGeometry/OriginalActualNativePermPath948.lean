import OriginalActualNativePathEdit948
import Mathlib.Data.List.Perm.Basic

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativePathEdit948
open ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
open ActualNativeNonabelianPathStokes948 ActualFiniteSU2OverlapU01
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

/-- Prefix an actual edit by a fixed path step, retaining its genuine
prefix coordinates. -/
def prependEdit (s : Step) {p q : List Step} : Edit p q → Edit (s::p) (s::q)
  | .swap a b u v => .swap (s::a) b u v
  | .cancel a b u => .cancel (s::a) b u
  | .insert a b u => .insert (s::a) b u

def prependChain (s : Step) {p q : List Step} : Chain p q → Chain (s::p) (s::q)
  | .nil a => .nil (s::a)
  | .cons e t => .cons (prependEdit s e) (prependChain s t)

def chainTrans {p q r : List Step} : Chain p q → Chain q r → Chain p r
  | .nil _, t => t
  | .cons e t, u => .cons e (chainTrans t u)

theorem prependEdit_swaps (s : Step) {p q : List Step} (e : Edit p q) :
    editSwaps (prependEdit s e)=editSwaps e := by
  cases e <;> rfl

theorem prependChain_swaps (s : Step) {p q : List Step} (t : Chain p q) :
    chainSwaps (prependChain s t)=chainSwaps t := by
  induction t with
  | nil => rfl
  | cons e t ih => simp only [prependChain,chainSwaps,prependEdit_swaps,ih]

theorem chainTrans_swaps {p q r : List Step} (t : Chain p q) (u : Chain q r) :
    chainSwaps (chainTrans t u)=chainSwaps t+chainSwaps u := by
  induction t with
  | nil => simp [chainTrans,chainSwaps]
  | cons e t ih => simp only [chainTrans,chainSwaps,ih,Nat.add_assoc]

/-- Literal bubble instruction roster moves one occurrence to the head.
There is precisely one adjacent swap per preceding step. -/
def bubble (s : Step) (a b : List Step) : Chain (a++s::b) (s::(a++b)) :=
  match a with
  | [] => .nil _
  | u::a => chainTrans (prependChain u (bubble s a b))
      (.cons (.swap [] (a++b) u s) (.nil _))

theorem bubble_swaps (s : Step) (a b : List Step) : chainSwaps (bubble s a b)=a.length := by
  induction a with
  | nil => rfl
  | cons u a ih =>
    simp only [bubble,chainTrans_swaps,chainSwaps,editSwaps,List.length_cons]
    have hp:=prependChain_swaps u (bubble s a b)
    change @chainSwaps (u::(a++s::b)) (u::s::(a++b)) (prependChain u (bubble s a b)) + (1+0)=a.length+1
    rw [hp,ih]

/-- Every actual finite word permutation has a concrete adjacent-swap
program, with quadratic rather than exponential count. -/
theorem perm_chain_count (p q : List Step) (h : p.Perm q) :
    ∃ t : Chain p q, chainSwaps t ≤ p.length^2 := by
  induction q generalizing p with
  | nil =>
    have he : p=[] := List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    subst p
    exact ⟨.nil [],by simp [chainSwaps]⟩
  | cons s q ih =>
    have hm : s ∈ p := h.mem_iff.mpr (by simp)
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
    have hq : (a++b).Perm q := (List.perm_middle.symm.trans h).cons_inv
    obtain ⟨t,ht⟩ := ih (a++b) hq
    refine ⟨chainTrans (bubble s a b) (prependChain s t),?_⟩
    rw [chainTrans_swaps,prependChain_swaps,bubble_swaps]
    calc
      _ ≤ a.length+(a++b).length^2 := Nat.add_le_add_left ht _
      _ ≤ (a++s::b).length^2 := by
        simp only [List.length_append,List.length_cons]
        rw [show a.length+(b.length+1)=a.length+b.length+1 by omega,
          show (a.length+b.length+1)^2=(a.length+b.length)^2+2*(a.length+b.length)+1 by ring]
        omega

/-- Pad a word by an adjacent inverse pair for each positive occurrence
of another word. No changing gauge links or physical denominator. -/
def padding : List Step → List Step
  | [] => []
  | .inl j::p => .inl j::.inr j::padding p
  | .inr _::p => padding p

theorem padding_count_plus (p : List Step) (j : Fin 4) :
    (padding p).count (.inl j)=p.count (.inl j) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rcases s with i|i
    · simp [padding,List.count_cons,ih,beq_iff_eq]
    · simp [padding,ih]

theorem padding_count_minus (p : List Step) (j : Fin 4) :
    (padding p).count (.inr j)=p.count (.inl j) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rcases s with i|i
    · simp [padding,List.count_cons,ih,beq_iff_eq]
    · simp [padding,ih]

theorem padding_length (p : List Step) : (padding p).length ≤ 2*p.length := by
  induction p with
  | nil => simp [padding]
  | cons s p ih =>
    rcases s with i|i
    · simp only [padding,List.length_cons]
      omega
    · simp only [padding,List.length_cons]
      omega

/-- Equality of lifted signed displacement, expressed without choosing
a shortest native torus displacement or forgetting winding. -/
def SameLift (p q : List Step) : Prop :=
  ∀ j : Fin 4, p.count (.inl j)+q.count (.inr j) =
    q.count (.inl j)+p.count (.inr j)

theorem padding_perm (p q : List Step) (h : SameLift p q) :
    (p++padding q).Perm (q++padding p) := by
  apply List.perm_iff_count.mpr
  intro s
  simp only [List.count_append]
  rcases s with j|j
  · rw [padding_count_plus,padding_count_plus,Nat.add_comm]
  · rw [padding_count_minus,padding_count_minus]
    have hh := h j
    omega

variable {n : ℕ} [NeZero n]
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

theorem padding_transport (U : Config n) (x : Site n) (p : List Step) :
    signedTransport U x (padding p)=1 := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rcases s with j|j
    · simp only [padding,signedTransport]
      rw [ih, mul_one]
      exact cancel_unit U x (.inl j)
    · exact ih x

theorem pad_transport (U : Config n) (x : Site n) (p q : List Step) :
    signedTransport U x (p++padding q)=signedTransport U x p := by
  rw [signedTransport_append,padding_transport,mul_one]

/-- Actual native same-lift path discrepancy with a program-generated
quadratic cost, not an assumed sorting witness or a small global toron. -/
theorem sameLiftChord (U : Config n) (x : Site n) (p q : List Step)
    (hLift : SameLift p q) (d : ℝ) (hd : 0 ≤ d)
    (hweak : ∀ x j i, ‖plaquette U x j i-1‖ ≤ d) :
    chord (signedTransport U x p) (signedTransport U x q) ≤
      ((p.length+2*q.length:ℕ):ℝ)^2*d := by
  obtain ⟨t,ht⟩ := perm_chain_count _ _ (padding_perm p q hLift)
  have h := chainChord_cap U x d hweak t
  rw [pad_transport,pad_transport] at h
  have hlen : (p++padding q).length ≤ p.length+2*q.length := by
    rw [List.length_append]
    exact Nat.add_le_add_left (padding_length q) _
  have hs : chainSwaps t ≤ (p.length+2*q.length)^2 :=
    ht.trans (Nat.pow_le_pow_left hlen _)
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hd)

end
end XuGap.ActualNativePathEdit948
#print axioms XuGap.ActualNativePathEdit948.perm_chain_count
#print axioms XuGap.ActualNativePathEdit948.padding_perm
#print axioms XuGap.ActualNativePathEdit948.padding_transport
#print axioms XuGap.ActualNativePathEdit948.sameLiftChord
