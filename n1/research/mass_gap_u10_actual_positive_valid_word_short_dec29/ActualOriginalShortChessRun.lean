import Mathlib.Data.Nat.ModEq
namespace XuGap
/-- Right-half reflection fill on one original even cyclic axis,
with run beginning at normalized boundary zero. -/
def actualChessFillRight {α:Type} (m:Nat) (a:Nat→α) (j:Nat):α:=
  let x:=j%(2*m)
  a (if x<m then x else 2*m-1-x)
/-- Run of length l≤m is reflected to run of length 2l across the
same boundary, starting at 2m-l. Works for arbitrary even n, not only
dyadic cells. -/
theorem actualChessFillRight_double {α:Type} (m l:Nat) (hm:0<m) (hl:l≤m)
    (a:Nat→α) (s:α) (ha:∀ j<l,a j=s):
    ∀ j<2*l,actualChessFillRight m a (2*m-l+j)=s:=by
  intro j hj
  unfold actualChessFillRight
  dsimp only
  by_cases h:j<l
  · rw [Nat.mod_eq_of_lt (show 2*m-l+j<2*m by omega)]
    rw [if_neg (by omega)]
    apply ha
    omega
  · rw [show 2*m-l+j=2*m+(j-l) by omega,Nat.add_mod,Nat.mod_self,zero_add,
      Nat.mod_eq_of_lt (show j-l<2*m by omega),Nat.mod_eq_of_lt (show j-l<2*m by omega)]
    rw [if_pos (by omega)]
    apply ha
    omega
/-- A constant run at least half the cycle makes the fill constant
on the entire circle. -/
theorem actualChessFillRight_constant {α:Type} (m:Nat) (hm:0<m)
    (a:Nat→α) (s:α) (ha:∀ j<m,a j=s):
    ∀ j:Nat,actualChessFillRight m a j=s:=by
  intro j
  have h:=Nat.mod_lt j (show 0<2*m by omega)
  unfold actualChessFillRight
  dsimp only
  split <;> apply ha <;> omega
#print axioms actualChessFillRight_double
#print axioms actualChessFillRight_constant
end XuGap
