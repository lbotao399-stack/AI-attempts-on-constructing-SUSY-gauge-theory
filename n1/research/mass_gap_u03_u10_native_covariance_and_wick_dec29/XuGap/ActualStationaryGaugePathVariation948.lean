import XuGap.ActualStationaryPathQueryRead948
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Endpoint-aligned gauge variation of the literal ordered path. The
rotations are the supplied exact physical site gauges. The intermediate
factors telescope; no gauge choice or inherited link derivative is
inferred. An a/h bound on each aligned link gives the true path length
price, even repeated/reversed links. -/
noncomputable section
namespace XuGap.ActualStationaryGaugePathVariation948
open XuGap.ActualStationaryPathQueryRead948
variable {X S R:Type*} [NormedRing R] [NormOneClass R]

def pathEnd (next:X→S→X): X→List S→X
  | x,[]=>x
  | x,s::l=>pathEnd next (next x s) l

def rotateStep (next:X→S→X) (g:X→Rˣ) (U:X→S→R)
    (x:X) (s:S):R:=(g x:R)*U x s*((g (next x s))⁻¹:Rˣ)

omit [NormOneClass R] in
theorem rotate_path (next:X→S→X) (g:X→Rˣ) (U:X→S→R) (x:X) (l:List S):
    pathProduct next (rotateStep next g U) x l=
      (g x:R)*pathProduct next U x l*((g (pathEnd next x l))⁻¹:Rˣ):=by
  induction l generalizing x with
  | nil=>simp [pathProduct,pathEnd]
  | cons s l ih=>
    simp only [pathProduct,rotateStep,pathEnd,ih]
    simp [mul_assoc,←mul_assoc (((g (next x s))⁻¹:Rˣ):R) (g (next x s):R)]

theorem path_product_norm (next:X→S→X) (U:X→S→R)
    (h:∀ x s,‖U x s‖≤1) (x:X) (l:List S):
    ‖pathProduct next U x l‖≤1:=by
  induction l generalizing x with
  | nil=>simp [pathProduct]
  | cons s l ih=>
    rw [pathProduct]
    exact (norm_mul_le _ _).trans (by
      calc _≤1*1:=mul_le_mul (h _ _) (ih _) (norm_nonneg _) zero_le_one
           _=1:=one_mul _)

theorem path_difference (next:X→S→X) (U V:X→S→R) (ε:ℝ) (hε:0≤ε)
    (hU:∀ x s,‖U x s‖≤1) (hV:∀ x s,‖V x s‖≤1)
    (h:∀ x s,‖U x s-V x s‖≤ε) (x:X) (l:List S):
    ‖pathProduct next U x l-pathProduct next V x l‖≤ε*l.length:=by
  induction l generalizing x with
  | nil=>simp [pathProduct]
  | cons s l ih=>
    rw [pathProduct,pathProduct]
    let p:=pathProduct next U (next x s) l
    let q:=pathProduct next V (next x s) l
    change ‖U x s*p-V x s*q‖≤ε*(l.length+1:ℕ)
    rw [show U x s*p-V x s*q=(U x s-V x s)*p+V x s*(p-q) by noncomm_ring]
    have h1:‖(U x s-V x s)*p‖≤ε*1:=
      (norm_mul_le _ _).trans (mul_le_mul (h x s) (path_product_norm next U hU _ _) (norm_nonneg _) hε)
    have h2:‖V x s*(p-q)‖≤1*(ε*l.length):=
      (norm_mul_le _ _).trans (mul_le_mul (hV _ _) (ih _) (norm_nonneg _) zero_le_one)
    exact (norm_add_le _ _).trans (by push_cast;linarith)

theorem gauge_path_difference (next:X→S→X) (g:X→Rˣ) (U V:X→S→R)
    (ε:ℝ) (hε:0≤ε) (hU:∀ x s,‖U x s‖≤1) (hV:∀ x s,‖V x s‖≤1)
    (hg:∀ x,‖(g x:R)‖≤1) (hgi:∀ x,‖(((g x)⁻¹:Rˣ):R)‖≤1)
    (h:∀ x s,‖U x s-rotateStep next g V x s‖≤ε) (x:X) (l:List S):
    ‖pathProduct next U x l-(g x:R)*pathProduct next V x l*((g (pathEnd next x l))⁻¹:Rˣ)‖≤ε*l.length:=by
  rw [←rotate_path]
  apply path_difference next U (rotateStep next g V) ε hε hU _ h
  intro y s
  unfold rotateStep
  calc
    _≤‖(g y:R)*V y s‖*‖(((g (next y s))⁻¹:Rˣ):R)‖:=norm_mul_le _ _
    _≤1*1:=mul_le_mul
      ((norm_mul_le _ _).trans (by simpa using mul_le_mul (hg y) (hV y s) (norm_nonneg _) zero_le_one))
      (hgi _) (norm_nonneg _) zero_le_one
    _=1:=one_mul _

end XuGap.ActualStationaryGaugePathVariation948
end
#print axioms XuGap.ActualStationaryGaugePathVariation948.rotate_path
#print axioms XuGap.ActualStationaryGaugePathVariation948.path_product_norm
#print axioms XuGap.ActualStationaryGaugePathVariation948.path_difference
#print axioms XuGap.ActualStationaryGaugePathVariation948.gauge_path_difference

