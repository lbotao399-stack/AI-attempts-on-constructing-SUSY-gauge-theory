import StripBound.Profiles
import StripBound.Pattern

/-! A strip of M local insertions has cost at most the M-th power of an endpoint-independent constant. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
theorem train_short (z : ∀ p ∈ l, Small A R r ε p) (d : 4+2*h < R)
    (k : ε ≤ 1) (t s : ℝ) :
    ∀ p ∈ train s t l, ∃ a, Band 0 (a-R/2+1+h) (a+R/2-1-h) [p] := by
  induction l generalizing t with
  | nil => simp [train,place]
  | cons p l ih =>
    rw [train_cons]
    intro q hq
    rcases List.mem_append.mp hq with e|e
    · refine ⟨t+s,?_⟩
      have b := ((z p List.mem_cons_self).time.slide_own (t+s)).subword
        (List.singleton_sublist.mpr e)
      exact b.widen (by linarith) (by linarith)
    exact ih (fun j hj => z j (List.mem_cons_of_mem p hj)) _ q e

theorem train_room (z : ∀ p ∈ l, Small A R r ε p) (d : 4+2*h < R)
    (e : 0 < ε) (k : ε ≤ 1) (u : 3*ε/4 ≤ s) (t : ℝ) :
    Room A h R (ε/4) r 1 t (l.length*(2*s)) (train s t l) := by
  have a := place_slab (f := fun p => slide 0 s [p]) (x := l)
    (fun j hj => (z j hj).slab k u) (by linarith) (by linarith) t
  refine ⟨a.labels,a.sep,a.own,?_,train_short z d k _ _,?_⟩
  · exact fun j hj => place_other (f := fun p => slide 0 s [p]) (x := l)
      (fun q hq => (z q hq).space.earlier _ j hj) (space_mem.mp hj) _ _
  exact BoundedTests.place (f := fun p => slide 0 s [p]) (x := l)
    (fun j hj => (z j hj).test.slide_by _ _) _ _ _

def localConst (P : Budget D A) (R : ℝ) :=
  Real.exp (P.C*2*R^3) * (P.C * 4^P.K * (1 + oneMark P.C R 1))

theorem local_pos (P : Budget D A) (R : ℝ) : 0 < localConst P R := by
  have z := zero_lt_one.trans_le P.large
  unfold localConst oneMark
  positivity

theorem local_price (P : Budget D A) (e : 0 < ε) (hR : 0 < R) (h : s ≤ 1) (M : ℕ) :
    stripPrice P (M*(2*s)) R 1 (ε/4) M ≤ (localConst P R / ε^P.K)^M := by
  have b : localConst P R / ε^P.K = Real.exp (P.C*2*R^3) * unitPrice P R 1 (ε/4) := by
    unfold localConst unitPrice
    rw [div_pow]
    field_simp
  rw [b,mul_pow,← Real.exp_nat_mul,stripPrice]
  have hC := zero_lt_one.trans_le P.large
  have ht : 0 < unitPrice P R 1 (ε/4) := by unfold unitPrice oneMark; positivity
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have z := mul_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) M))
    (sub_nonneg.mpr h)) (pow_pos hR 3).le
  linarith

#print axioms StripBound.train_short
#print axioms StripBound.train_room
#print axioms StripBound.localConst
#print axioms StripBound.local_pos
#print axioms StripBound.local_price

end StripBound
end
