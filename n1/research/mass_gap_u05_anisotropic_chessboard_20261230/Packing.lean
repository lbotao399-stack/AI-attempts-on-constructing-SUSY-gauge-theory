import StripBound.Interior

/-! Pack any multiple of the number of insertions per strip without changing the estimate per field. -/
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
structure Scheme (P : Budget D A) (R ε ℓ s : ℝ) (M : ℕ) : Prop where
  transverse : Admissible D R
  large : 4+2*D.a₀ < R
  pitch : 0 < D.a₀
  small : 0 < ε
  upper : ε ≤ 1
  width : Admissible D ℓ
  count : 0 < M
  inner : 3*ε/4 ≤ s
  outer : s ≤ ε
  exact_width : ℓ = M*(2*s)

def rate (P : Budget D A) (R ε : ℝ) := localConst P R / ε^P.K

theorem Scheme.pos (c : Scheme P R ε ℓ s M) : 0 < rate P R ε :=
  div_pos (local_pos _ _) (pow_pos c.small _)

theorem Scheme.span (c : Scheme P R ε ℓ s M) (n : ℕ) :
    ((n*M : ℕ) : ℝ)*(2*s) = n*ℓ := by
  rw [Nat.cast_mul,mul_assoc,← c.exact_width]

theorem Scheme.strip (c : Scheme P R ε ℓ s M) (z : ∀ p ∈ l, Small A R P.r ε p)
    (d : l.length = M) (t : ℝ) :
    Pattern D ℓ t 1 (train s t l) (rate P R ε ^ M) := by
  have a := train_room z c.large c.small c.upper c.inner t
  rw [d,← c.exact_width] at a
  have q := Room.pattern (P := P) a c.transverse c.pitch (by linarith [c.small])
    (by linarith [c.upper]) le_rfl
  refine q.mono ?_
  rw [train_length,d,c.exact_width]
  exact local_price P c.small c.transverse.1 (c.outer.trans c.upper) M

theorem Scheme.pack (c : Scheme P R ε ℓ s M) (z : ∀ p ∈ l, Small A R P.r ε p)
    (d : l.length = n*M) (t : ℝ) :
    Pattern D ℓ t n (train s t l) (rate P R ε ^ (n*M)) := by
  induction n generalizing l t with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by simpa using d)
    subst l
    simpa only [zero_mul,pow_zero] using Pattern.empty P t ℓ 0
  | succ n ih =>
    have h : l.length = M+n*M := by rw [d,Nat.succ_mul,add_comm]
    have v : (l.take M).length = M := by rw [List.length_take,h,min_eq_left (by omega)]
    have w : (l.drop M).length = n*M := by rw [List.length_drop,h];omega
    have a := c.strip (l := l.take M) (fun p hp => z p (List.mem_of_mem_take hp)) v t
    have b := ih (l := l.drop M) (fun p hp => z p (List.mem_of_mem_drop hp)) w (t+ℓ)
    have g : train s t l = train s t (l.take M) ++ train s (t+ℓ) (l.drop M) := by
      have f := train_join s t (l.take M) (l.drop M)
      rw [List.take_append_drop,v,← c.exact_width] at f
      exact f
    rw [g,show (n+1)*M = M+n*M by rw [Nat.succ_mul,add_comm],pow_add,add_comm n 1]
    exact a.join (by simpa only [Nat.cast_one,one_mul] using b)

#print axioms StripBound.Scheme
#print axioms StripBound.rate
#print axioms StripBound.Scheme.pos
#print axioms StripBound.Scheme.span
#print axioms StripBound.Scheme.strip
#print axioms StripBound.Scheme.pack

end StripBound
end
