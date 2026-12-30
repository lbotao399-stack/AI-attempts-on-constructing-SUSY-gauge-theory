import StripBound.Iteration

/-! Place the successive insertions with spacing twice the inner delay. Reflection reverses this order. -/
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
def train (s t : ℝ) (l : Word) :=
  place 0 (2*s) (fun p => slide 0 s [p]) t l

theorem train_join (s t : ℝ) (l l' : Word) :
    train s t (l ++ l') = train s t l ++ train s (t+l.length*(2*s)) l' :=
  place_join _ _ _ _ _ _

theorem train_cons (s t : ℝ) (p : Mark) (l : Word) :
    train s t (p :: l) = slide 0 (t+s) [p] ++ train s (t+2*s) l := by
  rw [train,place,slide_twice]
  rfl

theorem train_length (s t : ℝ) (l : Word) : (train s t l).length = l.length :=
  (placed_length (f := fun p : Mark => slide 0 s [p]) (k := 1)
    (x := l) (fun _ _ => rfl) 0 (2*s) t).trans (one_mul _)

theorem train_flip (θ : Fin 4 → Label → Label) (s t : ℝ) (l : Word) :
    reflW θ 0 (train s t l) = train s (-(t+l.length*(2*s))) (mirror (reflM θ 0) l) := by
  refine reflect_place (f := fun p => slide 0 s [p]) (fun p => ?_) t l
  rw [reflected,reflect_slide,slide_twice,show 2*s+-s = s by ring]
  rfl

def switches (θ : Fin 4 → Label → Label) (p : Mark) : ℕ → Word
  | 0 => []
  | n+1 => nextMark θ p n :: switches θ p n

theorem switches_length (θ : Fin 4 → Label → Label) (p : Mark) (n : ℕ) :
    (switches θ p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [switches,List.length_cons,ih]

theorem chain_eq (θ : Fin 4 → Label → Label) (s : ℝ) (p : Mark) (n : ℕ) (w : Word) :
    chain θ s p n w = train s 0 (switches θ p n) ++ slide 0 (n*(2*s)) w := by
  induction n with
  | zero => simp [train,place,chain,switches,slide_zero]
  | succ n ih =>
    rw [chain,advance,switches,train_cons,zero_add,zero_add,ih,
      slide_append,slide_twice,List.append_assoc]
    simp only [train,slide_place,add_zero,Nat.cast_succ]
    rw [show 2*s+n*(2*s) = (n+1)*(2*s) by ring]

#print axioms StripBound.train
#print axioms StripBound.train_join
#print axioms StripBound.train_cons
#print axioms StripBound.train_length
#print axioms StripBound.train_flip
#print axioms StripBound.switches
#print axioms StripBound.switches_length
#print axioms StripBound.chain_eq

end StripBound
end
