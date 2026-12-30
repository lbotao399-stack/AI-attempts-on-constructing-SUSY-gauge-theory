import StripBound.Growth
import StripBound.Geometric

/-! Time translation is a symmetric contraction even when the form has null vectors. -/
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
def Packet.delay (F : Packet) (t : ℝ) (h : 0 ≤ t) : Packet :=
  ⟨F.n,F.weight,fun i => slide 0 t (F.words i),fun i => slide_positive (F.pos i) h⟩

theorem delay_zero (F : Packet) : F.delay 0 le_rfl = F := by
  simp only [Packet.delay,slide_zero]

theorem delay_add (F : Packet) (t s : ℝ) (h : 0 ≤ t) (k : 0 ≤ s) :
    (F.delay t h).delay s k = F.delay (t+s) (add_nonneg h k) := by
  simp only [Packet.delay,slide_twice,add_comm s t]

theorem symmetric (q : Laws S G o) (F K : Packet) (h : 0 ≤ t) :
    bracket S o (F.delay t h) K = bracket S o F (K.delay t h) := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (conj (F.weight i) * K.weight j * ·)
    (pair_move q.pts q.trans (F.pos i) (K.pos j) h)

theorem diagonal_cap (q : Laws S G o) (h : Positive u) :
    ∃ C, 0 ≤ C ∧ ∀ t ≥ 0, ‖pairing S o (slide 0 t u) (slide 0 t u)‖ ≤ C := by
  obtain ⟨C,p⟩ := q.ref.bounded u (bra o u) (fun t => slide 0 t u) h
    ((reflected_word _ _ _).2 rfl) (fun t _ => (moved_time _ _ _).2 rfl)
  refine ⟨C,(norm_nonneg _).trans (p 0 le_rfl),fun t ht => ?_⟩
  rw [pair_move q.pts q.trans h (slide_positive h ht) ht,slide_twice]
  exact p _ (add_nonneg ht ht)

theorem delayed_growth (q : Laws S G o) (F : Packet) (h : 0 ≤ t) :
    Dominated (fun _ => 1) (fun n =>
      let f := F.delay (n*t) (by positivity)
      bracket S o f f) := by
  let z (i j : Fin F.n) (n : ℕ) := pairing S o
    (slide 0 (n*t) (F.words i)) (slide 0 (n*t) (F.words j))
  refine Dominated.combo F.weight z (fun i j => ?_)
  obtain ⟨C,c,p⟩ := diagonal_cap q (F.pos i)
  obtain ⟨D,d,r⟩ := diagonal_cap q (F.pos j)
  refine ⟨√(C*D),Real.sqrt_nonneg _,fun n => ?_⟩
  have hn : 0 ≤ (n:ℝ)*t := by positivity
  rw [mul_one]
  exact Real.le_sqrt_of_sq_le ((single_cs q (slide_positive (F.pos i) hn)
    (slide_positive (F.pos j) hn)).trans
    (mul_le_mul (p _ hn) (r _ hn) (norm_nonneg _) c))

theorem contraction (q : Laws S G o) (F : Packet) (h : 0 ≤ t) :
    square S o (F.delay t h) ≤ square S o F := by
  let U (n : ℕ) := F.delay (n*t) (by positivity)
  have step (n : ℕ) : U (n+1) = (U n).delay t h := by
    unfold U
    rw [delay_add]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have a : LogBound (fun n => square S o (U n)) := by
    refine ⟨fun n => square_pos q _,fun n => ?_⟩
    change square S o (U (n+1))^2 ≤ _
    rw [square_eq q]
    have z : bracket S o (U (n+1)) (U (n+1)) = bracket S o (U n) (U (n+2)) := by
      rw [step (n+1),← symmetric q (U n) (U (n+1)) h,← step]
    rw [z]
    exact schwarz q _ _
  obtain ⟨C,_,cap⟩ := delayed_growth q F h
  have e := a.first (C := C) (M := 1) Nat.one_pos zero_lt_one (by
    intro j
    simp only [one_pow,square_eq q]
    exact cap _)
  have a₀ : U 0 = F := by simp [U,delay_zero]
  have a₁ : U 1 = F.delay t h := by rw [show 1=0+1 from rfl,step,a₀]
  simpa only [a₀,a₁,mul_one] using e

#print axioms StripBound.Packet.delay
#print axioms StripBound.delay_zero
#print axioms StripBound.delay_add
#print axioms StripBound.symmetric
#print axioms StripBound.diagonal_cap
#print axioms StripBound.delayed_growth
#print axioms StripBound.contraction

end StripBound
end
