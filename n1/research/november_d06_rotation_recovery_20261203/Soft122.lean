import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06R122Soft

abbrev Bits := Bool × Bool × Bool
def mulG (x y : Bits) : Bits :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)
def sg (c x : Bool) : ℤ := if c && x then -1 else 1
def ch (c x : Bits) : ℤ :=
  sg c.1 x.1 * sg c.2.1 x.2.1 * sg c.2.2 x.2.2
def allG : List Bits :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
def unit : Bits := (false,false,false)

theorem sign_product (c x y : Bool) : sg c (xor x y) = sg c x * sg c y := by
  cases c <;> cases x <;> cases y <;> decide

theorem character_product (c x y : Bits) : ch c (mulG x y) = ch c x * ch c y := by
  simp only [ch, mulG, sign_product]
  ring

theorem eight_projector (x : Bits) :
    (allG.map (fun c => ch c x)).sum = if x = unit then 8 else 0 := by
  rcases x with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide

def total : List Bits → Bits
| [] => unit
| d :: ds => mulG d (total ds)

theorem character_word (c : Bits) (v : List Bits) :
    ch c (total v) = (v.map (ch c)).prod := by
  induction v with
  | nil => simp [total, unit, ch, sg]
  | cons x xs ih => simp [total, character_product, ih]

-- Exact cyclic closure character expansion for a roster of arbitrary size, even at zeros.
theorem character_bridge (v : List Bits) :
    (allG.map (fun c => (v.map (ch c)).prod)).sum =
      if total v = unit then 8 else 0 := by
  simpa only [← character_word] using eight_projector (total v)

-- Centered covariance factors through a single eight-state positive bridge label.
theorem centered_bridge (p f g : Fin 8 → ℝ) (hp : ∑ h, p h = 1) :
    (∑ h, p h * f h * g h) - (∑ h, p h * f h) * (∑ h, p h * g h) =
      ∑ h, p h * (f h - ∑ t, p t * f t) * (g h - ∑ t, p t * g t) := by
  let a := ∑ h, p h * f h
  let b := ∑ h, p h * g h
  change _ = ∑ h, p h * (f h - a) * (g h - b)
  have pp (h : Fin 8) :
      p h * (f h - a) * (g h - b) =
        p h*f h*g h - (p h*f h)*b - (p h*g h)*a + p h*(a*b) := by ring
  simp only [pp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
  dsimp [a,b]
  ring

theorem rare_slack : (4*(109845/64000 : ℚ)-4)*(3/4) = 27507/12800 ∧
    (2:ℚ) < 27507/12800 := by norm_num

theorem clock_volume (B b N : ℕ) (h : B*b=N) : B*(b*N^3)=N^4 := by
  calc B*(b*N^3) = (B*b)*N^3 := by ring
       _ = N^4 := by rw [h]; ring

#print axioms sign_product
#print axioms character_product
#print axioms eight_projector
#print axioms character_word
#print axioms character_bridge
#print axioms centered_bridge
#print axioms rare_slack
#print axioms clock_volume
end D06R122Soft
