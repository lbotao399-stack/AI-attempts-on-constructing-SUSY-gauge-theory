import Paper.NullPair

/-! # Four physical bilinears see the flat zero modes

All lower multiplicities of the target fields vanish on this fibre
for arbitrary mixing coefficients. At multiplicity four the ordered
left, left, right, right test is 64 times the nonzero local minor.
There is no requirement that the sites or times coincide. -/

namespace Paper.FlatMode
open Matrix Berezin
noncomputable section
variable {N : ℕ+} (cut x : Lattice N) (U : GaugeField (N*2))

/-- Only the bilinear part survives in a field of maximal degree two. -/
def quadratic : Field → Grassmann N
  | .bilinear u => if u then (2:ℂ) • two x 0 1 else (-2:ℂ) • two x 2 3
  | .strength _ _ _ => 0

lemma field (y : Lattice N) (m : Field) :
    Leading (modes N * read x) 2 (latticeField y U m) (quadratic x m) := by
  cases m with
  | bilinear u => exact bilinear x y U u
  | strength ρ σ s => exact (strength x y U ρ σ s).raise (by decide : 1<2)

lemma mixed (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field) (y : Fin k → Lattice N) :
    Leading (modes N * read x) (2*k)
      (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) U m).prod
      (List.ofFn fun j => ∑ m, Z (l j) m • quadratic x m).prod := by
  induction k with
  | zero => simpa using Leading.one (modes N * read x)
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,show 2*(k+1)=2+2*k by omega]
    exact (Leading.sum _ fun m => (field x U (y 0) m).smul (Z (l 0) m)).mul
      (ih (fun i => l i.succ) (fun i => y i.succ))

lemma extract {X Y : Grassmann N} (h : Leading (modes N * read x) 8 X Y) :
    berezinOn (gaussianOn (onSpin chargeConj * overlap cut (links cut)) * X) =
      berezinOn (gaussianOn (onSpin chargeConj * overlap cut (links cut)) * Y) :=
  top_null _ (charge_overlap cut _ (regular cut)) _ _ (by
    rw [Matrix.mul_assoc,annihilate,Matrix.mul_zero]) (inverse x) h

/-- This includes arbitrary linear combinations of the two types of fields. -/
theorem fewer (Z : Matrix Field Field ℂ) {k : ℕ} (hk : k<4)
    (l : Fin k → Field) (y : Fin k → Lattice N) :
    berezinOn (gaussianOn (onSpin chargeConj * overlap cut (links cut)) *
      (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) U m).prod) = 0 := by
  rw [extract cut cut ((mixed cut U Z l y).raise (by omega : 2*k<8)),mul_zero,map_zero]

private lemma swap_pair {n : Type} [Fintype n] [DecidableEq n] (p q r : n) :
    gen p * gen q * gen r = gen r * (gen p * gen q) := by
  simpa [Paper.word] using word_swap r [p,q]

private lemma square (s t) : two x s t * two x s t = (2:ℂ) •
    (gen (x,s,(0:Fin 3)) * gen (x,t,(0:Fin 3)) *
      (gen (x,s,(1:Fin 3)) * gen (x,t,(1:Fin 3)))) := by
  have z (p q : Component N) : gen p*gen q*(gen p*gen q)=0 := by
    rw [← mul_assoc,swap_pair,← mul_assoc,gen_sq,zero_mul,zero_mul]
  have c (p q r s : Component N) : gen p*gen q*(gen r*gen s)=gen r*gen s*(gen p*gen q) := by
    rw [← mul_assoc,swap_pair,mul_assoc,swap_pair,← mul_assoc]
  unfold two
  rw [add_mul,mul_add,mul_add,z,z,zero_add,add_zero,c (x,s,(1:Fin 3)),two_smul]

lemma coefficient :
    quadratic x (.bilinear true) * quadratic x (.bilinear true) *
      (quadratic x (.bilinear false) * quadratic x (.bilinear false)) =
    (64:ℂ) • insertion (fun j => (x,labels j)) := by
  simp only [quadratic,if_true,Bool.false_eq_true,if_false,smul_mul_smul_comm,square,smul_smul]
  norm_num
  simp only [insertion,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  rfl

private lemma scale {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (Y : Grass n) : berezinOn (gaussianOn A * ((64:ℂ) • Y)) =
    64 * berezinOn (gaussianOn A * Y) := by
  rw [mul_smul_comm,map_smul,smul_eq_mul]

/-- The actual target polynomial, with both subtractions, has a nonzero
numerator on a zero of the massless Pfaffian. -/
theorem four (w y z t : Lattice N) :
    let A := onSpin chargeConj * overlap cut (links cut)
    let X := latticeField w U (.bilinear true) * latticeField y U (.bilinear true) *
      (latticeField z U (.bilinear false) * latticeField t U (.bilinear false))
    berezinOn (gaussianOn A * X) =
      64 * berezinOn (gaussianOn A * insertion (fun j => (x,labels j))) ∧
      berezinOn (gaussianOn A * X) ≠ 0 := by
  intro A X
  have p := (field x U w (.bilinear true)).mul (field x U y (.bilinear true))
  have q := (field x U z (.bilinear false)).mul (field x U t (.bilinear false))
  have g := p.mul q
  have e := extract cut x g
  have b := congrArg (fun Z => berezinOn (gaussianOn A * Z)) (coefficient x)
  have h := (e.trans b).trans (scale A (insertion (fun j => (x,labels j))))
  dsimp only [X]
  exact ⟨h,ne_of_eq_of_ne h (mul_ne_zero (by norm_num : (64:ℂ)≠0) (eight cut x))⟩

end
end Paper.FlatMode
