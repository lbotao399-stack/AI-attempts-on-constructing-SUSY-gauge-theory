import AmLocality
import MixAcross

/-!
# Move an arbitrary compact word through a homogeneous field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

open GoT.Deriv
variable {ι : Type} {F : Filter ι} {X : ι → E4}

theorem graded_even (s : Graded T) {W : T.L} (p : T.par W = W) (V : T.L)
    {f g : Test} (d : Spacelike f g) :
    T.field V f * T.field W g = T.field W g * T.field V f := by
  apply Eq.symm
  apply s.local_even W V p
  intro y hy x hx
  have z := d x hx y hy
  rw [← neg_sub x y,← neg_sub (x 0) (y 0),neg_sq]
  simpa only [spaceSq,PiLp.neg_apply,neg_sq] using z

theorem graded_odd (s : Graded T) {W : T.L} (p : T.par W = -W) (V : T.L)
    {f g : Test} (d : Spacelike f g) :
    T.field V f * T.field W g = T.field W g * T.field (T.par V) f := by
  have h := s.local_odd _ _ (odd_part T V) p f g d
  have k := s.local_even _ W (even_part T V) f g d
  have a : T.par V = part T false V + -part T true V := by
    rw [← odd_part,← even_part,← map_add,parts]
  conv_rhs => rw [a]
  conv_lhs => rw [← parts T V]
  simp only [map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply,add_mul,mul_add,
    k,h]
  congr 1
  ext v
  simp

theorem pass_field (s : Graded T)
    (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop)
    {g : Test} (b : HasCompactSupport g) (W : T.L) (l : List (T.L × Test))
    (c : CompactWord (T := T) l) :
    ∀ᶠ i in F,
      (translateWord T l (X i) * T.field (part T false W) g =
       T.field (part T false W) g * translateWord T l (X i)) ∧
      (translateWord T l (X i) * T.field (part T true W) g =
       T.field (part T true W) g * translateWord T (mirror T l) (X i)) := by
  induction l with
  | nil => simp [mirror,translateWord]
  | cons a l ih =>
    have u := ih (fun p hp => c p (List.mem_cons_of_mem _ hp))
    filter_upwards [u,separate h a.2 g (c a (List.mem_cons_self ..)) b] with i hi d
    have t (p : T.L × Test) (m : List (T.L × Test)) :
        translateWord T (p :: m) (X i) =
          T.field p.1 (tr (X i) p.2) * translateWord T m (X i) := rfl
    rw [show mirror T (a :: l) = (T.par a.1, a.2) :: mirror T l from rfl,t,t]
    constructor
    · rw [mul_assoc,hi.1,← mul_assoc,graded_even s (even_part T W) _ d,mul_assoc]
    · rw [mul_assoc,hi.2,← mul_assoc,graded_odd s (odd_part T W) _ d,mul_assoc]

#print axioms MixedVacuum.graded_even
#print axioms MixedVacuum.graded_odd
#print axioms MixedVacuum.pass_field
end MixedVacuum
