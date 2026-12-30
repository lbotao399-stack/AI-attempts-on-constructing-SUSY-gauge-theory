import GoT.Lib.Labels

/-!
# Exchange a general field past a parity eigenvector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

def part (T : Theory) (b : Bool) (V : T.L) : T.L :=
  (2 : ℂ)⁻¹ • (V + if b then -T.par V else T.par V)

theorem parts (T : Theory) (V : T.L) : part T false V + part T true V = V := by
  simp only [part,Bool.false_eq_true,↓reduceIte,← smul_add]
  rw [show V + T.par V + (V + -T.par V) = (2 : ℂ) • V by rw [two_smul]; abel]
  exact inv_smul_smul₀ (by norm_num) _

theorem even_part (T : Theory) (V : T.L) : T.par (part T false V) = part T false V := by
  simp [part,par_par,add_comm]

theorem odd_part (T : Theory) (V : T.L) : T.par (part T true V) = -part T true V := by
  simp [part,par_par,add_comm]

theorem swap_even (s : SYM T) {W : T.L} (p : T.par W = W) (V : T.L)
    {f g : Test} (d : Spacelike f g) :
    T.field V f * T.field W g = T.field W g * T.field V f := by
  apply Eq.symm
  apply s.local_even W V p
  intro y hy x hx
  have z := d x hx y hy
  rw [← neg_sub x y,← neg_sub (x 0) (y 0),neg_sq]
  simpa only [spaceSq,PiLp.neg_apply,neg_sq] using z

theorem swap_odd (s : SYM T) {W : T.L} (p : T.par W = -W) (V : T.L)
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

#print axioms SpacetimeMixing.part
#print axioms SpacetimeMixing.parts
#print axioms SpacetimeMixing.even_part
#print axioms SpacetimeMixing.odd_part
#print axioms SpacetimeMixing.swap_even
#print axioms SpacetimeMixing.swap_odd
end SpacetimeMixing
