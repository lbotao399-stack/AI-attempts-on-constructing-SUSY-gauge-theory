import LocalEntry

/-!
# Complex polarization with the original order of the four slots
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

def between (l r : State n) (x y : Fields n) :=
  ⟪l,insertField x (insertField (gridJ physicalJ y) r)⟫_ℂ

def splitRead (l r : State n) (x y z w : Fields n) :=
  between l (insertField z (insertField (gridJ physicalJ w) r)) x y

theorem split_diagonal (l r : State n) (x z : Fields n) :
    (splitRead l r x x z z).re = response l r x z := rfl

theorem split_modulus (a : Roster (physicalPlus n) m) (b : Roster P k)
    (x z : Fields n) : ‖splitRead a.ket b.ket x x z z‖ = response a.ket b.ket x z := by
  have h := bare_sign a.toBare ((b.add z).add x) a.orth
  rw [bare_front,bare_front] at h
  exact (congrArg Complex.re h).symm

theorem split_move (l r : State n) (x y z : Fields n) :
    splitRead l r x x y z = splitRead l r y z x x := by
  change ⟪l,createPair x (insertField y (insertField (gridJ physicalJ z) r))⟫_ℂ = _
  rw [pair_insert,pair_insert]
  rfl

theorem between_sum (l r : State n) (x y : Fields n) (c : ℂ) :
    between l r (x+c • y) (x+c • y) = between l r x x + conj c * between l r x y +
      c * between l r y x + (c * conj c) * between l r y y := by
  simp only [between,partner_add,partner_smul,insert_add,insert_scale,map_add,map_smul,
    inner_add_right,inner_smul_right]
  ring

theorem between_extract (l r : State n) (x y : Fields n) :
    4 * between l r x y =
    (between l r (x+y) (x+y) - between l r (x-y) (x-y)) +
    Complex.I * (between l r (x+Complex.I • y) (x+Complex.I • y) -
      between l r (x+(-Complex.I) • y) (x+(-Complex.I) • y)) := by
  have h := between_sum l r x y 1
  have e := between_sum l r x y (-1)
  simp only [one_smul,neg_smul,←sub_eq_add_neg] at h e
  rw [h,e,between_sum,between_sum]
  simp only [map_neg,map_one,Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.split_diagonal
#print axioms XuGap.MagneticGrid.Centered.split_modulus
#print axioms XuGap.MagneticGrid.Centered.split_move
#print axioms XuGap.MagneticGrid.Centered.between_sum
#print axioms XuGap.MagneticGrid.Centered.between_extract

/-!
# A four-site reading at the exact original calibrated source mass
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

def crossPair (l r : State n) (x y z : Fields n) : ℝ :=
  (response l r x z + response l r y z) / 2

theorem between_norm (l r : State n) (G : Fields n → ℝ)
    (diag : ∀ u, ‖between l r u u‖ ≤ G u)
    (par : ∀ x y, G (x+y)+G (x-y) = 2 * (G x + G y))
    (phase : ∀ y, G (Complex.I • y) = G y) (x y : Fields n) :
    ‖between l r x y‖ ≤ G x + G y := by
  have p (v : Fields n) :
      ‖between l r (x+v) (x+v) - between l r (x-v) (x-v)‖ ≤ 2 * (G x + G v) :=
    (norm_sub_le _ _).trans ((add_le_add (diag _) (diag _)).trans_eq (par x v))
  have w := congrArg norm (between_extract l r x y)
  rw [neg_smul,←sub_eq_add_neg,norm_mul] at w
  have e := w.le.trans (norm_add_le _ _)
  rw [norm_mul,Complex.norm_I,one_mul] at e
  have f := e.trans (add_le_add (p y) (p (Complex.I • y)))
  rw [phase] at f
  norm_num at f
  linarith only [f]

theorem price_parallelogram (l r : State n) (x y z : Fields n) :
    response l r (x+y) z + response l r (x-y) z =
      2 * (response l r x z + response l r y z) := by
  unfold response
  rw [←Complex.add_re,←inner_add_right,pair_parallelogram]
  simp only [two_smul,inner_add_right,Complex.add_re]
  ring

theorem price_phase (l r : State n) (y z : Fields n) :
    response l r (Complex.I • y) z = response l r y z := by
  simpa using response_line l r y z Complex.I 0


theorem positive_between (l r : State n) (pos : ∀ t, between l r t t = (‖between l r t t‖:ℂ))
    (x y : Fields n) :
    ‖between l r x y‖ ≤ ((between l r x x).re + (between l r y y).re)/2 := by
  have nn (u) : 0 ≤ (between l r u u).re := by rw [pos,Complex.ofReal_re]; exact norm_nonneg _
  by_cases h : between l r x y = 0
  · rw [h,norm_zero]
    exact div_nonneg (add_nonneg (nn _) (nn _)) (by norm_num)
  let c := between l r x y / (‖between l r x y‖:ℂ)
  have cn : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [c,norm_div,h]
  have s : conj c * between l r x y = (‖between l r x y‖:ℂ) := by
    change conj (between l r x y / (‖between l r x y‖:ℂ)) * between l r x y = _
    rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by
        exact_mod_cast (norm_ne_zero_iff.mpr h))]
  have real (u) : (between l r u u).im = 0 := by rw [pos,Complex.ofReal_im]
  have e := real (x+(Complex.I*c) • y)
  rw [between_sum,map_mul,Complex.conj_I,mul_assoc (-Complex.I),s,mul_assoc Complex.I c,
    show Complex.I*c*(-Complex.I*conj c) = 1 by
      rw [show Complex.I*c*(-Complex.I*conj c) = -Complex.I^2*(c*conj c) by ring,
        Complex.I_sq,cn]; norm_num,one_mul] at e
  simp only [Complex.add_im,real,neg_mul,Complex.neg_im,Complex.I_mul_im,
    Complex.ofReal_re] at e
  have f := nn (x+(-c) • y)
  rw [between_sum,map_neg,neg_mul,s,neg_mul,neg_mul_neg,cn,one_mul] at f
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re] at f
  linarith only [e,f]

theorem single_between (a : Roster (physicalPlus n) m) (b : Roster P k)
    (x y z : Fields n) :
    ‖splitRead a.ket b.ket x y z z‖ ≤ crossPair a.ket b.ket x y z := by
  apply positive_between a.ket (createPair z b.ket)
  intro u
  have h := bare_sign a.toBare ((b.add z).add u) a.orth
  rw [bare_front,bare_front] at h
  exact h

theorem split_average (a : Roster (physicalPlus n) m) (b : Roster P k)
    (x y z w : Fields n) :
    ‖splitRead a.ket b.ket x y z w‖ ≤
      (response a.ket b.ket x z + response a.ket b.ket x w +
       response a.ket b.ket y z + response a.ket b.ket y w)/2 := by
  let G := fun i => crossPair a.ket b.ket z w i
  have d (i) : ‖splitRead a.ket b.ket i i z w‖ ≤ G i := by
    rw [split_move]
    exact single_between a b z w i
  have eq (i) : G i = (response a.ket b.ket i z + response a.ket b.ket i w)/2 := by
    rw [response_swap _ _ i z,response_swap _ _ i w]
    rfl
  have p (i j) : G (i+j)+G (i-j) = 2 * (G i + G j) := by
    simp only [eq]
    linarith only [price_parallelogram a.ket b.ket i j z,price_parallelogram a.ket b.ket i j w]
  have t (i) : G (Complex.I • i) = G i := by rw [eq,eq,price_phase,price_phase]
  refine (between_norm a.ket (insertField z (insertField (gridJ physicalJ w) b.ket))
    G d p t x y).trans_eq ?_
  rw [eq,eq]
  ring

variable {φ ψ : Site n → ℝ} {C D c : ℝ}

theorem split_dominate (a : Roster (physicalPlus n) m) (b : Roster P k)
    (p : ∀ i, 0 ≤ φ i) (q : ∀ i, 0 ≤ ψ i)
    (h : localized φ (C*c) x) (i : localized φ (C*c) y)
    (j : localized ψ (D*c) u) (s : localized ψ (D*c) v) :
    ‖splitRead a.ket b.ket x y u v‖ ≤ 2*C*D*(barePair a.ket b.ket φ ψ c).re := by
  have e := add_le_add (add_le_add (add_le_add (two_localized a b p q h j)
    (two_localized a b p q h s)) (two_localized a b p q i j)) (two_localized a b p q i s)
  refine (split_average a b x y u v).trans ((div_le_div_of_nonneg_right e
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  simp only [response_sum_sites a b]
  ring

theorem split_fine [NeZero n] (U : Config n) (p : ∀ i, 0 ≤ φ i) (q : ∀ i, 0 ≤ ψ i)
    (h : localized φ (C*c) x) (i : localized φ (C*c) y)
    (j : localized ψ (D*c) u) (s : localized ψ (D*c) v) :
    ‖splitRead (plusKet n) (fineKet U) x y u v‖ ≤
      2*C*D*(barePair (plusKet n) (fineKet U) φ ψ c).re := by
  obtain ⟨_,a,ea⟩ := plus_choice n
  obtain ⟨_,b,eb⟩ := fine_choice U
  rw [ea,eb]
  exact split_dominate a b p q h i j s

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.between_norm
#print axioms XuGap.MagneticGrid.Centered.price_parallelogram
#print axioms XuGap.MagneticGrid.Centered.price_phase
#print axioms XuGap.MagneticGrid.Centered.positive_between
#print axioms XuGap.MagneticGrid.Centered.single_between
#print axioms XuGap.MagneticGrid.Centered.split_average
#print axioms XuGap.MagneticGrid.Centered.split_dominate
#print axioms XuGap.MagneticGrid.Centered.split_fine
