import Response

/-! Covariant energy and mode mass on arrays of lattice sites.
All energies are unnormalized complex Hilbert squares. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open Opening1655 Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Array1655

section Form
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem seven (W : WilsonFrame I) : ‖W.H‖ ≤ 7 := by
  have step (i) : ‖1-W.inc i‖ ≤ 1 := by
    have x : star (1-W.inc i) * (1-W.inc i) = 1 := by
      rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,W.self_inc]
      abel
    have g := congrArg norm x
    rw [CStarRing.norm_star_mul_self,norm_one] at g
    nlinarith
  have rep : W.H0 = (3:ℝ) • (1:Op I) - ∑ i, (1-W.inc i) := by
    rw [WilsonFrame.H0,Fin.sum_univ_four,Fin.sum_univ_four]
    module
  rw [WilsonFrame.H,rep]
  refine (norm_mul_le _ _).trans ?_
  rw [W.chir_norm,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_one,Real.norm_of_nonneg (by norm_num)]
  have x := norm_sum_le_of_le univ (n := fun _ => (1:ℝ)) fun i _ => step i
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at x
  rw [Fin.sum_univ_four]
  linarith

def modulus (W : WilsonFrame I) := polarity W.H * W.H

theorem sign_commutes (W : WilsonFrame I) (s : Safe W.H) :
    W.H * polarity W.H = polarity W.H * W.H := by
  obtain ⟨U,d,h⟩ := spectral_exists _ s.self
  rw [h] at s ⊢
  rw [polarity_spectral _ _ s,spectral_mul,spectral_mul,mul_comm d]

theorem modulus_self (W : WilsonFrame I) (s : Safe W.H) : IsSelfAdjoint (modulus W) := by
  rw [isSelfAdjoint_iff,modulus,star_mul,s.self.star_eq,s.polar_star.star_eq,sign_commutes W s]

theorem modulus_upper (W : WilsonFrame I) (s : Safe W.H) :
    modulus W ≤ (7:ℝ) • (1:Op I) := by
  have u : polarity W.H ∈ unitary (Op I) := by
    constructor <;> rw [s.polar_star.star_eq,s.polar_square]
  refine (op_le_norm_one (modulus_self W s)).trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  unfold modulus
  refine (norm_mul_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary u,one_mul]
  exact seven W

theorem modulus_lower (W : WilsonFrame I) (s : Safe W.H) (r : ℝ) (hr : r ≤ 1)
    (gap : r • (1:Op I) ≤ W.H^2) : r • (1:Op I) ≤ modulus W := by
  obtain ⟨U,d,h⟩ := spectral_exists _ s.self
  rw [h] at s
  rw [h,← spectral_one U,spectral_pow,spectral_smul,spectral_le] at gap
  rw [modulus,h,polarity_spectral _ _ s,spectral_mul,← spectral_one U,
    spectral_smul,spectral_le]
  intro i
  have g : r ≤ d i^2 := by simpa using gap i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,Pi.mul_apply,signRoles]
  split <;> nlinarith

theorem polar_form (W : WilsonFrame I) (s : Safe W.H) :
    (4:ℝ) • (W.overlap * modulus W * star W.overlap) =
      modulus W + W.chir * modulus W * W.chir + W.H0 + star W.H0 := by
  let V := W.chir * polarity W.H
  have left : V * modulus W = W.H0 := by
    unfold V modulus
    rw [← mul_assoc,mul_assoc W.chir,s.polar_square,mul_one,WilsonFrame.H,
      ← mul_assoc,W.chirSq,one_mul]
  have right : modulus W * star V = star W.H0 := by
    rw [← left,star_mul V,(modulus_self W s).star_eq]
  have middle : W.H0 * star V = W.chir * modulus W * W.chir := by
    have e : W.H0 = W.chir * W.H := by rw [WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]
    rw [e,show star V = polarity W.H * W.chir by
      rw [show V = W.chir * polarity W.H from rfl,star_mul,W.chirSA.star_eq,s.polar_star.star_eq]]
    rw [modulus,← sign_commutes W s,mul_assoc,mul_assoc,mul_assoc]
  change (4:ℝ) • (((1/2:ℝ) • (1+V)) * modulus W * star ((1/2:ℝ) • (1+V))) = _
  rw [star_smul,star_trivial,star_add,star_one,Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,add_mul,one_mul,left,
    mul_add,mul_one,add_mul,right,middle]
  module

omit [Nonempty I] in
theorem gradient_id (W : WilsonFrame I) :
    ∑ i, star (1-W.T i) * (1-W.T i) = (2:ℝ) • (1:Op I) + W.H0 + star W.H0 := by
  have e (i : Fin 4) : star (1-W.T i) * (1-W.T i) = W.inc i + star (W.inc i) := by
    rw [W.star_inc,WilsonFrame.inc,W.lap_factor]
    module
  simp only [e,WilsonFrame.H0,star_add,star_neg,star_one,star_sum,sum_add_distrib]
  module

theorem gradient_op (W : WilsonFrame I) (s : Safe W.H) {ε : ℝ} (he : 0 ≤ ε)
    (gap : (1-30*ε) • (1:Op I) ≤ W.H^2) :
    ∑ i, star (1-W.T i) * (1-W.T i) ≤
      (28:ℝ) • (star W.overlap * W.overlap) + (60*ε) • (1:Op I) := by
  have L := modulus_lower W s (1-30*ε) (by linarith) gap
  have T := star_right_conjugate_le_conjugate L W.chir
  rw [W.chirSA.star_eq,Algebra.mul_smul_comm,mul_one,Algebra.smul_mul_assoc,W.chirSq] at T
  have B := star_right_conjugate_le_conjugate (modulus_upper W s) W.overlap
  rw [Algebra.mul_smul_comm,mul_one,Algebra.smul_mul_assoc,← frame_normal W s] at B
  have b := smul_le_smul_of_nonneg_left B (by norm_num : (0:ℝ) ≤ 4)
  rw [polar_form W s] at b
  have h := (add_le_add (add_le_add (add_le_add L T) (le_refl W.H0)) (le_refl (star W.H0))).trans b
  rw [gradient_id]
  convert add_le_add h (le_refl ((60*ε) • (1:Op I))) using 1 <;> module

omit [Nonempty I] [DecidableEq I] in
theorem gram (A : Op I) (v : I → ℂ) : (star v ⬝ᵥ (star A*A) *ᵥ v).re = energy (A *ᵥ v) := by
  rw [energy_dot,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  rfl

open scoped ComplexOrder in
theorem gradient (W : WilsonFrame I) (s : Safe W.H) {ε : ℝ} (he : 0 ≤ ε)
    (gap : (1-30*ε) • (1:Op I) ≤ W.H^2) (v : I → ℂ) :
    ∑ i, energy (v - W.T i *ᵥ v) ≤ 28*energy (W.overlap *ᵥ v) + 60*ε*energy v := by
  have h := (Matrix.le_iff.mp (gradient_op W s he gap)).dotProduct_mulVec_nonneg v
  have b := (Complex.nonneg_iff.mp h).1
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg,Matrix.sum_mulVec,
    dotProduct_sum,Complex.re_sum,Matrix.add_mulVec,dotProduct_add,Complex.add_re,
    Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_smul,
    Complex.smul_re,Complex.smul_re,Matrix.one_mulVec] at b
  simp only [gram,Matrix.sub_mulVec,Matrix.one_mulVec,smul_eq_mul,← energy_dot] at b
  exact b

end Form

section Length
variable {I : Type} [Fintype I]

def len (v : I → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ I)‖

theorem len_sq (v : I → ℂ) : len v ^ 2 = energy v := by
  rw [len,EuclideanSpace.norm_sq_eq]
  simp only [energy,q,Complex.sq_norm]

theorem len_nn (v : I → ℂ) : 0 ≤ len v := norm_nonneg _

theorem len_add (v w : I → ℂ) : len (v+w) ≤ len v + len w := by
  unfold len
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem len_unitary [DecidableEq I] (U : UNI I) (v : I → ℂ) : len (U.val *ᵥ v) = len v := by
  have e := energy_unitary U v
  rw [← len_sq,← len_sq] at e
  nlinarith [len_nn (U.val *ᵥ v),len_nn v]

theorem energy_split (v w : I → ℂ) : energy v ≤ 2*energy w + 2*energy (v-w) := by
  have h := len_add w (v-w)
  rw [add_sub_cancel] at h
  rw [← len_sq,← len_sq,← len_sq]
  nlinarith [pow_le_pow_left₀ (len_nn _) h 2,sq_nonneg (len w-len (v-w))]

end Length

variable {N : Side}

def site (v : Model N → ℂ) (x : Site N) : SpinIdx × Slot → ℂ := fun j => v (x,j)

def mass (v : Model N → ℂ) (x : Site N) := energy (site v x)

theorem mass_nn (v : Model N → ℂ) (x : Site N) : 0 ≤ mass v x := by
  rw [mass,← len_sq]
  exact sq_nonneg _

theorem sum_mass (v : Model N → ℂ) : ∑ x, mass v x = energy v := by
  rw [energy,Fintype.sum_prod_type]
  rfl

theorem shift_mass (U : Bkg N) (i : Axis) (v : Model N → ℂ) (x : Site N) :
    mass ((rotated axes U).T i *ᵥ v) x = mass v (advance i x) := by
  let A : UNI (SpinIdx × Slot) := ⟨_,hop_mem (rotateMatter axes) U (seams N) i x⟩
  have e : site ((rotated axes U).T i *ᵥ v) x = A.val *ᵥ site v (advance i x) := by
    funext j
    change (jump (advance i) (hop (rotateMatter axes) U (seams N) i) *ᵥ v) (x,j) = _
    rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_eq_single (advance i x)]
    · simp [jump_apply,A,site,Matrix.mulVec,dotProduct]
    · intro y _ hy
      simp [jump_apply,Ne.symm hy]
    · simp
  rw [mass,e,energy_unitary]
  rfl

def walk : List Axis → Equiv.Perm (Site N)
  | [] => Equiv.refl _
  | i::a => (advance i).trans (walk a)

def move (U : Bkg N) (v : Model N → ℂ) : List Axis → Model N → ℂ
  | [] => v
  | i::a => (rotated axes U).T i *ᵥ move U v a

theorem move_mass (U : Bkg N) (v : Model N → ℂ) (a : List Axis) (x : Site N) :
    mass (move U v a) x = mass v (walk a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih =>
    rw [move,shift_mass,ih]
    rfl

theorem path_le (U : Bkg N) (v : Model N → ℂ) (B : ℝ)
    (h : ∀ i, energy (v - (rotated axes U).T i *ᵥ v) ≤ B) (a : List Axis) :
    len (v - move U v a) ≤ a.length * Real.sqrt B := by
  induction a with
  | nil => simp [move,len]
  | cons i a ih =>
    let W := rotated axes U
    have one : len (v-W.T i *ᵥ v) ≤ Real.sqrt B :=
      Real.le_sqrt_of_sq_le (by rw [len_sq]; exact h i)
    rw [move,show v - W.T i *ᵥ move U v a = (v-W.T i *ᵥ v)+W.T i *ᵥ (v-move U v a) by
      rw [Matrix.mulVec_sub]; abel]
    refine (len_add _ _).trans ?_
    have e := len_unitary (⟨_,W.shiftU i⟩ : UNI _) (v-move U v a)
    change len (W.T i *ᵥ _) = _ at e
    rw [e,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

def onSet (v : Model N → ℂ) (A : Finset (Site N)) : ℝ := ∑ x ∈ A, mass v x

theorem one_path (U : Bkg N) (v : Model N → ℂ) (B : ℝ)
    (h : ∀ i, energy (v - (rotated axes U).T i *ᵥ v) ≤ B)
    (A : Finset (Site N)) (a : List Axis) (R : ℝ) (bound : a.length ≤ R) :
    onSet v A ≤ 2*onSet v (A.map (walk a).toEmbedding) + 2*(R^2*B) := by
  have bn : 0 ≤ B := le_trans (by rw [←len_sq]; exact sq_nonneg _) (h 0)
  have err : energy (v-move U v a) ≤ R^2*B := by
    have z := (path_le U v B h a).trans (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg B))
    have d := pow_le_pow_left₀ (len_nn _) z 2
    rwa [len_sq,mul_pow,Real.sq_sqrt bn] at d
  have sub : onSet (v-move U v a) A ≤ R^2*B := by
    refine le_trans ?_ err
    rw [← sum_mass]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => mass_nn _ x)
  calc
    _ ≤ ∑ x ∈ A, (2*mass (move U v a) x + 2*mass (v-move U v a) x) :=
      sum_le_sum fun x _ => energy_split (site v x) (site (move U v a) x)
    _ ≤ _ := by
      unfold onSet
      rw [sum_add_distrib,← mul_sum,← mul_sum,Finset.sum_map]
      simp only [move_mass,Equiv.coe_toEmbedding]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sub (by norm_num))

variable {F : Type} [Fintype F]

def Cover (A : Finset (Site N)) (P : F → List Axis) (m : ℕ) : Prop :=
  ∀ x, (univ.filter fun f => x ∈ A.map (walk (P f)).toEmbedding).card ≤ m

theorem cover_mass (v : Model N → ℂ) (A : Finset (Site N)) (P : F → List Axis)
    (m : ℕ) (hits : Cover A P m) :
    ∑ f, onSet v (A.map (walk (P f)).toEmbedding) ≤ m * energy v := by
  have changeSum (S : Finset (Site N)) :
      onSet v S = ∑ x, if x ∈ S then mass v x else 0 := by
    rw [← sum_filter]
    simp [onSet]
  simp_rw [changeSum]
  rw [sum_comm,←sum_mass,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits x) (mass_nn _ _)

/-- An arbitrary family of positive-axis paths with bounded site congestion. -/
theorem path_array (U : Bkg N) (v : Model N → ℂ) (B : ℝ)
    (h : ∀ i, energy (v - (rotated axes U).T i *ᵥ v) ≤ B)
    (A : Finset (Site N)) (P : F → List Axis) (m : ℕ) (hits : Cover A P m)
    (R : ℝ) (bound : ∀ f, (P f).length ≤ R) :
    Fintype.card F * onSet v A ≤ 2*(m * energy v) + Fintype.card F * (2*(R^2*B)) := by
  have z := sum_le_sum (s := univ) (fun f _ => one_path U v B h A (P f) R (bound f))
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul] at z
  exact z.trans (add_le_add (mul_le_mul_of_nonneg_left (cover_mass v A P m hits)
    (by norm_num)) le_rfl)

theorem pauli_gradient (U : Bkg N) (ε : ℝ) (he : 0 ≤ ε)
    (upper : ε ≤ 1/60) (cap : PlaqBound matter U ε) (v : Model N → ℂ) :
    ∑ i, energy (v - (rotated axes U).T i *ᵥ v) ≤
      28*energy ((rotated axes U).overlap *ᵥ v) + 60*ε*energy v := by
  have safe := pauli_safe U (fun x i j h => (cap x i j h).trans upper)
  have c : PlaqBound (rotateMatter axes) U ε := by
    intro x i j h
    rw [rotate_norm]
    exact cap x i j h
  exact gradient _ safe he ((rotated axes U).gap (e := ε)
    (fun i j ij => shiftNear _ U (seams N) i j ij.ne he c)) v

/-- Uniform adjoint face cap. The trial may be any vector in the low band,
including a zero mode. The zero vector and the empty family are allowed. -/
theorem pauli_array (U : Bkg N) (ε : ℝ) (he : 0 ≤ ε)
    (upper : ε ≤ 1/60) (cap : PlaqBound matter U ε) (v : Model N → ℂ)
    (t : ℝ) (low : energy ((rotated axes U).overlap *ᵥ v) ≤ t^2 * energy v)
    (A : Finset (Site N)) (P : F → List Axis) (m : ℕ) (hits : Cover A P m)
    (R : ℝ) (bound : ∀ f, (P f).length ≤ R) :
    Fintype.card F * onSet v A ≤
      (2*m + 2*Fintype.card F * R^2 * (28*t^2 + 60*ε)) * energy v := by
  have h (i) : energy (v - (rotated axes U).T i *ᵥ v) ≤ (28*t^2 + 60*ε) * energy v := by
    refine le_trans ?_ ((pauli_gradient U ε he upper cap v).trans ?_)
    · exact single_le_sum (f := fun i => energy (v - (rotated axes U).T i *ᵥ v))
        (fun j _ => by rw [← len_sq]; exact sq_nonneg _) (mem_univ i)
    · linarith
  exact (path_array U v _ h A P m hits R bound).trans_eq (by ring)

section Local
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

open scoped ComplexOrder in
omit [Nonempty I] in
theorem square_compare (A B : Op I) (ha : IsSelfAdjoint A) (hb : 0 ≤ B)
    (h : A^2 ≤ B^2) : A ≤ B := by
  obtain ⟨U,d,e⟩ := spectral_exists _ ((IsSelfAdjoint.of_nonneg hb).sub ha)
  have pos : 0 ≤ B*(B-A)+(B-A)*B-(B-A)*(B-A) := by
    convert sub_nonneg.mpr h using 1
    noncomm_ring
  have t := twist_mono (star U) pos
  rw [e,spectral,map_zero,map_sub,map_add,map_mul,map_mul,map_mul,twist_inv] at t
  have u := twist_mono (star U) hb
  rw [map_zero] at u
  rw [← sub_nonneg,e,← spectral_zero U,spectral_le]
  intro i
  have z := (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp t).diag_nonneg
    (i := i))).1
  have w := (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp u).diag_nonneg
    (i := i))).1
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq, Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at z
  change 0 ≤ d i
  by_contra! neg
  nlinarith [mul_nonpos_of_nonneg_of_nonpos w neg.le]

omit [Nonempty I] in
theorem positive_contraction (A : Op I) (ha : 0 ≤ A) (h : A ≤ 1) : A^2 ≤ A := by
  obtain ⟨U,d,e⟩ := spectral_exists _ (IsSelfAdjoint.of_nonneg ha)
  rw [e,← spectral_zero U,spectral_le] at ha
  rw [e,← spectral_one U,spectral_le] at h
  rw [e,spectral_pow,spectral_le]
  intro i
  have a : 0 ≤ d i := ha i
  have b : d i ≤ 1 := h i
  simp only [Pi.pow_apply]
  nlinarith

theorem local_modulus (W : WilsonFrame I) (s : Safe W.H) (A : Op I)
    (ha : 0 ≤ A) (a1 : A ≤ 1) (lower : A ≤ W.H^2) : A ≤ modulus W := by
  have zn : 0 ≤ modulus W := by
    have h := modulus_lower W s 0 (by norm_num) (by
      rw [zero_smul,sq]
      simpa only [s.self.star_eq] using mul_star_self_nonneg W.H)
    simpa using h
  apply square_compare _ _ (IsSelfAdjoint.of_nonneg ha) zn
  rw [modulus,sq (polarity _ * _),mul_assoc,← mul_assoc W.H,sign_commutes W s,
    ← mul_assoc,← mul_assoc,s.polar_square,one_mul,← sq]
  exact (positive_contraction A ha a1).trans lower

/-- Local potentials need only lower-bound the Wilson square, even when
the potential does not commute with the Hermitian Wilson operator. -/
theorem local_gradient_op (W : WilsonFrame I) (s : Safe W.H) (V : Op I)
    (vp : 0 ≤ V) (v1 : V ≤ 1) (vc : W.chir * V * W.chir = V)
    (floor : 1-V ≤ W.H^2) :
    ∑ i, star (1-W.T i) * (1-W.T i) ≤
      (28:ℝ) • (star W.overlap * W.overlap) + (2:ℝ) • V := by
  have L := local_modulus W s (1-V) (sub_nonneg.mpr v1) (sub_le_self _ vp) floor
  have T := star_right_conjugate_le_conjugate L W.chir
  rw [W.chirSA.star_eq,mul_sub,mul_one,sub_mul,W.chirSq,vc] at T
  have B := star_right_conjugate_le_conjugate (modulus_upper W s) W.overlap
  rw [Algebra.mul_smul_comm,mul_one,Algebra.smul_mul_assoc,← frame_normal W s] at B
  have b := smul_le_smul_of_nonneg_left B (by norm_num : (0:ℝ) ≤ 4)
  rw [polar_form W s] at b
  have h := (add_le_add (add_le_add (add_le_add L T) (le_refl W.H0)) (le_refl (star W.H0))).trans b
  rw [gradient_id]
  convert add_le_add h (le_refl ((2:ℝ) • V)) using 1 <;> module

open scoped ComplexOrder in
theorem local_gradient (W : WilsonFrame I) (s : Safe W.H) (V : Op I)
    (vp : 0 ≤ V) (v1 : V ≤ 1) (vc : W.chir * V * W.chir = V)
    (floor : 1-V ≤ W.H^2) (v : I → ℂ) :
    ∑ i, energy (v - W.T i *ᵥ v) ≤
      28*energy (W.overlap *ᵥ v) + 2*(star v ⬝ᵥ V *ᵥ v).re := by
  have h := (Matrix.le_iff.mp (local_gradient_op W s V vp v1 vc floor)).dotProduct_mulVec_nonneg v
  have b := (Complex.nonneg_iff.mp h).1
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg,Matrix.sum_mulVec,
    dotProduct_sum,Complex.re_sum,Matrix.add_mulVec,dotProduct_add,Complex.add_re,
    Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_smul,
    Complex.smul_re,Complex.smul_re] at b
  simp only [gram,Matrix.sub_mulVec,Matrix.one_mulVec,smul_eq_mul] at b
  exact b

end Local
def potential (p : Site N → ℝ) : Op (Model N) :=
  Matrix.diagonal fun i => (p i.1 : ℂ)

theorem potential_chir (U : Bkg N) (p : Site N → ℝ) :
    (rotated axes U).chir * potential p * (rotated axes U).chir = potential p := by
  let W := rotated axes U
  have c : W.chir * potential p = potential p * W.chir := by
    ext i j
    rw [potential,Matrix.mul_diagonal,Matrix.diagonal_mul]
    change spin N Slot grading i j * _ = _ * spin N Slot grading i j
    rw [spin,jump_apply]
    by_cases h : i.1 = j.1
    · rw [h,mul_comm]
    · simp [h]
  change W.chir * potential p * W.chir = _
  rw [c,mul_assoc,W.chirSq,mul_one]

theorem potential_mass (p : Site N → ℝ) (v : Model N → ℂ) :
    (star v ⬝ᵥ potential p *ᵥ v).re = ∑ x, p x * mass v x := by
  rw [dotProduct,Complex.re_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mass,energy_dot,dotProduct,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [potential,Matrix.mulVec_diagonal,←mul_assoc,mul_comm _ (p x : ℂ),mul_assoc,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem potential_bounds (p : Site N → ℝ) (p0 : ∀ x, 0 ≤ p x) (p1 : ∀ x, p x ≤ 1) :
    0 ≤ potential p ∧ potential p ≤ 1 := by
  have e : potential p = spectral (1 : UNI (Model N)) (fun i => p i.1) := by
    simp [potential,spectral,twist_formula]
  rw [e,← spectral_zero (1 : UNI (Model N)),← spectral_one (1 : UNI (Model N)),
    spectral_le,spectral_le]
  exact ⟨fun i => p0 i.1,fun i => p1 i.1⟩

/-- Local version with the Wilson-square lower bound supplied as a hypothesis. -/
theorem weighted_array (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (p : Site N → ℝ) (p0 : ∀ x, 0 ≤ p x) (p1 : ∀ x, p x ≤ 1)
    (floor : 1-potential p ≤ (rotated axes U).H^2) (v : Model N → ℂ)
    (A : Finset (Site N)) (P : F → List Axis) (m : ℕ) (hits : Cover A P m)
    (R : ℝ) (bound : ∀ f, (P f).length ≤ R) :
    Fintype.card F * onSet v A ≤ 2*(m * energy v) + Fintype.card F * (2*(R^2*
      (28*energy ((rotated axes U).overlap *ᵥ v) + 2*∑ x, p x * mass v x))) := by
  obtain ⟨lo,hi⟩ := potential_bounds p p0 p1
  have g := local_gradient _ (pauli_safe U cap) _ lo hi (potential_chir U p) floor v
  rw [potential_mass] at g
  refine path_array U v _ (fun i => le_trans ?_ g) A P m hits R bound
  exact single_le_sum (f := fun i => energy (v - (rotated axes U).T i *ᵥ v))
    (fun j _ => by rw [← len_sq]; exact sq_nonneg _) (mem_univ i)

end Array1655
