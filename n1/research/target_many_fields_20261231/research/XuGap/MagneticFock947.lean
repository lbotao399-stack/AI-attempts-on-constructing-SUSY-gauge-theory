import Mathlib

namespace XuGap.MagneticFock947
open scoped BigOperators
noncomputable section

abbrev Occupation (n : ℕ) := Fin n → Bool
abbrev Fock (n : ℕ) := Occupation n → ℂ

/-- Ordered exterior sign, counting occupied modes strictly preceding i. -/
def fermionSign {n : ℕ} (i : Fin n) (o : Occupation n) : ℂ :=
  (-1:ℂ) ^ (∑ j : Fin n, if j < i ∧ o j = true then (1:ℕ) else 0)

theorem fermionSign_update_self {n : ℕ} (i : Fin n)
    (o : Occupation n) (b : Bool) :
    fermionSign i (Function.update o i b) = fermionSign i o := by
  unfold fermionSign
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

theorem fermionSign_mul_self {n : ℕ} (i : Fin n) (o : Occupation n) :
    fermionSign i o * fermionSign i o = 1 := by
  unfold fermionSign
  rw [← mul_pow]
  simp

theorem fermionSign_norm {n : ℕ} (i : Fin n) (o : Occupation n) :
    ‖fermionSign i o‖ = 1 := by
  simp [fermionSign,norm_pow]

def create {n : ℕ} (i : Fin n) (f : Fock n) (o : Occupation n) : ℂ :=
  if o i then fermionSign i o * f (Function.update o i false) else 0

def annihilate {n : ℕ} (i : Fin n) (f : Fock n) (o : Occupation n) : ℂ :=
  if o i then 0 else fermionSign i o * f (Function.update o i true)

theorem create_sq_zero {n : ℕ} (i : Fin n) (f : Fock n) :
    create i (create i f) = 0 := by
  funext o
  cases h : o i <;> simp [create,h]

theorem annihilate_sq_zero {n : ℕ} (i : Fin n) (f : Fock n) :
    annihilate i (annihilate i f) = 0 := by
  funext o
  cases h : o i <;> simp [annihilate,h]

/-- Exact CAR for one occupied mode, with the actual exterior sign. -/
theorem same_mode_car {n : ℕ} (i : Fin n) (f : Fock n) :
    create i (annihilate i f) + annihilate i (create i f) = f := by
  funext o
  cases h : o i
  · have he : Function.update o i false = o := by
      rw [←h, Function.update_eq_self]
    simp [create,annihilate,h,fermionSign_update_self,←mul_assoc,fermionSign_mul_self,he]
  · have he : Function.update o i true = o := by
      rw [←h, Function.update_eq_self]
    simp [create,annihilate,h,fermionSign_update_self,←mul_assoc,fermionSign_mul_self,he]

def toggle {n : ℕ} (i : Fin n) (o : Occupation n) : Occupation n :=
  Function.update o i (!o i)

theorem toggle_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (toggle i) := by
  intro o
  simp [toggle, Function.update_idem, Bool.not_not, Function.update_eq_self]

def toggleEquiv {n : ℕ} (i : Fin n) : Occupation n ≃ Occupation n :=
  (toggle_involutive i).toPerm

/-- Creation on an ordered unit mode is contractive in the exact
occupation-basis squared Hilbert norm, uniformly in the number of modes. -/
theorem create_energy_le {n : ℕ} (i : Fin n) (f : Fock n) :
    (∑ o : Occupation n, ‖create i f o‖^2) ≤ ∑ o : Occupation n, ‖f o‖^2 := by
  calc
    _ ≤ ∑ o : Occupation n, ‖f (toggle i o)‖^2 := by
      apply Finset.sum_le_sum
      intro o ho
      cases h : o i
      · simp [create,h]
      · simp [create,toggle,h,norm_mul,fermionSign_norm]
    _ = _ := Equiv.sum_comp (toggleEquiv i) (fun o => ‖f o‖^2)

/-- Annihilation on an ordered unit mode has the same uniform bound. -/
theorem annihilate_energy_le {n : ℕ} (i : Fin n) (f : Fock n) :
    (∑ o : Occupation n, ‖annihilate i f o‖^2) ≤ ∑ o : Occupation n, ‖f o‖^2 := by
  calc
    _ ≤ ∑ o : Occupation n, ‖f (toggle i o)‖^2 := by
      apply Finset.sum_le_sum
      intro o ho
      cases h : o i
      · simp [annihilate,toggle,h,norm_mul,fermionSign_norm]
      · simp [annihilate,h]
    _ = _ := Equiv.sum_comp (toggleEquiv i) (fun o => ‖f o‖^2)

end
end XuGap.MagneticFock947

#print axioms XuGap.MagneticFock947.fermionSign_update_self
#print axioms XuGap.MagneticFock947.fermionSign_mul_self
#print axioms XuGap.MagneticFock947.fermionSign_norm
#print axioms XuGap.MagneticFock947.create_sq_zero
#print axioms XuGap.MagneticFock947.annihilate_sq_zero
#print axioms XuGap.MagneticFock947.same_mode_car
#print axioms XuGap.MagneticFock947.toggle_involutive
#print axioms XuGap.MagneticFock947.create_energy_le
#print axioms XuGap.MagneticFock947.annihilate_energy_le

namespace XuGap.MagneticFock947
open scoped BigOperators
noncomputable section

/-- Updating a mode not strictly before i leaves its exterior sign unchanged. -/
theorem fermionSign_update_not_lt {n : ℕ} (i j : Fin n)
    (o : Occupation n) (b : Bool) (h : ¬ j < i) :
    fermionSign i (Function.update o j b) = fermionSign i o := by
  unfold fermionSign
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases he : k = j
  · subst k; simp [h]
  · simp [Function.update_of_ne he]

/-- Toggling a strictly earlier mode reverses the exterior sign. -/
theorem fermionSign_flip_lt {n : ℕ} (i j : Fin n)
    (o : Occupation n) (b : Bool) (hlt : j < i) (hb : b ≠ o j) :
    fermionSign i (Function.update o j b) = -fermionSign i o := by
  unfold fermionSign
  let a : Fin n → ℕ := fun k => if k < i ∧ o k = true then 1 else 0
  let d : Fin n → ℕ := fun k => if k < i ∧ Function.update o j b k = true then 1 else 0
  change (-1:ℂ)^(∑ k,d k) = -(-1:ℂ)^(∑ k,a k)
  have hs : ∑ k ∈ Finset.univ.erase j, d k = ∑ k ∈ Finset.univ.erase j, a k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [d,a,Function.update_of_ne hne]
  rw [←Finset.sum_erase_add _ d (Finset.mem_univ j),
      ←Finset.sum_erase_add _ a (Finset.mem_univ j),hs]
  cases ho : o j <;> cases hb' : b <;> simp [ho,hb'] at hb
  · simp [a,d,hlt,ho,hb',pow_succ]
  · simp [a,d,hlt,ho,hb',pow_succ]

/-- Swapping two distinct toggled modes changes the combined sign. -/
theorem fermionSign_swap {n : ℕ} (i j : Fin n) (o : Occupation n)
    (bi bj : Bool) (hij : i ≠ j) (hi : bi ≠ o i) (hj : bj ≠ o j) :
    fermionSign i o * fermionSign j (Function.update o i bi) =
      -(fermionSign j o * fermionSign i (Function.update o j bj)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [fermionSign_flip_lt j i o bi hlt hi,
      fermionSign_update_not_lt i j o bj (not_lt_of_ge hlt.le)]
    ring
  · rw [fermionSign_update_not_lt j i o bi (not_lt_of_ge hgt.le),
      fermionSign_flip_lt i j o bj hgt hj]
    ring

/-- Exact CAR between two distinct creators. -/
theorem distinct_create_car {n : ℕ} (i j : Fin n) (hij : i ≠ j) (f : Fock n) :
    create i (create j f) = -create j (create i f) := by
  funext o
  cases hi : o i <;> cases hj : o j <;>
    simp [create,hi,hj,Function.update_of_ne hij,Function.update_of_ne hij.symm,
      ←mul_assoc]
  have hsig := fermionSign_swap i j o false false hij (by simp [hi]) (by simp [hj])
  rw [hsig,Function.update_comm hij]
  ring

/-- Exact CAR between two distinct removers. -/
theorem distinct_annihilate_car {n : ℕ} (i j : Fin n) (hij : i ≠ j) (f : Fock n) :
    annihilate i (annihilate j f) = -annihilate j (annihilate i f) := by
  funext o
  cases hi : o i <;> cases hj : o j <;>
    simp [annihilate,hi,hj,Function.update_of_ne hij,Function.update_of_ne hij.symm,
      ←mul_assoc]
  have hsig := fermionSign_swap i j o true true hij (by simp [hi]) (by simp [hj])
  rw [hsig,Function.update_comm hij]
  ring

/-- Exact mixed CAR between distinct creator and remover. -/
theorem distinct_mixed_car {n : ℕ} (i j : Fin n) (hij : i ≠ j) (f : Fock n) :
    create i (annihilate j f) = -annihilate j (create i f) := by
  funext o
  cases hi : o i <;> cases hj : o j <;>
    simp [create,annihilate,hi,hj,Function.update_of_ne hij,Function.update_of_ne hij.symm,
      ←mul_assoc]
  have hsig := fermionSign_swap i j o false true hij (by simp [hi]) (by simp [hj])
  rw [hsig,Function.update_comm hij]
  ring

end
end XuGap.MagneticFock947

#print axioms XuGap.MagneticFock947.fermionSign_update_not_lt
#print axioms XuGap.MagneticFock947.fermionSign_flip_lt
#print axioms XuGap.MagneticFock947.fermionSign_swap
#print axioms XuGap.MagneticFock947.distinct_create_car
#print axioms XuGap.MagneticFock947.distinct_annihilate_car
#print axioms XuGap.MagneticFock947.distinct_mixed_car

namespace XuGap.MagneticFock947
open scoped BigOperators
noncomputable section

def occupationInner {n : ℕ} (f g : Fock n) : ℂ :=
  ∑ o : Occupation n, star (f o) * g o

theorem fermionSign_star {n : ℕ} (i : Fin n) (o : Occupation n) :
    star (fermionSign i o) = fermionSign i o := by simp [fermionSign]

theorem create_annihilate_adjoint {n : ℕ} (i : Fin n) (f g : Fock n) :
    occupationInner (create i f) g = occupationInner f (annihilate i g) := by
  unfold occupationInner
  rw [← Equiv.sum_comp (toggleEquiv i)
    (fun o => star (create i f o) * g o)]
  apply Finset.sum_congr rfl
  intro o ho
  change star (create i f (toggle i o)) * g (toggle i o) =
    star (f o) * annihilate i g o
  cases h : o i
  · have he : Function.update o i false = o := by
      rw [←h,Function.update_eq_self]
    simp [create,annihilate,toggle,h,fermionSign_update_self,
      fermionSign_star,he]
    ring
  · simp [create,annihilate,toggle,h,fermionSign_update_self]

theorem annihilate_create_adjoint {n : ℕ} (i : Fin n) (f g : Fock n) :
    occupationInner (annihilate i f) g = occupationInner f (create i g) := by
  have h := congrArg star (create_annihilate_adjoint i g f)
  unfold occupationInner at *
  simp only [star_sum,star_mul,star_star] at h
  simpa only [mul_comm] using h.symm

end
end XuGap.MagneticFock947

#print axioms XuGap.MagneticFock947.fermionSign_star
#print axioms XuGap.MagneticFock947.create_annihilate_adjoint
#print axioms XuGap.MagneticFock947.annihilate_create_adjoint

namespace XuGap.MagneticFock947
open scoped BigOperators
noncomputable section

def createLinear {n : ℕ} (i : Fin n) : Fock n →ₗ[ℂ] Fock n where
  toFun := create i
  map_add' f g := by
    funext o
    cases h : o i <;> simp [create,h,mul_add]
  map_smul' c f := by
    funext o
    cases h : o i <;> simp [create,h,mul_left_comm]

def annihilateLinear {n : ℕ} (i : Fin n) : Fock n →ₗ[ℂ] Fock n where
  toFun := annihilate i
  map_add' f g := by
    funext o
    cases h : o i <;> simp [annihilate,h,mul_add]
  map_smul' c f := by
    funext o
    cases h : o i <;> simp [annihilate,h,mul_left_comm]

def createVec {n : ℕ} (v : Fin n → ℂ) : Fock n →ₗ[ℂ] Fock n :=
  ∑ i, v i • createLinear i

def annihilateVec {n : ℕ} (v : Fin n → ℂ) : Fock n →ₗ[ℂ] Fock n :=
  ∑ i, star (v i) • annihilateLinear i

theorem mode_car_linear {n : ℕ} (i j : Fin n) :
    annihilateLinear j * createLinear i + createLinear i * annihilateLinear j =
      if i = j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    apply LinearMap.ext
    intro f
    change annihilate i (create i f)+create i (annihilate i f)=f
    rw [add_comm,same_mode_car]
  · rw [if_neg h]
    apply LinearMap.ext
    intro f
    change annihilate j (create i f)+create i (annihilate j f)=0
    rw [distinct_mixed_car i j h]
    exact add_neg_cancel _

/-- Exact finite CAR for creation by an arbitrary one-particle vector. -/
theorem vector_car {n : ℕ} (v : Fin n → ℂ) :
    annihilateVec v * createVec v + createVec v * annihilateVec v =
      (∑ i, star (v i)*v i) • (1 : Fock n →ₗ[ℂ] Fock n) := by
  unfold annihilateVec createVec
  simp only [Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (f := fun i j => (v i * star (v j)) •
    (annihilateLinear j * createLinear i))]
  simp_rw [mul_comm (v _) (star (v _))]
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib, ←smul_add, mode_car_linear]
  simp [smul_ite, Finset.sum_smul]

end
end XuGap.MagneticFock947

#print axioms XuGap.MagneticFock947.mode_car_linear
#print axioms XuGap.MagneticFock947.vector_car

namespace XuGap.MagneticFock947
open scoped BigOperators
noncomputable section

theorem occupationInner_add_right {n : ℕ} (f g h : Fock n) :
    occupationInner f (g+h) = occupationInner f g + occupationInner f h := by
  simp [occupationInner, mul_add, Finset.sum_add_distrib]

theorem occupationInner_smul_right {n : ℕ} (f g : Fock n) (c : ℂ) :
    occupationInner f (c • g) = c * occupationInner f g := by
  simp [occupationInner, Finset.mul_sum, mul_left_comm]

theorem occupationInner_smul_left {n : ℕ} (f g : Fock n) (c : ℂ) :
    occupationInner (c • f) g = star c * occupationInner f g := by
  simp [occupationInner, Finset.mul_sum, mul_left_comm,mul_assoc]

theorem occupationInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fock n) (g : Fock n) :
    occupationInner (∑ i ∈ s, f i) g = ∑ i ∈ s, occupationInner (f i) g := by
  unfold occupationInner
  simp only [Finset.sum_apply,star_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem occupationInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : Fock n) (g : ι → Fock n) :
    occupationInner f (∑ i ∈ s, g i) = ∑ i ∈ s, occupationInner f (g i) := by
  unfold occupationInner
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem createVec_adjoint {n : ℕ} (v : Fin n → ℂ) (f g : Fock n) :
    occupationInner (createVec v f) g = occupationInner f (annihilateVec v g) := by
  unfold createVec annihilateVec
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,occupationInner_sum_left,
    occupationInner_sum_right,occupationInner_smul_left,occupationInner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  change star (v i)*occupationInner (create i f) g =
    star (v i)*occupationInner f (annihilate i g)
  rw [create_annihilate_adjoint]

theorem annihilateVec_adjoint {n : ℕ} (v : Fin n → ℂ) (f g : Fock n) :
    occupationInner (annihilateVec v f) g = occupationInner f (createVec v g) := by
  unfold createVec annihilateVec
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,occupationInner_sum_left,
    occupationInner_sum_right,occupationInner_smul_left,occupationInner_smul_right,star_star]
  apply Finset.sum_congr rfl
  intro i hi
  change v i*occupationInner (annihilate i f) g =
    v i*occupationInner f (create i g)
  rw [annihilate_create_adjoint]

def energy {n : ℕ} (f : Fock n) : ℝ := ∑ o : Occupation n, ‖f o‖^2
def particleEnergy {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ i, ‖v i‖^2

theorem energy_nonneg {n : ℕ} (f : Fock n) : 0 ≤ energy f := by
  unfold energy; positivity

theorem energy_eq_inner {n : ℕ} (f : Fock n) :
    (energy f : ℂ) = occupationInner f f := by
  unfold energy occupationInner
  push_cast
  apply Finset.sum_congr rfl
  intro o ho
  rw [←Complex.ofReal_pow,← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

theorem particleEnergy_eq {n : ℕ} (v : Fin n → ℂ) :
    (particleEnergy v : ℂ) = ∑ i, star (v i) * v i := by
  unfold particleEnergy
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rfl

/-- Exact arbitrary-vector energy identity. No factor depending on the
number of occupied or unoccupied modes appears. -/
theorem vector_car_energy {n : ℕ} (v : Fin n → ℂ) (f : Fock n) :
    energy (createVec v f) + energy (annihilateVec v f) =
      particleEnergy v * energy f := by
  have hC := createVec_adjoint v f (createVec v f)
  have hA := annihilateVec_adjoint v f (annihilateVec v f)
  rw [←energy_eq_inner] at hC hA
  have hsum := congrArg (fun T : Fock n →ₗ[ℂ] Fock n => T f) (vector_car v)
  change annihilateVec v (createVec v f) + createVec v (annihilateVec v f) =
    (∑ i, star (v i)*v i) • f at hsum
  have he : ((energy (createVec v f)+energy (annihilateVec v f) : ℝ) : ℂ) =
      (particleEnergy v * energy f : ℝ) := by
    push_cast
    rw [hC,hA,←occupationInner_add_right,hsum,occupationInner_smul_right,
      ←particleEnergy_eq,←energy_eq_inner]
  exact_mod_cast he

theorem createVec_energy_le {n : ℕ} (v : Fin n → ℂ) (f : Fock n) :
    energy (createVec v f) ≤ particleEnergy v * energy f := by
  have h := vector_car_energy v f
  linarith [energy_nonneg (annihilateVec v f)]

theorem annihilateVec_energy_le {n : ℕ} (v : Fin n → ℂ) (f : Fock n) :
    energy (annihilateVec v f) ≤ particleEnergy v * energy f := by
  have h := vector_car_energy v f
  linarith [energy_nonneg (createVec v f)]

end
end XuGap.MagneticFock947

#print axioms XuGap.MagneticFock947.occupationInner_add_right
#print axioms XuGap.MagneticFock947.occupationInner_smul_right
#print axioms XuGap.MagneticFock947.occupationInner_smul_left
#print axioms XuGap.MagneticFock947.occupationInner_sum_left
#print axioms XuGap.MagneticFock947.occupationInner_sum_right
#print axioms XuGap.MagneticFock947.createVec_adjoint
#print axioms XuGap.MagneticFock947.annihilateVec_adjoint
#print axioms XuGap.MagneticFock947.energy_nonneg
#print axioms XuGap.MagneticFock947.energy_eq_inner
#print axioms XuGap.MagneticFock947.particleEnergy_eq
#print axioms XuGap.MagneticFock947.vector_car_energy
#print axioms XuGap.MagneticFock947.createVec_energy_le
#print axioms XuGap.MagneticFock947.annihilateVec_energy_le
