import Sector

/-! Two Pauli lifts of a decomposable binary face tensor.
The central signs correct fundamental plaquettes. The three adjoint
characters describe holonomy only and keep the AP cuts separate. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

/-- Matrices in the defining representation, in the order (iσ_y)^a(iσ_x)^b. -/
def holMat (a b : Bool) : Op F :=
  if a then
    if b then !![Complex.I,0;0,-Complex.I] else !![0,1;-1,0]
  else
    if b then !![0,Complex.I;Complex.I,0] else !![1,0;0,1]

theorem hol_unitary (a b : Bool) : holMat a b ∈ unitary (Op F) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply] <;>
    simp [holMat, Matrix.star_apply, F, Fin.sum_univ_succ, Complex.I_mul_I]

theorem hol_det (a b : Bool) : (holMat a b).det = 1 := by
  cases a <;> cases b <;> simp [holMat, Matrix.det_fin_two, Complex.I_mul_I]

def hol (a b : Bool) : E :=
  ⟨⟨holMat a b, hol_unitary a b⟩, hol_det a b⟩

def links {N : Side} (A B : Axis → Bool) : Bkg N :=
  fun xi => if xi.1 xi.2 = -1 then hol (A xi.2) (B xi.2) else 1

def faces {N : Side} (A B : Axis → Bool) : Faces N :=
  fun x i j => if x i = -1 ∧ x j = -1 then (A i && B j) ^^ (B i && A j) else false

def charBit (a b : Bool) : Sheet → Bool := ![a,b,a ^^ b]

theorem hol_fund (a b : Bool) : fund (hol a b) = holMat a b := rfl

theorem hol_pauli (a b : Bool) : fund (hol a b) =
    (Complex.I • pauli 1) ^ a.toNat * (Complex.I • pauli 0) ^ b.toNat := by
  rw [hol_fund]
  ext i j
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp [holMat, pauli, Matrix.one_apply, F, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.I_mul_I]

set_option maxHeartbeats 1600000 in
theorem hol_generator (a b : Bool) (j : Sheet) :
    fund (hol a b) * generator j * star (fund (hol a b)) =
      if charBit a b j then -generator j else generator j := by
  rw [hol_fund]
  ext r s
  cases a <;> cases b <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [holMat, charBit, generator, pauli, F, Matrix.star_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem hol_ad (a b : Bool) (i j : Sheet) : ad (hol a b) i j =
    if i = j then (if charBit a b i then -1 else 1) else 0 := by
  change Transport.coeff i (fund (hol a b) * generator j * star (fund (hol a b))) = _
  rw [hol_generator]
  have neg : Transport.coeff i (-generator j) = -Transport.coeff i (generator j) := by
    simp [Transport.coeff]
  by_cases e : i = j
  · subst j
    split <;> simp [neg, coeff_generator]
  · split <;> simp [neg, coeff_generator, e]

theorem hol_entry (a b : Bool) (c d : Slot) :
    (rotateMatter axes (hol a b)).val c d =
      if c = d then (if charBit a b c.2 then -1 else 1) else 0 := by
  rw [axes_matter]
  obtain ⟨k,i⟩ := c
  obtain ⟨l,j⟩ := d
  have e : k = l := Subsingleton.elim _ _
  subst l
  simp [Matrix.kroneckerMap_apply, hol_ad]

set_option maxHeartbeats 1400000 in
/-- The two lifts commute up to their alternating binary determinant. -/
theorem hol_comm (a b c d : Bool) :
    (if (a && d) ^^ (b && c) then central * (hol a b * hol c d) else hol a b * hol c d)
      = hol c d * hol a b := by
  suffices ∀ g h : E, fund g = fund h → g = h by
    apply this
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [fund_mul, fund_central, hol_fund, holMat]
  exact fun _ _ h => Subtype.ext (Subtype.ext h)

theorem faces_sym (N : Side) (A B : Axis → Bool) : SymmetricFaces (faces (N:=N) A B) := by
  intro x i j
  simp only [faces, and_comm, Bool.xor_comm, Bool.and_comm]

variable {N : Side}

theorem square_product (U : Bkg N) (x : Site N) (i j : Axis) :
    travel U x (square i j) =
      (U (x,i) * U (x + step i,j)) * (U (x,j) * U (x + step j,i))⁻¹ := by
  have h : x + step i + step j - step i = x + step j := by abel
  have k : x + step i + step j + -step i - step j = x := by abel
  simp only [square, travel, Step.pos_read, Step.neg_read, Step.vec_pos, Step.vec_neg,
    h,k,mul_one,mul_inv_rev,mul_assoc]

theorem links_corrected (A B : Axis → Bool) (x : Site N) (i j : Axis) :
    corrected (faces A B) (links A B) x i j = 1 := by
  rw [corrected, square_product]
  by_cases e : i = j
  · subst j
    simp [faces, Bool.and_comm]
  have hi : links A B (x+step j,i) = links A B (x,i) := by
    simp [links, e]
  have hj : links A B (x+step i,j) = links A B (x,j) := by
    simp [links, Ne.symm e]
  rw [hi, hj]
  by_cases xi : x i = -1
  · by_cases xj : x j = -1
    · simp only [faces, links, xi, xj, and_self, if_true]
      have hh := hol_comm (A i) (B i) (A j) (B j)
      split at hh <;> simp [*, ← mul_assoc]
    · simp [faces, links, xj]
  · simp [faces, links, xi]

theorem links_witness (N : Side) (A B : Axis → Bool) :
    links (N:=N) A B ∈ WitnessDomain (faces A B) := by
  intro x i j _
  rw [links_corrected]
  refine ⟨1, ?_, ?_⟩ <;> simp [fund_one]

theorem links_positive (β : ℝ) (N : Side) (A B : Axis → Bool) :
    0 < gaugeDensity β (faces A B) (links (N:=N) A B) :=
  witness_density_pos β _ _ (links_witness N A B)

theorem links_support (β : ℝ) (N : Side) (A B : Axis → Bool) :
    links (N:=N) A B ∈ tsupport (gaugeDensity β (faces A B)) :=
  subset_closure (Function.mem_support.mpr (links_positive β N A B).ne')

#print axioms hol_unitary
#print axioms hol_det
#print axioms hol_fund
#print axioms hol_pauli
#print axioms hol_generator
#print axioms hol_ad
#print axioms hol_entry
#print axioms hol_comm
#print axioms faces_sym
#print axioms square_product
#print axioms links_corrected
#print axioms links_witness
#print axioms links_positive
#print axioms links_support
end Actual1655.EvenFlux
