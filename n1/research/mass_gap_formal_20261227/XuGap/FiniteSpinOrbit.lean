import XuGap.RealExponentialOrbit

/-!
# Restricting finite spin tensors to the longitudinal subgroup
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

/-- One slot in the product of matrix entries. The flag selects the conjugate
action, and the two labels are the source and target components. -/
abbrev SpinEntry := Bool × Fin 2 × Fin 2

def spinEntry (M : Module.End ℂ WeylPair) (j : SpinEntry) : ℂ :=
  if j.1 then dottedMap M (spinUnit j.2.1) j.2.2 else M (spinUnit j.2.1) j.2.2

def spinMonomial (M : Module.End ℂ WeylPair) (w : List SpinEntry) : ℂ :=
  (w.map (spinEntry M)).prod

/-- Each point field is a finite sum of tensor components.
The same coefficients work on the entire group. -/
def SpinMultiplet.tensorFields : Prop :=
  ∀ v, ∃ (n : ℕ) (w : Fin n → List SpinEntry) (a : Fin n → V),
    ∀ g, A.act g v = ∑ i, spinMonomial (B.matrix g) (w i) • a i

theorem SpinMultiplet.factors (p : A.tensorFields) {g h : Λ}
    (e : B.matrix g = B.matrix h) : A.act g = A.act h := by
  apply LinearMap.ext
  intro v
  obtain ⟨n,w,a,k⟩ := p v
  rw [k,k,e]

def entryWeight (j : Fin 2) : ℝ := if j = 0 then 1/2 else -(1/2)

variable (B) in
theorem SpinKinematics.inverse_column (t : ℝ) (j : Fin 2) :
    B.matrix (B.longitudinal t)⁻¹ (spinUnit j) =
      (Real.exp (t * entryWeight j) : ℂ) • spinUnit j := by
  have k := B.action_cancel (B.longitudinal t) (spinUnit j)
  have e : B.matrix (B.longitudinal t) (spinUnit 0) = (Real.exp (t/2) : ℂ)⁻¹ • spinUnit 0 := (B.diagonal t).choose_spec.1
  have f : B.matrix (B.longitudinal t) (spinUnit 1) = (Real.exp (t/2) : ℂ) • spinUnit 1 := (B.diagonal t).choose_spec.2.1
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [e,map_smul,
      inv_smul_eq_iff₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))] at k
    rw [show entryWeight 0 = 1/2 by simp [entryWeight],← div_eq_mul_one_div]
    exact k
  · rw [f,map_smul] at k
    have l := ((inv_smul_eq_iff₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (t/2)))).mpr k.symm).symm
    rw [show entryWeight 1 = -(1/2) by simp [entryWeight],mul_neg,← div_eq_mul_one_div,Real.exp_neg,Complex.ofReal_inv]
    exact l

variable (B) in
theorem SpinKinematics.inverse_entry (t : ℝ) (j : SpinEntry) :
    spinEntry (B.matrix (B.longitudinal t)⁻¹) j =
      (Real.exp (t*entryWeight j.2.1) : ℂ) * spinEntry 1 j := by
  unfold spinEntry
  split <;> simp only [dottedMap_unit,B.inverse_column,conj_real_smul,spinUnit_real,
    Module.End.one_apply,Pi.smul_apply,smul_eq_mul]

def wordWeight (w : List SpinEntry) : ℝ := (w.map fun j => entryWeight j.2.1).sum

variable (B) in
theorem SpinKinematics.inverse_monomial (t : ℝ) (w : List SpinEntry) :
    spinMonomial (B.matrix (B.longitudinal t)⁻¹) w =
      (Real.exp (t*wordWeight w) : ℂ) * spinMonomial 1 w := by
  induction w with
  | nil => simp [spinMonomial,wordWeight]
  | cons i w ih =>
    simp only [spinMonomial,List.map_cons,List.prod_cons,wordWeight,List.sum_cons,
      B.inverse_entry,mul_add,Real.exp_add,Complex.ofReal_mul] at *
    rw [ih]
    ring

#print axioms XuGap.SpinMultiplet.factors
#print axioms XuGap.SpinKinematics.inverse_column
#print axioms XuGap.SpinKinematics.inverse_entry
#print axioms XuGap.SpinKinematics.inverse_monomial

end XuGap
