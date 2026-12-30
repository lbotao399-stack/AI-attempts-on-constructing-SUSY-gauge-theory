import Mathlib

/-! # Step 1: the gauge group and the matter field

The gauge group is `SU(2)`. The matter field is one left-handed Weyl field in the adjoint
representation. This file uses only Mathlib definitions. -/
namespace Paper
open Matrix

/-- The gauge group. -/
abbrev SU2 := specialUnitaryGroup (Fin 2) ℂ
/-- The Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]]
/-- The adjoint representation in the basis of the Pauli matrices: `g σ_b g⁻¹ = ∑ a, Ad(g)_{ab} σ_a`. -/
noncomputable def adjoint (g : SU2) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun a b => (1/2) * trace (pauli a * (g.val * pauli b * star g.val))
/-- The derivative of `adjoint` in the direction `X`. -/
noncomputable def ad (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun a b => (1/2) * trace (pauli a * (X * pauli b - pauli b * X))

private lemma expand (Y : Matrix (Fin 2) (Fin 2) ℂ) (h : trace Y=0) :
    ∑ a, ((1/2) * trace (pauli a * Y)) • pauli a=Y := by
  have e : Y 1 1=-Y 0 0 := by rw [trace_fin_two] at h; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli,Fin.sum_univ_three,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,e] <;> ring_nf <;>
    simp <;> ring
private lemma traceless (b : Fin 3) : trace (pauli b)=0 := by fin_cases b <;> simp [pauli,trace_fin_two]
private lemma star_left (g : SU2) : star g.val*g.val=1 := (mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g.property).1)
private lemma star_right (g : SU2) : g.val*star g.val=1 := (mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g.property).1)
private lemma conj_traceless (g : SU2) (b : Fin 3) : trace (g.val*pauli b*star g.val)=0 := by
  rw [trace_mul_comm,← mul_assoc,star_left,one_mul,traceless]
/-- `adjoint` is the action by conjugation. -/
theorem adjoint_spec (g : SU2) (b : Fin 3) : ∑ a, adjoint g a b • pauli a=g.val*pauli b*star g.val :=
  expand _ (conj_traceless g b)
private lemma pauli_star (a : Fin 3) : star (pauli a)=pauli a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem adjoint_mul (g h : SU2) : adjoint (g*h)=adjoint g*adjoint h := by
  ext a b
  have e : (g*h).val*pauli b*star (g*h).val=∑ c, adjoint h c b • (g.val*pauli c*star g.val) := by
    have s := congrArg (fun Y => g.val*Y*star g.val) (adjoint_spec h b)
    simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul] at s
    rw [s]; simp [mul_assoc]
  rw [Matrix.mul_apply]
  change (1/2:ℂ)*trace (pauli a*((g*h).val*pauli b*star (g*h).val))=_
  rw [e,Finset.mul_sum,trace_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul]; change _=(1/2)*trace _*adjoint h c b; ring
theorem adjoint_one : adjoint 1=1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [adjoint,pauli,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf
/-- The representation is real. -/
theorem adjoint_real (g : SU2) (a b : Fin 3) : star (adjoint g a b)=adjoint g a b := by
  change star ((1/2:ℂ)*trace (pauli a*(g.val*pauli b*star g.val)))=(1/2:ℂ)*trace (pauli a*(g.val*pauli b*star g.val))
  rw [star_mul',← trace_conjTranspose]
  have : (pauli a*(g.val*pauli b*star g.val))ᴴ=(g.val*pauli b*star g.val)*pauli a := by
    simp only [← star_eq_conjTranspose,star_mul,star_star,pauli_star,mul_assoc]
  rw [this,trace_mul_comm]; simp
/-- The representation is unitary; being real, it is orthogonal. -/
theorem adjoint_unitary (g : SU2) : adjoint g ∈ unitaryGroup (Fin 3) ℂ := by
  have e : star (adjoint g)=adjoint g⁻¹ := by
    ext a b
    rw [star_apply,adjoint_real]
    change (1/2:ℂ)*trace (pauli b*(g.val*pauli a*star g.val))=(1/2:ℂ)*trace (pauli a*(star g.val*pauli b*star (star g.val)))
    rw [star_star]; congr 1
    rw [trace_mul_comm,show g.val*pauli a*star g.val*pauli b=g.val*(pauli a*star g.val*pauli b) by simp only [mul_assoc],trace_mul_comm]
    simp only [mul_assoc]
  rw [mem_unitaryGroup_iff,e,← adjoint_mul,mul_inv_cancel,adjoint_one]

private lemma star_deriv {f : ℝ → SU2} {X : Matrix (Fin 2) (Fin 2) ℂ} (h0 : f 0=1)
    (h : ∀ i j, HasDerivAt (fun t => (f t).val i j) (X i j) 0) : star X=-X := by
  ext i j
  have a : HasDerivAt (fun t => ∑ k, (f t).val i k*star ((f t).val j k)) (∑ k, (X i k*star ((f 0).val j k)+(f 0).val i k*star (X j k))) 0 :=
    HasDerivAt.fun_sum fun k _ => (h i k).mul (h j k).star
  have c : (fun t => ∑ k, (f t).val i k*star ((f t).val j k))=fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := funext fun t => by
    rw [← star_right (f t),Matrix.mul_apply]; rfl
  rw [c] at a
  have e := a.unique (hasDerivAt_const (0:ℝ) _)
  rw [h0] at e
  simp [Matrix.one_apply,Finset.sum_add_distrib] at e
  simpa using eq_neg_of_add_eq_zero_right e
/-- `ad` is the derivative of `adjoint` at the identity, entry by entry. -/
theorem adjoint_deriv {f : ℝ → SU2} {X : Matrix (Fin 2) (Fin 2) ℂ} (h0 : f 0=1)
    (h : ∀ i j, HasDerivAt (fun t => (f t).val i j) (X i j) 0) (a b : Fin 3) :
    HasDerivAt (fun t => adjoint (f t) a b) (ad X a b) 0 := by
  have s := star_deriv h0 h
  have k : HasDerivAt (fun t => ∑ i, ∑ j, ∑ k, ∑ l, (1/2:ℂ)*(pauli a i j*((f t).val j k*pauli b k l*star ((f t).val i l))))
      (∑ i, ∑ j, ∑ k, ∑ l, (1/2:ℂ)*(pauli a i j*(X j k*pauli b k l*star ((f 0).val i l)+(f 0).val j k*pauli b k l*star (X i l)))) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
      ((((h j k).mul_const _).mul (h i l).star).const_mul _).const_mul _
  convert k using 1
  · funext t
    simp [adjoint,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]; ring
  · have e (i l) : star (X i l)=-X l i := by have := congrFun (congrFun s l) i; simpa using this
    simp only [e,h0]
    simp [ad,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring

/-- **Step 1.** The adjoint is a unitary and real representation of `SU(2)`; its index is four
times that of the doublet; the cubic anomaly vanishes. -/
theorem step01 :
    (∀ g h : SU2, adjoint (g*h)=adjoint g*adjoint h) ∧
    (∀ g : SU2, adjoint g ∈ unitaryGroup (Fin 3) ℂ) ∧
    (∀ (g : SU2) a b, star (adjoint g a b)=adjoint g a b) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, trace X=0 → trace Y=0 → trace (ad X*ad Y)=4*trace (X*Y)) ∧
    (∀ X Y Z : Matrix (Fin 2) (Fin 2) ℂ, trace (ad X*(ad Y*ad Z+ad Z*ad Y))=0) := by
  refine ⟨adjoint_mul,adjoint_unitary,adjoint_real,fun X Y hX hY => ?_,fun X Y Z => ?_⟩
  · have e : X 1 1=-X 0 0 := by rw [trace_fin_two] at hX; linear_combination hX
    have f : Y 1 1=-Y 0 0 := by rw [trace_fin_two] at hY; linear_combination hY
    simp [ad,pauli,trace_fin_three,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,e,f]
    ring_nf; simp; ring
  · simp [ad,pauli,trace_fin_three,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three]
    ring
end Paper
