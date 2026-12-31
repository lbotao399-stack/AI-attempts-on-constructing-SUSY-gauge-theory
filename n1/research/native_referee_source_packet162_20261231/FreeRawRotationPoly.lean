import FreeRawRotationFiltered

/-! Actual rotation polynomial producer. Each raw generator has a finite
polynomial-coefficient expansion in the entries of the two SL2 matrices;
no arbitrary regularity assertion about rotateRaw is used. -/
noncomputable section
open scoped BigOperators Matrix
open Matrix GoT LatticeGap
namespace LinearJets.RadialGaussian

abbrev Var := Bool × Fin 2 × Fin 2
abbrev Poly := MvPolynomial Var ℂ

def evalEntry (A B : SL2) : Var→ℂ := fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

def ev (A B : SL2) : Poly →ₐ[ℂ] ℂ := MvPolynomial.aeval (evalEntry A B)
def varMatrix (t : Bool) : Matrix (Fin 2) (Fin 2) Poly := fun i j => MvPolynomial.X (t,i,j)
def adj2 {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1,-M 0 1;-M 1 0,M 0 0]

def vectorPoly (μ ν : Fin 4) : Poly := MvPolynomial.C (1/2:ℂ) *
    Matrix.trace ((((oldTm μ)ᴴ).map MvPolynomial.C) * adj2 (varMatrix true) *
      ((oldTm ν).map MvPolynomial.C) * (adj2 (varMatrix false))ᵀ)

def spinPoly : Matrix (Fin 4) (Fin 4) Poly :=
  let A := adj2 (varMatrix true)
  let B := varMatrix false
  !![A 0 0,A 0 1,0,0; A 1 0,A 1 1,0,0;
     0,0,B 0 0,B 1 0; 0,0,B 0 1,B 1 1]

theorem ev_varMatrix (A B : SL2) (t : Bool) : (varMatrix t).map (ev A B) = if t then A.1 else B.1 := by
  cases t <;> ext i j <;> simp [varMatrix,ev,evalEntry]

theorem ev_adj (A B : SL2) (M : Matrix (Fin 2) (Fin 2) Poly) :
    (adj2 M).map (ev A B) = adj2 (M.map (ev A B)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj2]

theorem adj2_inv (A : SL2) : adj2 A.1=(A⁻¹).1 := by
  rw [SpecialLinearGroup.coe_inv,adjugate_fin_two]; rfl

theorem ev_vector (A B : SL2) (μ ν : Fin 4) : ev A B (vectorPoly μ ν)=vectorRow A B μ ν := by
  unfold vectorPoly vectorRow pointRotation
  simp only [map_mul,Matrix.trace, map_sum]
  -- apply the entrywise evaluation before matrix multiplication,
  -- then the determinant-one adjugate identity for both inverse rows.
  change (1/2:ℂ)*Matrix.trace
    (((((oldTm μ)ᴴ).map MvPolynomial.C) * adj2 (varMatrix true) *
      ((oldTm ν).map MvPolynomial.C) * (adj2 (varMatrix false))ᵀ).map (ev A B)) = _
  simp only [Matrix.map_mul,Matrix.map_transpose,ev_adj,ev_varMatrix,if_true,if_false,adj2_inv]
  congr 1 <;> ext i j <;> simp [ev]

theorem ev_spin (A B : SL2) (i j : Fin 4) : ev A B (spinPoly i j)=spinRow A B i j := by
  fin_cases i <;> fin_cases j <;> simp [spinPoly,spinRow,adj2,ev,evalEntry,SpecialLinearGroup.coe_inv,adjugate_fin_two]

abbrev Family := List (Poly × Raw)
def realize (A B : SL2) (l : Family) : Raw := (l.map fun p => ev A B p.1 • p.2).sum

def PolynomialFamily (f : SL2→SL2→Raw) : Prop := ∃ l : Family, ∀ A B, f A B=realize A B l

theorem fam_const (P : Raw) : PolynomialFamily (fun _ _ => P) := by
  refine ⟨[(1,P)],fun A B => ?_⟩; simp [realize]

theorem fam_sum {ι : Type*} [Fintype ι] (p : ι→Poly) (v : ι→Raw) :
    PolynomialFamily (fun A B => ∑ i, ev A B (p i) • v i) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨List.ofFn (fun i => (p (e.symm i),v (e.symm i))),fun A B => ?_⟩
  simp only [realize,List.map_ofFn,List.sum_ofFn]
  exact Fintype.sum_equiv e _ _ fun i => by simp

theorem fam_add {f g : SL2→SL2→Raw} (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    PolynomialFamily (fun A B => f A B+g A B) := by
  obtain ⟨l,h⟩ := hf; obtain ⟨m,k⟩ := hg
  refine ⟨l++m,fun A B => ?_⟩
  rw [h,k]; simp [realize]

def familyMul (l m : Family) : Family := l.flatMap fun p => m.map fun q => (p.1*q.1,p.2*q.2)

theorem realize_mul (A B : SL2) (l m : Family) : realize A B (familyMul l m)=realize A B l*realize A B m := by
  induction l with
  | nil => simp [realize,familyMul]
  | cons p l ih =>
    simp only [familyMul,List.flatMap_cons,realize,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul]
    rw [←ih]
    congr 1
    induction m with
    | nil => simp
    | cons q m ih => simp [map_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_add,ih,mul_comm]

theorem fam_mul {f g : SL2→SL2→Raw} (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    PolynomialFamily (fun A B => f A B*g A B) := by
  obtain ⟨l,h⟩ := hf; obtain ⟨m,k⟩ := hg
  exact ⟨familyMul l m,fun A B => by rw [h,k,realize_mul]⟩

def derivativePoly (ds : List (Fin 4)) (v : Fin ds.length→Fin 4) : Poly :=
  ∏ i, vectorPoly (ds.get i) (v i)

theorem ev_derivativePoly (A B : SL2) (ds : List (Fin 4)) (v : Fin ds.length→Fin 4) :
    ev A B (derivativePoly ds v)=derivativeWeight A B ds v := by
  simp [derivativePoly,derivativeWeight,ev_vector]

theorem rotateFactor_poly (p : Factor) : PolynomialFamily (fun A B => rotateFactor A B p) := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · let Q : ((Fin ds.length→Fin 4)×Fin 4×Fin 4)→Poly := fun i => derivativePoly ds i.1*vectorPoly ρ i.2.1*vectorPoly σ i.2.2
    let V : ((Fin ds.length→Fin 4)×Fin 4×Fin 4)→Raw := fun i => FreeAlgebra.ι ℂ (.curv (List.ofFn i.1) i.2.1 i.2.2,a)
    simpa [rotateFactor,Fintype.sum_prod_type,Q,V,ev_derivativePoly,ev_vector] using fam_sum Q V
  · let Q : ((Fin ds.length→Fin 4)×Fin 4)→Poly := fun i => derivativePoly ds i.1*spinPoly α i.2
    let V : ((Fin ds.length→Fin 4)×Fin 4)→Raw := fun i => FreeAlgebra.ι ℂ (.gluino (List.ofFn i.1) i.2,a)
    simpa [rotateFactor,Fintype.sum_prod_type,Q,V,ev_derivativePoly,ev_spin] using fam_sum Q V

theorem rotateRaw_polyFamily (P : Raw) : PolynomialFamily (fun A B => rotateRaw A B P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simpa [map_algebraMap] using fam_const (algebraMap ℂ Raw c)
  | grade1 p => simpa [rotateRaw,FreeAlgebra.lift_ι_apply] using rotateFactor_poly p
  | mul P Q h k => simpa [map_mul] using fam_mul h k
  | add P Q h k => simpa [map_add] using fam_add h k

theorem rotateRaw_poly (P : Raw) (ℓ : Raw→ₗ[ℂ]ℂ) : ∃ q : Poly, ∀ A B,
    ℓ (rotateRaw A B P) = q.eval (evalEntry A B) := by
  obtain ⟨l,h⟩ := rotateRaw_polyFamily P
  refine ⟨(l.map fun p => p.1*MvPolynomial.C (ℓ p.2)).sum,fun A B => ?_⟩
  rw [h A B]
  induction l with
  | nil => simp [realize]
  | cons p l ih => simp [realize,map_smul,ih,ev,evalEntry]

#print axioms LinearJets.RadialGaussian.rotateRaw_polyFamily
#print axioms LinearJets.RadialGaussian.rotateRaw_poly
end LinearJets.RadialGaussian
