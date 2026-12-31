import ActualHeatColorTrace432
import Mathlib.Tactic.Module
noncomputable section
open Matrix Paper
open scoped Kronecker
namespace ActualHeatFlatBinding432
abbrev Base (N : ℕ+) := Lattice N × Fin 4
abbrev BaseOp (N : ℕ+) := Matrix (Base N) (Base N) ℂ
abbrev Color := Matrix (Fin 3) (Fin 3) ℂ
variable {N:ℕ+}
def reindexColor (N : ℕ+) : ((Base N) × Fin 3) ≃ Component N :=
  Equiv.prodAssoc _ _ _
def tensor (A : BaseOp N) (C : Color) : FieldOp N :=
  Matrix.reindex (reindexColor N) (reindexColor N) (A ⊗ₖ C)

theorem tensor_apply (A : BaseOp N) (C : Color) (p q : Component N) :
  tensor A C p q = A (p.1,p.2.1) (q.1,q.2.1)*C p.2.2 q.2.2 := rfl

theorem tensor_mul (A B : BaseOp N) (C D : Color) :
  tensor A C * tensor B D = tensor (A*B) (C*D) := by
  change (Matrix.reindexAlgEquiv ℂ ℂ (reindexColor N)) (A ⊗ₖ C) *
    (Matrix.reindexAlgEquiv ℂ ℂ (reindexColor N)) (B ⊗ₖ D) =
    (Matrix.reindexAlgEquiv ℂ ℂ (reindexColor N)) ((A*B) ⊗ₖ (C*D))
  rw [←map_mul,mul_kronecker_mul]

theorem tensor_star (A : BaseOp N) (C : Color) :
  star (tensor A C) = tensor (star A) (star C) := by
  change (Matrix.reindex (reindexColor N) (reindexColor N) (A ⊗ₖ C))ᴴ =
    Matrix.reindex (reindexColor N) (reindexColor N) (Aᴴ ⊗ₖ Cᴴ)
  rw [Matrix.conjTranspose_reindex,Matrix.conjTranspose_kronecker]

def lift (A : BaseOp N) : FieldOp N := tensor A 1

theorem lift_zero : lift (0 : BaseOp N)=0 := by ext p q; simp [lift,tensor_apply]
theorem lift_one : lift (1 : BaseOp N)=1 := by
  ext p q
  simp only [lift,tensor_apply,Matrix.one_apply,Prod.mk.injEq]
  obtain ⟨p,ps,pc⟩ := p
  obtain ⟨q,qs,qc⟩ := q
  by_cases h : p=q <;> by_cases hs : ps=qs <;> by_cases hc : pc=qc <;> simp [h,hs,hc]
theorem lift_add (A B:BaseOp N) : lift (A+B)=lift A+lift B := by
  ext p q; simp [lift,tensor_apply,add_mul]
theorem lift_neg (A:BaseOp N) : lift (-A)= -lift A := by
  ext p q; simp [lift,tensor_apply]
theorem lift_sub (A B:BaseOp N) : lift (A-B)=lift A-lift B := by
  ext p q; simp [lift,tensor_apply,sub_mul]
theorem lift_real_smul (r:ℝ) (A:BaseOp N) : lift (r • A)=r • lift A := by
  ext p q; simp [lift,tensor_apply,mul_assoc]
theorem lift_mul (A B:BaseOp N) : lift (A*B)=lift A*lift B := by
  unfold lift; rw [tensor_mul,one_mul]
theorem lift_star (A:BaseOp N) : lift (star A)=star (lift A) := by
  unfold lift; rw [tensor_star,star_one]
theorem lift_sum {ι:Type*} (s:Finset ι) (A:ι→BaseOp N) : lift (∑ i ∈ s,A i)=∑ i ∈ s,lift (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift_zero]
  | @insert a s ha ih => simp [Finset.sum_insert,ha,lift_add,ih]

def baseSpin (S : Matrix (Fin 4) (Fin 4) ℂ) : BaseOp N :=
  Matrix.of fun p q => if p.1=q.1 then S p.2 q.2 else 0

def baseHop (cut : Lattice N) (i:Fin 4) : BaseOp N :=
  Matrix.of fun p q => if p.1+unitStep i=q.1 then
    (if p.1 i=cut i then -1 else 1) * (1:Matrix (Fin 4) (Fin 4) ℂ) p.2 q.2 else 0

theorem actual_spin_lift (S : Matrix (Fin 4) (Fin 4) ℂ) :
  onSpin (N:=N) S=lift (baseSpin S) := by
  ext p q
  by_cases h:p.1=q.1 <;> simp [Paper.onSpin,lift,tensor_apply,baseSpin,h]

theorem actual_flat_hop (cut:Lattice N) (i:Fin 4) :
  hopping cut (fun _=>1) i=lift (baseHop cut i) := by
  ext p q
  by_cases h:p.1+unitStep i=q.1 <;> simp [Paper.hopping,lift,tensor_apply,baseHop,h,Paper.adjoint_one]

def baseWilson (cut:Lattice N) : BaseOp N :=
  -1 + ∑ i, ((1-(1/2:ℝ) • (baseHop cut i+star (baseHop cut i))) +
    baseSpin (gamma i)*((1/2:ℝ) • (baseHop cut i-star (baseHop cut i))))

def baseH (cut:Lattice N) : BaseOp N := baseSpin gammaFive * baseWilson cut

theorem actual_flat_Wilson (cut:Lattice N) : wilson cut (fun _=>1)=lift (baseWilson cut) := by
  unfold Paper.wilson baseWilson
  simp only [actual_flat_hop,actual_spin_lift, lift_add,lift_neg,lift_one,lift_sum,
    lift_mul,lift_sub,lift_real_smul,lift_star]

theorem actual_flat_H (cut:Lattice N) : hermitianWilson cut (fun _=>1)=lift (baseH cut) := by
  rw [Paper.hermitianWilson,baseH,lift_mul,actual_spin_lift,actual_flat_Wilson]

/-- The first-link actual mark in a forward Wilson hopping row, with the
same seam and no independent prescription of the reverse row. -/
def baseMark (cut:Lattice N) (e:Lattice N×Fin 4) : BaseOp N :=
  Matrix.of fun p q => if p.1=e.1 ∧ p.1+unitStep e.2=q.1 then
    (if p.1 e.2=cut e.2 then -1 else 1) * (1:Matrix (Fin 4) (Fin 4) ℂ) p.2 q.2 else 0

theorem actual_mark_tensor_entry (cut:Lattice N) (e:Lattice N×Fin 4)
    (X:Matrix (Fin 2) (Fin 2) ℂ) (p q:Component N) :
    tensor (baseMark cut e) (Paper.ad X) p q =
      if p.1=e.1 ∧ p.1+unitStep e.2=q.1 then
      (if p.1 e.2=cut e.2 then -1 else 1) *
       ((1:Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * Paper.ad X p.2.2 q.2.2) else 0 := by
  rw [tensor_apply]
  by_cases h:p.1=e.1 ∧ p.1+unitStep e.2=q.1 <;> simp [baseMark,h]

/-- Actual entrywise derivative of a single coarse link turn on the
identity-color AP source, using the author's `adjoint_deriv`. The
hard-two first-link identity supplies this exact coarse turn. -/
theorem actual_flat_hop_mark_deriv (cut:Lattice N) (e:Lattice N×Fin 4)
    (f:ℝ→SU2) (X:Matrix (Fin 2) (Fin 2) ℂ) (h0:f 0=1)
    (hX:∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0)
    (i:Fin 4) (p q:Component N) :
    HasDerivAt (fun t=>hopping cut (Function.update (fun _=>1) e (f t)) i p q)
      (if i=e.2 then tensor (baseMark cut e) (Paper.ad X) p q else 0) 0 := by
  by_cases hi:i=e.2
  · subst i
    rw [if_pos rfl,actual_mark_tensor_entry]
    by_cases hx:p.1=e.1
    · by_cases hn:e.1+unitStep e.2=q.1
      · have he:(p.1,e.2)=e := Prod.ext hx rfl
        have hd := Paper.adjoint_deriv h0 hX p.2.2 q.2.2
        have hdd := (hd.const_mul ((1:Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1)).const_mul
          (if p.1 e.2=cut e.2 then (-1:ℂ) else 1)
        simpa [Paper.hopping,hx,hn,he] using hdd
      · simpa [Paper.hopping,hx,hn] using (hasDerivAt_const (0:ℝ) (0:ℂ))
    · have he:(p.1,e.2)≠e := fun hh=>hx (congrArg Prod.fst hh)
      simpa [Paper.hopping,hx,he] using (hasDerivAt_const (0:ℝ)
        (hopping cut (fun _=>1) e.2 p q))
  · have he:(p.1,i)≠e := fun hh=>hi (congrArg Prod.snd hh)
    simpa [Paper.hopping,hi,he] using (hasDerivAt_const (0:ℝ)
        (hopping cut (fun _=>1) i p q))

#print axioms tensor_apply
#print axioms tensor_mul
#print axioms tensor_star
#print axioms actual_spin_lift
#print axioms actual_flat_hop
#print axioms actual_flat_Wilson
#print axioms actual_flat_H
#print axioms actual_mark_tensor_entry
#print axioms actual_flat_hop_mark_deriv
end ActualHeatFlatBinding432
