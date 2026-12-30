import ActualStrengthForce432
noncomputable section
open Matrix Paper ActualGaugeScalarJet432 ActualStrengthForce432
namespace ActualPauliContact432

def eps (a b c:Fin 3) : ℂ :=
 match a.val,b.val,c.val with
 | 0,1,2 => 1
 | 1,2,0 => 1
 | 2,0,1 => 1
 | 1,0,2 => -1
 | 2,1,0 => -1
 | 0,2,1 => -1
 | _,_,_ => 0

def del (a b:Fin 3) : ℂ := if a.val=b.val then 1 else 0

/-- The real SU2 coordinate derivative gives this order of Pauli
multiplication, not the reversed bracket convention. -/
theorem actual_pauli_order (a b:Fin 3) : Paper.pauli b*(Complex.I • Paper.pauli a)=
 (Complex.I*del a b) • (1:Fund) + ∑ c:Fin 3,eps a b c • Paper.pauli c := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [Paper.pauli,eps,del,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,Complex.I_mul_I]
  all_goals first | rfl | (change (1:ℂ)=-(-1:ℂ); ring)

theorem actual_strength_contact_value (g:SU2) (a b:Fin 3) :
 trace (Paper.pauli b*((Complex.I • Paper.pauli a)*g.val))/(2*Complex.I)=
 del a b * trace g.val/2 + ∑ c:Fin 3,eps a b c * strengthColor g c := by
  rw [←mul_assoc,actual_pauli_order,add_mul,Matrix.sum_mul,trace_add,trace_sum,smul_mul_assoc,one_mul,trace_smul]
  simp only [smul_mul_assoc,trace_smul,smul_eq_mul,strengthColor,add_div,Finset.sum_div]
  have h (c:Fin 3) : (eps a b c * trace (Paper.pauli c*g.val))/(2*Complex.I)=eps a b c*(trace (Paper.pauli c*g.val)/(2*Complex.I)):=by ring
  rw [show (∑ c:Fin 3, eps a b c*trace (Paper.pauli c*g.val)/(2*Complex.I))=
    ∑ c:Fin 3,eps a b c*(trace (Paper.pauli c*g.val)/(2*Complex.I)) by exact Finset.sum_congr rfl fun c _=>h c]
  congr 1
  field_simp [Complex.I_ne_zero]

theorem actual_left_strength_contact (g:SU2) (a b:Fin 3) (f:ℝ→SU2) (h:Jet f (Complex.I • Paper.pauli a)) :
 HasDerivAt (fun t=>strengthColor (f t*g) b)
    (del a b * trace g.val/2 + ∑ c:Fin 3,eps a b c * strengthColor g c) 0 := by
  have hd (i j:Fin 2) : HasDerivAt (fun t=>(f t*g).val i j) (((Complex.I • Paper.pauli a)*g.val) i j) 0 := by
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun k (_:k∈Finset.univ)=>(h i k).mul_const (g.val k j))
  have ht:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈Finset.univ)=>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j (_:j∈Finset.univ)=>(hd j i).const_mul (Paper.pauli b i j)))
  change HasDerivAt (fun t=>trace (Paper.pauli b*(f t*g).val)) (trace (Paper.pauli b*((Complex.I • Paper.pauli a)*g.val))) 0 at ht
  have hv:=ht.div_const (2*Complex.I)
  change HasDerivAt (fun t=>strengthColor (f t*g) b) (trace (Paper.pauli b*((Complex.I • Paper.pauli a)*g.val))/(2*Complex.I)) 0 at hv
  rw [actual_strength_contact_value] at hv
  exact hv

variable {N:ℕ+}
/-- Literal same-plaquette first-link force contact on the actual raw
field, with coefficient of the identity trace and actual strengths. -/
theorem actual_plaquette_strength_contact (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4)
 (hij:i≠j) (hN:1<N.val) (a b:Fin 3) (f:ℝ→SU2) (hf:Jet f (Complex.I • Paper.pauli a)) :
 HasDerivAt (fun t=>strengthColor (plaquette (Function.update U (x,i) (f t*U (x,i))) x i j) b)
 (del a b * trace (plaquette U x i j).val/2 + ∑ c:Fin 3,eps a b c * strengthColor (plaquette U x i j) c) 0 := by
  simpa only [actual_unique_first_turn_plaquette U x i j hij hN] using actual_left_strength_contact (plaquette U x i j) a b f hf

#print axioms actual_pauli_order
#print axioms actual_strength_contact_value
#print axioms actual_left_strength_contact
#print axioms actual_plaquette_strength_contact
end ActualPauliContact432
