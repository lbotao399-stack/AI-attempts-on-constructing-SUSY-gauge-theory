import ActualGaugeScalarJet432
import Mathlib.LinearAlgebra.Matrix.Adjugate
noncomputable section
open Matrix Paper ActualGaugeScalarJet432
namespace ActualStrengthForce432

theorem pauli_trace (a:Fin 3) : trace (Paper.pauli a)=0 := by
  fin_cases a <;> simp [Paper.pauli,trace_fin_two]
theorem pauli_hermitian (a:Fin 3) : star (Paper.pauli a)=Paper.pauli a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Paper.pauli]

theorem actual_SU2_adjugate_star (g:SU2) : adjugate g.val=star g.val := by
  have hu:g.val*star g.val=1:=(mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g.property).1)
  have hd:g.val.det=1:=(mem_specialUnitaryGroup_iff.mp g.property).2
  calc
    adjugate g.val=adjugate g.val*1:=by rw [mul_one]
    _=adjugate g.val*(g.val*star g.val):=by rw [hu]
    _=(adjugate g.val*g.val)*star g.val:=by rw [mul_assoc]
    _=star g.val:=by rw [adjugate_mul,hd,one_smul,one_mul]

theorem actual_SU2_trace_identity (g:SU2) : g.val+star g.val=trace g.val • (1:Fund) := by
  rw [←actual_SU2_adjugate_star,adjugate_fin_two,trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

theorem actual_pauli_trace_imaginary (g:SU2) (a:Fin 3) : (trace (Paper.pauli a*g.val)).re=0 := by
  have hs:star (trace (Paper.pauli a*g.val))=trace (Paper.pauli a*star g.val) := by
    rw [←trace_conjTranspose]
    change trace (star (Paper.pauli a*g.val))=_
    rw [star_mul,pauli_hermitian,trace_mul_comm]
  have hzero:trace (Paper.pauli a*g.val)+star (trace (Paper.pauli a*g.val))=0 := by
    rw [hs,←trace_add,←mul_add,actual_SU2_trace_identity,mul_smul_comm,mul_one,trace_smul,pauli_trace,smul_zero]
  have hh:=congrArg Complex.re hzero
  simp at hh
  linarith

/-- Literal color field evaluation in the author's target on a plaquette. -/
def strengthColor (g:SU2) (a:Fin 3) : ℂ := trace (Paper.pauli a*g.val)/(2*Complex.I)

theorem strength_re (g:SU2) (a:Fin 3) : (strengthColor g a).re=(trace (Paper.pauli a*g.val)).im/2 := by
  unfold strengthColor
  rw [Complex.div_re]
  norm_num [Complex.normSq_apply]; ring

theorem strength_im (g:SU2) (a:Fin 3) : (strengthColor g a).im=0 := by
  unfold strengthColor
  rw [Complex.div_im,actual_pauli_trace_imaginary]
  norm_num [Complex.normSq_apply]

theorem actual_strength_force_sign (g:SU2) (a:Fin 3) :
 (trace ((Complex.I • Paper.pauli a)*g.val)).re = -2*(strengthColor g a).re := by
  rw [smul_mul_assoc,trace_smul,smul_eq_mul,Complex.I_mul_re,strength_re]
  ring

theorem actual_left_turn_trace_deriv (g:SU2) (a:Fin 3) (f:ℝ→SU2) (h:Jet f (Complex.I • Paper.pauli a)) :
 HasDerivAt (fun t=>(trace (f t*g).val).re) (-2*(strengthColor g a).re) 0 := by
  have hd (i j:Fin 2) : HasDerivAt (fun t=>(f t*g).val i j) (((Complex.I • Paper.pauli a)*g.val) i j) 0 := by
    have hh:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k (_:k∈Finset.univ)=>(h i k).mul_const (g.val k j))
    exact hh
  have ht:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈Finset.univ)=>hd i i)
  change HasDerivAt (fun t=>trace (f t*g).val) (trace ((Complex.I • Paper.pauli a)*g.val)) 0 at ht
  have hr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) ht
  have hr' : HasDerivAt (fun t=>(trace (f t*g).val).re) (trace ((Complex.I • Paper.pauli a)*g.val)).re 0 := by
    simpa [Function.comp_def] using hr
  rw [actual_strength_force_sign] at hr'
  exact hr'

variable {N:ℕ+}
theorem actual_step_not_self (x:Paper.Lattice N) (j:Fin 4) (hN:1<N.val) : x+unitStep j≠x := by
  intro h
  have hh:=congrArg (fun z:Paper.Lattice N=>z j) h
  change x j+unitStep j j=x j at hh
  simp only [Paper.unitStep,Pi.single_eq_same] at hh
  have he:(1:ZMod N.val)=0:=add_left_cancel (hh.trans (add_zero (x j)).symm)
  have hv:=congrArg ZMod.val he
  rw [ZMod.val_one'' (by omega),ZMod.val_zero] at hv
  omega

theorem actual_unique_first_turn_plaquette (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4)
 (hij:i≠j) (hN:1<N.val) (g:SU2) :
 plaquette (Function.update U (x,i) (g*U (x,i))) x i j = g*plaquette U x i j := by
  unfold plaquette
  rw [Function.update_self,
    Function.update_of_ne (show (x+unitStep i,j)≠(x,i) by intro h; exact hij ((congrArg Prod.snd h).symm)),
    Function.update_of_ne (show (x,j)≠(x,i) by intro h; exact hij ((congrArg Prod.snd h).symm)),
    Function.update_of_ne (show (x+unitStep j,i)≠(x,i) by intro h; exact actual_step_not_self x j hN (congrArg Prod.fst h))]
  simp only [mul_assoc]

/-- Exact actual fundamental plaquette force at a true stored first-link
turn, with the physical field-strength sign and factor. -/
theorem actual_plaquette_strength_mark (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4)
 (hij:i≠j) (hN:1<N.val) (a:Fin 3) (f:ℝ→SU2) (hf:Jet f (Complex.I • Paper.pauli a)) :
 HasDerivAt (fun t=>(trace (plaquette (Function.update U (x,i) (f t*U (x,i))) x i j).val).re)
 (-2*(strengthColor (plaquette U x i j) a).re) 0 := by
  simpa only [actual_unique_first_turn_plaquette U x i j hij hN] using actual_left_turn_trace_deriv (plaquette U x i j) a f hf

#print axioms actual_SU2_adjugate_star
#print axioms actual_SU2_trace_identity
#print axioms actual_pauli_trace_imaginary
#print axioms strength_re
#print axioms strength_im
#print axioms actual_strength_force_sign
#print axioms actual_left_turn_trace_deriv
#print axioms actual_step_not_self
#print axioms actual_unique_first_turn_plaquette
#print axioms actual_plaquette_strength_mark
end ActualStrengthForce432
