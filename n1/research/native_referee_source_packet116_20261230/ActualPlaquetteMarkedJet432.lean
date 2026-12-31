import ActualPlaquetteOccurrence432
noncomputable section
open Matrix Paper ActualGaugeScalarJet432 ActualStrengthForce432 ActualPlaquetteOccurrence432
namespace ActualPlaquetteMarkedJet432
variable {N:ℕ+}

theorem jconst (g:SU2) : Jet (fun _=>g) 0 := by
 intro i j; simpa using hasDerivAt_const (0:ℝ) (g.val i j)
theorem jleft (g:SU2) (f:ℝ→SU2) (X:Fund) (h:Jet f X) : Jet (fun t=>g*f t) (g.val*X) := by
 intro i j
 exact HasDerivAt.fun_sum (u:=Finset.univ) (fun k (_:k∈Finset.univ)=>(h k j).const_mul (g.val i k))
theorem jright (f:ℝ→SU2) (g:SU2) (X:Fund) (h:Jet f X) : Jet (fun t=>f t*g) (X*g.val) := by
 intro i j
 exact HasDerivAt.fun_sum (u:=Finset.univ) (fun k (_:k∈Finset.univ)=>(h i k).mul_const (g.val k j))
theorem jprod (f g:ℝ→SU2) (X Y:Fund) (hf:Jet f X) (hg:Jet g Y) :
 Jet (fun t=>f t*g t) (X*(g 0).val+(f 0).val*Y) := by
 intro i j
 have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k (_:k∈Finset.univ)=>(hf i k).mul (hg k j))
 have hm:(∑ k:Fin 2,(X i k*(g 0).val k j+(f 0).val i k*Y k j))=(X*(g 0).val+(f 0).val*Y) i j := by
  rw [Finset.sum_add_distrib]; rfl
 rw [hm] at h
 exact h

theorem mark_cons_same (events:List (Event N)) (e:ActualPlaquetteOccurrence432.Link N) (a:Fin 3) :
 marksAt ((e,a)::events) e=a::marksAt events e := by simp [marksAt]
theorem mark_cons_other (events:List (Event N)) (e e':ActualPlaquetteOccurrence432.Link N) (a:Fin 3) (h:e≠e') :
 marksAt ((e,a)::events) e'=marksAt events e' := by simp [marksAt,h]

theorem forward_cons_other (U:GaugeField N) (events:List (Event N)) (e e':ActualPlaquetteOccurrence432.Link N) (a:Fin 3) (h:e≠e') :
 markedForward U ((e,a)::events) e'=markedForward U events e' := by simp [markedForward,mark_cons_other _ _ _ _ h]
theorem backward_cons_other (U:GaugeField N) (events:List (Event N)) (e e':ActualPlaquetteOccurrence432.Link N) (a:Fin 3) (h:e≠e') :
 markedBackward U ((e,a)::events) e'=markedBackward U events e' := by simp [markedBackward,mark_cons_other _ _ _ _ h]

theorem forward_turn_other (U:GaugeField N) (events:List (Event N)) (e e':ActualPlaquetteOccurrence432.Link N) (g:SU2) (h:e'≠e) :
 markedForward (Function.update U e (g*U e)) events e'=markedForward U events e' := by simp [markedForward,Function.update_of_ne h]
theorem backward_turn_other (U:GaugeField N) (events:List (Event N)) (e e':ActualPlaquetteOccurrence432.Link N) (g:SU2) (h:e'≠e) :
 markedBackward (Function.update U e (g*U e)) events e'=markedBackward U events e' := by simp [markedBackward,Function.update_of_ne h]

/-- Exact derivative coefficient recurrence at the literal forward
occurrence. Cons is the NEW OUTERMOST derivative event. -/
theorem actual_forward_mark_jet (U:GaugeField N) (events:List (Event N)) (e:ActualPlaquetteOccurrence432.Link N) (a:Fin 3)
 (f:ℝ→SU2) (hf:Jet f (Complex.I • Paper.pauli a)) :
 Jet (fun t=>markedForward (Function.update U e (f t*U e)) events e)
   (markedForward U ((e,a)::events) e).val := by
  let P:=((marksAt events e).reverse.map (fun a=>signedPauli a false)).prod
  have he (t:ℝ):markedForward (Function.update U e (f t*U e)) events e=P*f t*U e:=by simp [P,markedForward,mul_assoc]
  have hc:markedForward U ((e,a)::events) e=P*signedPauli a false*U e:=by
    simp [P,markedForward,mark_cons_same,mul_assoc]
  have hd:=jright (fun t=>P*f t) (U e) (P.val*(Complex.I • Paper.pauli a)) (jleft P f _ hf)
  have hmat:(P.val*(Complex.I • Paper.pauli a))*(U e).val=(markedForward U ((e,a)::events) e).val:=by rw [hc]; rfl
  rw [hmat] at hd
  exact fun i j=>by simpa only [he] using hd i j

theorem signed_backward_val (a:Fin 3) : (signedPauli a true).val=star (Complex.I • Paper.pauli a) := by
 change (-Complex.I) • Paper.pauli a=star (Complex.I • Paper.pauli a)
 rw [star_smul,pauli_hermitian]
 simp

/-- The genuine inverse occurrence adds the minus generator on the
right of the inverse, with the unreversed occurrence list. -/
theorem actual_backward_mark_jet (U:GaugeField N) (events:List (Event N)) (e:ActualPlaquetteOccurrence432.Link N) (a:Fin 3)
 (f:ℝ→SU2) (hf:Jet f (Complex.I • Paper.pauli a)) :
 Jet (fun t=>markedBackward (Function.update U e (f t*U e)) events e)
   (markedBackward U ((e,a)::events) e).val := by
  let P:=((marksAt events e).map (fun a=>signedPauli a true)).prod
  have he (t:ℝ):markedBackward (Function.update U e (f t*U e)) events e=(U e)⁻¹*(f t)⁻¹*P:=by simp [P,markedBackward,mul_assoc]
  have hc:markedBackward U ((e,a)::events) e=(U e)⁻¹*signedPauli a true*P:=by
    simp [P,markedBackward,mark_cons_same,mul_assoc]
  have hd:=jright (fun t=>(U e)⁻¹*(f t)⁻¹) P (((U e)⁻¹).val*star (Complex.I • Paper.pauli a))
    (jleft (U e)⁻¹ (fun t=>(f t)⁻¹) _ (jinv f _ hf))
  have hmat:(((U e)⁻¹).val*star (Complex.I • Paper.pauli a))*P.val=(markedBackward U ((e,a)::events) e).val:=by
    rw [hc,←signed_backward_val]; rfl
  rw [hmat] at hd
  exact fun i j=>by simpa only [he] using hd i j

#print axioms jprod
#print axioms mark_cons_same
#print axioms mark_cons_other
#print axioms actual_forward_mark_jet
#print axioms signed_backward_val
#print axioms actual_backward_mark_jet
end ActualPlaquetteMarkedJet432
