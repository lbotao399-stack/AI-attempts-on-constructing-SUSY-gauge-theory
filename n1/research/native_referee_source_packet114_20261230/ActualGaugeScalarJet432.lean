import Paper.Step02
noncomputable section
open Matrix Paper
namespace ActualGaugeScalarJet432
abbrev Fund := Matrix (Fin 2) (Fin 2) ℂ

def Jet (f:ℝ→SU2) (X:Fund) : Prop := ∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0

/-- Every actual differentiable SU2 curve through identity has traceless
first derivative, from its literal determinant-one constraint. -/
theorem actual_SU2_tangent_trace (f:ℝ→SU2) (X:Fund) (h0:f 0=1) (h:Jet f X) : trace X=0 := by
  have hd := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have he : (fun t=>(f t).val 0 0*(f t).val 1 1-(f t).val 0 1*(f t).val 1 0) = fun _=> (1:ℂ) := by
    funext t
    exact (Matrix.det_fin_two (f t).val).symm.trans (mem_specialUnitaryGroup_iff.mp (f t).property).2
  change HasDerivAt (fun t=>(f t).val 0 0*(f t).val 1 1-(f t).val 0 1*(f t).val 1 0) _ 0 at hd
  rw [he] at hd
  have hh := hd.deriv.symm.trans (hasDerivAt_const (0:ℝ) (1:ℂ)).deriv
  simpa [h0,Matrix.trace_fin_two,Matrix.one_apply] using hh

theorem jmul (f g:ℝ→SU2) (X Y:Fund) (hf:f 0=1) (hg:g 0=1) (h:Jet f X) (h':Jet g Y) :
 Jet (fun t=>f t*g t) (X+Y) := by
  intro a b
  have hh:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k (_:k∈Finset.univ)=>(h a k).mul (h' k b))
  have he:(∑ k:Fin 2,(X a k*(g 0).val k b+(f 0).val a k*Y k b))=(X+Y) a b := by
    rw [hf,hg,Finset.sum_add_distrib]
    change (X*1+1*Y) a b = _
    simp
  rw [he] at hh
  exact hh

theorem jinv (f:ℝ→SU2) (X:Fund) (h:Jet f X) : Jet (fun t=>(f t)⁻¹) (star X) := by
  intro a b
  change HasDerivAt (fun t=>star ((f t).val b a)) (star (X b a)) 0
  exact (h b a).star

variable {N:ℕ+}
abbrev Link (N:ℕ+) := Paper.Lattice N×Fin 4
abbrev Dir (N:ℕ+) := Link N→Fund

def plaquetteJet (X:Dir N) (x:Paper.Lattice N) (i j:Fin 4) : Fund :=
 X (x,i)+X (x+unitStep i,j)+star (X (x,j)+X (x+unitStep j,i))

theorem actual_plaquette_jet (F:ℝ→GaugeField N) (X:Dir N) (h0:F 0=(fun _=>1))
 (h:∀ e:Link N,Jet (fun t=>F t e) (X e)) (x:Paper.Lattice N) (i j:Fin 4) :
 Jet (fun t=>plaquette (F t) x i j) (plaquetteJet X x i j) := by
  have h1:=jmul (fun t=>F t (x,i)) (fun t=>F t (x+unitStep i,j)) _ _
    (congrFun h0 _) (congrFun h0 _) (h _) (h _)
  have h2:=jmul (fun t=>F t (x,j)) (fun t=>F t (x+unitStep j,i)) _ _
    (congrFun h0 _) (congrFun h0 _) (h _) (h _)
  have hz1:F 0 (x,i)*F 0 (x+unitStep i,j)=1:=by simp [h0]
  have hz2:(F 0 (x,j)*F 0 (x+unitStep j,i))⁻¹=1:=by simp [h0]
  exact jmul _ _ _ _ hz1 hz2 h1 (jinv _ _ h2)

theorem actual_plaquette_trace_zero (F:ℝ→GaugeField N) (X:Dir N) (h0:F 0=(fun _=>1))
 (h:∀ e:Link N,Jet (fun t=>F t e) (X e)) (x:Paper.Lattice N) (i j:Fin 4) :
 trace (plaquetteJet X x i j)=0 := by
  have ht (e:Link N) := actual_SU2_tangent_trace (fun t=>F t e) (X e) (congrFun h0 e) (h e)
  unfold plaquetteJet
  rw [trace_add,trace_add]
  change trace (X (x,i))+trace (X (x+unitStep i,j))+trace (X (x,j)+X (x+unitStep j,i))ᴴ=0
  simp [trace_conjTranspose,trace_add,ht]

theorem actual_plaquette_reTrace_stationary (F:ℝ→GaugeField N) (X:Dir N) (h0:F 0=(fun _=>1))
 (h:∀ e:Link N,Jet (fun t=>F t e) (X e)) (x:Paper.Lattice N) (i j:Fin 4) :
 HasDerivAt (fun t=>(trace (plaquette (F t) x i j).val).re) 0 0 := by
  have hh:=actual_plaquette_jet F X h0 h x i j
  have ht:=HasDerivAt.fun_sum (u:=Finset.univ) (fun a (_:a∈Finset.univ)=>hh a a)
  change HasDerivAt (fun t=>trace (plaquette (F t) x i j).val) (trace (plaquetteJet X x i j)) 0 at ht
  rw [actual_plaquette_trace_zero F X h0 h x i j] at ht
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) ht

/-- Literal actual Wilson trace-cutoff local factor has zero first jet at
identity, without dividing by the cutoff value. -/
theorem actual_scalar_density_stationary (F:ℝ→GaugeField N) (X:Dir N) (h0:F 0=(fun _=>1))
 (h:∀ e:Link N,Jet (fun t=>F t e) (X e)) (x:Paper.Lattice N) (i j:Fin 4)
 (β:ℝ) (χ:ℝ→ℝ) (dχ:ℝ) (hc:HasDerivAt χ dχ 2) :
 HasDerivAt (fun t=>Real.exp (β/2*(trace (plaquette (F t) x i j).val).re)*
 χ ((trace (plaquette (F t) x i j).val).re)) 0 0 := by
  have ht:=actual_plaquette_reTrace_stationary F X h0 h x i j
  have hv:(trace (plaquette (F 0) x i j).val).re=2:=by simp [h0,plaquette]
  have hc':HasDerivAt χ dχ ((trace (plaquette (F 0) x i j).val).re):=by rw [hv]; exact hc
  have hχ:=hc'.comp 0 ht
  have he:=(ht.const_mul (β/2)).exp
  simpa [Function.comp_def] using he.fun_mul hχ

/-- Product of the literal stationary scalar factors, with every face
label retained, is stationary without a logarithm or a denominator. -/
theorem zero_product {ι:Type*} (s:Finset ι) (f:ι→ℝ→ℝ)
 (h:∀ i∈s,HasDerivAt (f i) 0 0) : HasDerivAt (fun t=>∏ i∈s,f i t) 0 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | @insert a s ha ih =>
    have h1:=h a (Finset.mem_insert_self _ _)
    have h2:=ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert,ha] using h1.fun_mul h2

def actualTraceWeight (β:ℝ) (χ:ℝ→ℝ) (U:GaugeField N) : ℝ :=
 ∏ p:Paper.Lattice N×Fin 4×Fin 4, if p.2.1<p.2.2 then
  Real.exp (β/2*(trace (plaquette U p.1 p.2.1 p.2.2).val).re)*χ ((trace (plaquette U p.1 p.2.1 p.2.2).val).re) else 1

theorem actual_traceWeight_stationary (F:ℝ→GaugeField N) (X:Dir N) (h0:F 0=(fun _=>1))
 (h:∀ e:Link N,Jet (fun t=>F t e) (X e))
 (β:ℝ) (χ:ℝ→ℝ) (dχ:ℝ) (hc:HasDerivAt χ dχ 2) :
 HasDerivAt (fun t=>actualTraceWeight β χ (F t)) 0 0 := by
  unfold actualTraceWeight
  apply zero_product
  intro p _
  by_cases hp:p.2.1<p.2.2
  · simpa [hp] using actual_scalar_density_stationary F X h0 h p.1 p.2.1 p.2.2 β χ dχ hc
  · simpa [hp] using hasDerivAt_const (0:ℝ) (1:ℝ)

#print axioms actual_SU2_tangent_trace
#print axioms jmul
#print axioms jinv
#print axioms actual_plaquette_jet
#print axioms actual_plaquette_trace_zero
#print axioms actual_plaquette_reTrace_stationary
#print axioms actual_scalar_density_stationary
#print axioms zero_product
#print axioms actual_traceWeight_stationary
end ActualGaugeScalarJet432
