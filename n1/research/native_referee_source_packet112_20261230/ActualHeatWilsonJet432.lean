import ActualHeatFlatBinding432
noncomputable section
open Matrix Paper ActualHeatFlatBinding432
namespace ActualHeatWilsonJet432
variable {N:ℕ+}

def EDeriv (F:ℝ→FieldOp N) (D:FieldOp N) : Prop := ∀ p q,HasDerivAt (fun t=>F t p q) (D p q) 0

theorem econst (A:FieldOp N) : EDeriv (fun _=>A) 0 := by
  intro p q; simpa using hasDerivAt_const (0:ℝ) (A p q)
theorem eadd {F G:ℝ→FieldOp N} {D E:FieldOp N} (hF:EDeriv F D) (hG:EDeriv G E) :
 EDeriv (fun t=>F t+G t) (D+E) := by intro p q; exact (hF p q).add (hG p q)
theorem esub {F G:ℝ→FieldOp N} {D E:FieldOp N} (hF:EDeriv F D) (hG:EDeriv G E) :
 EDeriv (fun t=>F t-G t) (D-E) := by intro p q; exact (hF p q).sub (hG p q)
theorem esmul (c:ℝ) {F:ℝ→FieldOp N} {D:FieldOp N} (hF:EDeriv F D) :
 EDeriv (fun t=>c • F t) (c • D) := by
  intro p q; simpa using (hF p q).const_mul (c:ℂ)
theorem estar {F:ℝ→FieldOp N} {D:FieldOp N} (hF:EDeriv F D) :
 EDeriv (fun t=>star (F t)) (star D) := by
  intro p q; simpa only [Matrix.star_apply] using (hF q p).star

theorem emul {F G:ℝ→FieldOp N} {D E:FieldOp N} (hF:EDeriv F D) (hG:EDeriv G E) :
 EDeriv (fun t=>F t*G t) (D*G 0+F 0*E) := by
  intro p q
  simp only [Matrix.mul_apply,Matrix.add_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _=>(hF p k).mul (hG k q)

theorem eleft (A:FieldOp N) {F:ℝ→FieldOp N} {D:FieldOp N} (hF:EDeriv F D) :
 EDeriv (fun t=>A*F t) (A*D) := by simpa using emul (econst A) hF

theorem esum {ι:Type*} (s:Finset ι) {F:ι→ℝ→FieldOp N} {D:ι→FieldOp N}
 (h:∀ i∈s,EDeriv (F i) (D i)) : EDeriv (fun t=>∑ i∈s,F i t) (∑ i∈s,D i) := by
  intro p q
  simp only [Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun i hi=>h i hi p q

def mark (cut:Lattice N) (e:Lattice N×Fin 4) (X:Matrix (Fin 2) (Fin 2) ℂ) : FieldOp N :=
 tensor (baseMark cut e) (Paper.ad X)
def rawCurve (e:Lattice N×Fin 4) (f:ℝ→SU2) (t:ℝ) : GaugeField N :=
 Function.update (fun _=>1) e (f t)

theorem rawCurve_zero (e:Lattice N×Fin 4) (f:ℝ→SU2) (h0:f 0=1) : rawCurve e f 0=(fun _=>1) := by
  unfold rawCurve; rw [h0]; ext a; by_cases h:a=e <;> simp [h]

def markI (cut:Lattice N) (e:Lattice N×Fin 4) (X:Matrix (Fin 2) (Fin 2) ℂ) (i:Fin 4) : FieldOp N :=
 if i=e.2 then mark cut e X else 0

theorem ehop (cut:Lattice N) (e:Lattice N×Fin 4) (f:ℝ→SU2) (X:Matrix (Fin 2) (Fin 2) ℂ)
 (h0:f 0=1) (hX:∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0) (i:Fin 4) :
 EDeriv (fun t=>hopping cut (rawCurve e f t) i) (markI cut e X i) := by
  intro p q
  by_cases h:i=e.2 <;> simpa [rawCurve,markI,mark,h] using actual_flat_hop_mark_deriv cut e f X h0 hX i p q

def wilsonJet (cut:Lattice N) (e:Lattice N×Fin 4) (X:Matrix (Fin 2) (Fin 2) ℂ) : FieldOp N :=
 ∑ i, ( -(1/2:ℝ) • (markI cut e X i+star (markI cut e X i)) +
  onSpin (gamma i)*((1/2:ℝ) • (markI cut e X i-star (markI cut e X i))))
def HJet (cut:Lattice N) (e:Lattice N×Fin 4) (X:Matrix (Fin 2) (Fin 2) ℂ) : FieldOp N :=
 onSpin gammaFive * wilsonJet cut e X

theorem actual_wilson_deriv (cut:Lattice N) (e:Lattice N×Fin 4) (f:ℝ→SU2) (X:Matrix (Fin 2) (Fin 2) ℂ)
 (h0:f 0=1) (hX:∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0) :
 EDeriv (fun t=>wilson cut (rawCurve e f t)) (wilsonJet cut e X) := by
  unfold wilsonJet Paper.wilson
  have h (i:Fin 4) := ehop cut e f X h0 hX i
  have hh (i:Fin 4) := eadd (esub (econst (1:FieldOp N)) (esmul (1/2:ℝ) (eadd (h i) (estar (h i)))))
    (eleft (onSpin (gamma i)) (esmul (1/2:ℝ) (esub (h i) (estar (h i)))))
  simpa only [zero_sub,zero_add,neg_smul] using eadd (econst (-1:FieldOp N))
    (esum Finset.univ (fun i _=>hh i))

theorem actual_H_deriv (cut:Lattice N) (e:Lattice N×Fin 4) (f:ℝ→SU2) (X:Matrix (Fin 2) (Fin 2) ℂ)
 (h0:f 0=1) (hX:∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0) :
 EDeriv (fun t=>hermitianWilson cut (rawCurve e f t)) (HJet cut e X) := by
  exact eleft (onSpin gammaFive) (actual_wilson_deriv cut e f X h0 hX)

#print axioms actual_wilson_deriv
#print axioms actual_H_deriv
#print axioms emul
#print axioms estar
end ActualHeatWilsonJet432
