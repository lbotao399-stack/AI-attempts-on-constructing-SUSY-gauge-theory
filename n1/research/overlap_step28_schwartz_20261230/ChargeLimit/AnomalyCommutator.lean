import ChargeLimit.AnomalyOperators

/-! The canonical commutators on compact and noncompact tests. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}

lemma d2_eq (i j : Fin 4) (f : Test) (u : X) :
    d i (d j f) u = fderiv ℝ (fderiv ℝ f) u (e i) (e j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := (f.smooth ⊤).fderiv_right (by simp)
  rw [d_eq,show ⇑(d j f) = fun v => fderiv ℝ f v (e j) from rfl]
  rw [fderiv_clm_apply (hd.differentiable (by simp) u) (differentiableAt_const (e j))]
  simp

lemma dd (i j : Fin 4) : d i * d j = d j * d i := by
  apply LinearMap.ext
  intro f
  ext u
  rw [Module.End.mul_apply,Module.End.mul_apply,d2_eq,d2_eq]
  exact (f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp) (e i) (e j)

def field (i j : Fin 4) : EndTest := x i * d j

lemma field_cont (i j : Fin 4) : Continuous (field i j) :=
  (x_cont i).comp (d_cont j)

lemma field_eq (i j : Fin 4) (f : Test) (u : X) :
    field i j f u = u i • fderiv ℝ f u (e j) := x_eq i _ _

lemma normal (i j k l : Fin 4) :
    field i j * field k l = x i * x k * (d j * d l) +
      if j = k then field i l else 0 := by
  rw [field,field,field,mul_assoc,← mul_assoc (d j),dx,add_mul,mul_add]
  split <;> simp [mul_assoc]

lemma bracket (i j k l : Fin 4) :
    field i j * field k l - field k l * field i j =
      (if j = k then field i l else 0) - (if l = i then field k j else 0) := by
  rw [normal,normal,xx k i,dd l j,add_sub_add_left_eq_sub]

end ChargeLimit.Anomaly
