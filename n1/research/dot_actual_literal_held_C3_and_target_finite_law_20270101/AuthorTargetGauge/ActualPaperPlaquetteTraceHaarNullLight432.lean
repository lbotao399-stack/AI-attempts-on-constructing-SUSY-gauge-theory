import ActualPaperSU2TraceHaarNullLight432
import ActualPortNativeLightGaugePlaquette432
namespace Paper
open YM YM.Lattice Matrix MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def actualPaperRotateLink432 {N:ℕ+}(e:Edge (Site N))(g:YM.CF.SU.E)
    (U:YM.Wilson.Config YM.CF.SU.group N):YM.Wilson.Config YM.CF.SU.group N :=
  fun f=>(if f=e then g else 1)*U f

theorem actualPaperRotateLinkHaar432 {N:ℕ+}(e:Edge (Site N))(g:YM.CF.SU.E):
    MeasurePreserving (actualPaperRotateLink432 e g)
      (YM.Wilson.prior YM.CF.SU.group N) (YM.Wilson.prior YM.CF.SU.group N):=by
  classical
  apply measurePreserving_pi (ι:=Edge (Site N))
  intro f
  exact measurePreserving_mul_left YM.CF.SU.group.probHaar (if f=e then g else 1)

theorem actualPaperRotateFace432 {N:ℕ+}(p:Face (ZMod N.val))(g:YM.CF.SU.E)
    (U:YM.Wilson.Config YM.CF.SU.group N)
    (hn:step p.2.val.2 ≠ (0:Site N)):
    faceValue (actualPaperRotateLink432 (p.1,p.2.val.1) g U) p=g*faceValue U p:=by
  classical
  let x:=p.1
  let i:=p.2.val.1
  let j:=p.2.val.2
  have hij:i≠j:=ne_of_lt p.2.property
  have he1 : (x+step i,j) ≠ (x,i) := by
    intro h; exact hij (congrArg Prod.snd h).symm
  have he2 : (x+step j,i) ≠ (x,i) := by
    intro h; exact hn (add_left_cancel (show x+step j=x+0 from (congrArg Prod.fst h).trans (add_zero x).symm))
  have he3 : (x,j) ≠ (x,i) := by intro h; exact hij (congrArg Prod.snd h).symm
  change travel (actualPaperRotateLink432 (x,i) g U) x (square i j)=g*travel U x (square i j)
  simp only [square,travel,Step.pos_read,Step.neg_read,Step.vec_pos,Step.vec_neg]
  rw [show x+step i+step j-step i=x+step j by abel,
    show x+step i+step j+-step i-step j=x by abel]
  simp [actualPaperRotateLink432,he1,he2,he3,mul_assoc]

/-- All individual face level sets are null for the actual finite link Haar law.
    The condition is exactly that the recurring parallel edge is distinct. -/
theorem actualPaperFaceTraceNull432 {N:ℕ+}(p:Face (ZMod N.val))
    (hn:step p.2.val.2 ≠ (0:Site N))(τ:ℝ)(hτ:τ≠0):
    YM.Wilson.prior YM.CF.SU.group N
      {U:YM.Wilson.Config YM.CF.SU.group N | (YM.CF.SU.fund (faceValue U p)).trace.re=τ}=0:=by
  classical
  let μ:=YM.Wilson.prior YM.CF.SU.group N
  let S:Set (YM.Wilson.Config YM.CF.SU.group N):={U|(YM.CF.SU.fund (faceValue U p)).trace.re=τ}
  have hs : MeasurableSet S := (isClosed_eq
    (Complex.continuous_re.comp (Continuous.matrix_trace
      (YM.CF.SU.fund_cont.comp (YM.Wilson.continuous_travel _ _)))) continuous_const).measurableSet
  let A(n:ℕ)(i:Fin n):Set (YM.Wilson.Config YM.CF.SU.group N):=
    actualPaperRotateLink432 (p.1,p.2.val.1) (actualPaperCayleyGroup432 i.val) ⁻¹' S
  apply ActualOldMeasureUniformFiniteOverlap.vanish μ 2 S A
  · intro n i; exact hs.preimage (actualPaperRotateLinkHaar432 _ _).measurable
  · intro n i; exact (actualPaperRotateLinkHaar432 _ _).measure_preimage hs.nullMeasurableSet
  · intro n U
    let a:=(YM.CF.SU.fund (faceValue U p) 0 0).re
    let b:=(YM.CF.SU.fund (faceValue U p) 0 0).im
    have hcount:=ActualOldCayleyTraceRootCount.count a b τ hτ n
    have hsub : Finset.univ.filter (fun i:Fin n=>U∈ A n i) ⊆
      Finset.univ.filter (fun i:Fin n=>(-2*a-τ)*(i.val:ℝ)^2-4*b*(i.val:ℝ)+(2*a-τ)=0):=by
        intro i hi
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, actualPaperCayleyTrace432 i.val τ (faceValue U p) ?_⟩
        have h := (Finset.mem_filter.mp hi).2
        change (YM.CF.SU.fund (faceValue (actualPaperRotateLink432 _ _ U) p)).trace.re=τ at h
        rw [actualPaperRotateFace432 p _ U hn] at h
        exact h
    have hc: (Finset.univ.filter (fun i:Fin n=>U∈ A n i)).card≤2 :=
      (Finset.card_le_card hsub).trans hcount
    simp only [Set.indicator_apply,Pi.one_apply,Finset.sum_ite,Finset.sum_const_zero,
      add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
end
end Paper
#print axioms Paper.actualPaperRotateLinkHaar432
#print axioms Paper.actualPaperRotateFace432
#print axioms Paper.actualPaperFaceTraceNull432
