import Step05ActualNativeFiniteWindowSum432
import Step05ActualNativeTensorPinnedSubstitution432
import Step05ActualNativeNumberedTensorForce432

/-! Exact injection of a genuine finite numbered coefficient roster into a
larger roster: unrepresented slots are zero, and every represented tuple
is carried with occurrence multiplicity. The root and pinned prices use
the identical physical anchor under the inclusion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I W X:Type}[Fintype R][Fintype I][Fintype W][DecidableEq I][DecidableEq W]
variable {k:ℕ}

def rawTopNativeTensorSlotEmbed432(e:I↪W):(Fin k→I)↪(Fin k→W):=
  ⟨fun q t=>e (q t),fun q q' h=>funext (fun t=>e.injective (congrFun h t))⟩

def rawTopNativeTensorZeroExtend432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r:R)(q:Fin k→W):ℝ:=
  if h:∃p:Fin k→I,rawTopNativeTensorSlotEmbed432 e p=q then T r (Classical.choose h) else 0

theorem rawTopNativeTensorZeroExtendRead432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r:R)(q:Fin k→I):
    rawTopNativeTensorZeroExtend432 e T r (rawTopNativeTensorSlotEmbed432 e q)=T r q:=by
  classical
  unfold rawTopNativeTensorZeroExtend432
  split
  · rename_i h
    rw [(rawTopNativeTensorSlotEmbed432 e).injective (Classical.choose_spec h)]
  · rename_i h
    exact (h ⟨q,rfl⟩).elim

theorem rawTopNativeTensorZeroExtendOutside432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r:R)(q:Fin k→W)
    (hq:q∉(Finset.univ:Finset (Fin k→I)).image (rawTopNativeTensorSlotEmbed432 e)):
    rawTopNativeTensorZeroExtend432 e T r q=0:=by
  classical
  unfold rawTopNativeTensorZeroExtend432
  split
  · rename_i h
    exact (hq (Finset.mem_image.mpr ⟨Classical.choose h,Finset.mem_univ _,Classical.choose_spec h⟩)).elim
  · rfl

theorem rawTopNativeTensorZeroExtendSum432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r:R)(f:(Fin k→W)→ℝ):
    (∑q:Fin k→W,rawTopNativeTensorZeroExtend432 e T r q*f q)=
      ∑q:Fin k→I,T r q*f (rawTopNativeTensorSlotEmbed432 e q):=by
  classical
  rw [rawTopNativeFiniteWindowSplit432 (rawTopNativeTensorSlotEmbed432 e)]
  have hz:(∑q∈(Finset.univ:Finset (Fin k→W)) \ (Finset.univ.image (rawTopNativeTensorSlotEmbed432 e)),
    rawTopNativeTensorZeroExtend432 e T r q*f q)=0:=by
    apply Finset.sum_eq_zero
    intro q hq
    rw [rawTopNativeTensorZeroExtendOutside432 e T r q (Finset.mem_sdiff.mp hq).2,zero_mul]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro q _
  rw [rawTopNativeTensorZeroExtendRead432]

theorem rawTopNativeTensorZeroExtendPolynomial432(e:I↪W)(T:R→(Fin k→I)→ℝ)(v:W→ℝ):
    rawTopNativeTensorPolynomial432 (rawTopNativeTensorZeroExtend432 e T) v=
      rawTopNativeTensorPolynomial432 T (v∘e):=by
  classical
  unfold rawTopNativeTensorPolynomial432
  apply Finset.sum_congr rfl
  intro r _
  exact rawTopNativeTensorZeroExtendSum432 e T r (fun q=>∏t:Fin k,v (q t))

variable [PseudoMetricSpace X]

theorem rawTopNativeTensorZeroExtendAbs432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r:R):
    (fun q=>|rawTopNativeTensorZeroExtend432 e T r q|)=rawTopNativeTensorZeroExtend432 e (fun r q=>|T r q|) r:=by
  funext q
  unfold rawTopNativeTensorZeroExtend432
  split <;> simp_all

theorem rawTopNativeTensorZeroExtendRootMass432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r0:R→X)(w0:W→X)(ρ:ℝ)(r:R):
    (∑q:Fin k→W,rawTopNativeTensorRootWeight432 r0 w0 ρ (rawTopNativeTensorZeroExtend432 e T) r q)=
    ∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 (w0∘e) ρ T r q:=by
  classical
  unfold rawTopNativeTensorRootWeight432
  have h:=rawTopNativeTensorZeroExtendSum432 e (fun r q=>|T r q|) r
    (fun q=>∏t:Fin k,Real.exp (ρ*dist (r0 r) (w0 (q t))))
  rw [←rawTopNativeTensorZeroExtendAbs432 e T r] at h
  exact h

theorem rawTopNativeTensorZeroExtendPinnedMass432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r0:R→X)(w0:W→X)(ρ:ℝ)
    (s:Fin k)(i:I):
    rawTopNativePinnedTensorMass432 r0 w0 ρ (rawTopNativeTensorZeroExtend432 e T) s (e i)=
      rawTopNativePinnedTensorMass432 r0 (w0∘e) ρ T s i:=by
  classical
  unfold rawTopNativePinnedTensorMass432 rawTopNativeTensorRootWeight432
  apply Finset.sum_congr rfl
  intro r _
  have h:=rawTopNativeTensorZeroExtendSum432 e (fun r q=>|T r q|) r
    (fun q=>if q s=e i then ∏t:Fin k,Real.exp (ρ*dist (r0 r) (w0 (q t))) else 0)
  rw [←rawTopNativeTensorZeroExtendAbs432 e T r] at h
  calc
    _=(∑q:Fin k→W,|rawTopNativeTensorZeroExtend432 e T r q| * (if q s=e i then ∏t:Fin k,Real.exp (ρ*dist (r0 r) (w0 (q t))) else 0)):=by
      apply Finset.sum_congr rfl;intro q _
      by_cases he:q s=e i <;> simp [he]
    _=_:=by
      rw [h]
      apply Finset.sum_congr rfl;intro q _
      change |T r q| * (if e (q s)=e i then _ else 0)=_
      by_cases he:q s=i
      · simp [he,Function.comp_def,rawTopNativeTensorSlotEmbed432]
      · have hh:e (q s)≠e i:=fun h=>he (e.injective h)
        simp [he,hh]

theorem rawTopNativeTensorZeroExtendPinnedOutside432(e:I↪W)(T:R→(Fin k→I)→ℝ)(r0:R→X)(w0:W→X)(ρ:ℝ)
    (s:Fin k)(x:W)(hx:∀i:I,e i≠x):
    rawTopNativePinnedTensorMass432 r0 w0 ρ (rawTopNativeTensorZeroExtend432 e T) s x=0:=by
  classical
  unfold rawTopNativePinnedTensorMass432 rawTopNativeTensorRootWeight432
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq:q s=x
  · rw [if_pos hq]
    have hout:q∉(Finset.univ:Finset (Fin k→I)).image (rawTopNativeTensorSlotEmbed432 e):=by
      intro hp
      obtain ⟨p,_,h⟩:=Finset.mem_image.mp hp
      exact hx (p s) ((congrFun h s).trans hq)
    rw [rawTopNativeTensorZeroExtendOutside432 e T r q hout,abs_zero,zero_mul]
  · rw [if_neg hq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorZeroExtendPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorZeroExtendRootMass432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorZeroExtendPinnedMass432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorZeroExtendPinnedOutside432
