import Step05ActualNativeBlochPhysicalMatrix432
import Step05ActualNativeBlochGaugeInjective432
import Step05ActualNativeBlochEnergyReceiver432

/-! Uniform finite cell quotient energy with the original centered
physical curl/noise and actual gauge incidence, for all unit phases. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section

theorem rawTopBlochPhysicalMatrixRead432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)
    (offset:D→RawTopBlochCoord432)(v:RawTopBlochSlot432 L→ℂ)(i:RawTopBlochPhysicalRow432 L):
    (rawTopBlochPhysicalMatrix432 L hL u offset*ᵥv) i=rawTopBlochPhysicalRead432 L hL u offset i v:=
  rawTopBlochMatrixLinearRead432 (rawTopBlochPhysicalLinearRead432 L hL u offset) v i

theorem rawTopBlochGaugeMatrixInjective432 {D:Type}[Fintype D][Nonempty D](L:ℕ)(hL:0<L)
    (u:Fin 4→Circle)(offset:D→RawTopBlochCoord432)(q:RawTopBlochCell432 L→ℂ)
    (h:rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset*ᵥq=0):q=0:=by
  rw [rawTopBlochGaugeMatrixRead432] at h
  have hh:rawTopBlochGaugeData432 L hL (fun k=>(u k:ℂ)) offset q=0:=by
    apply Prod.ext
    · funext r j
      exact congrFun h (.inl (r,j))
    · exact congrFun h (.inr ())
  exact rawTopBlochGaugeDataInjectiveZero432 L hL _ (fun i=>(u i).coe_ne_zero) offset q hh

theorem rawTopBlochGaugeMatrixPhysicalZero432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)
    (u:Fin 4→Circle)(offset:D→RawTopBlochCoord432)(q:RawTopBlochCell432 L→ℂ):
    rawTopBlochPhysicalMatrix432 L hL (fun k=>(u k:ℂ)) offset*ᵥ
      (rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset*ᵥq)=0:=by
  rw [rawTopBlochGaugeMatrixRead432]
  funext i
  rw [rawTopBlochPhysicalMatrixRead432]
  let p:=rawTopBlochGaugeData432 L hL (fun k=>(u k:ℂ)) offset q
  have hp:rawTopBlochJointOfVector432 L (rawTopBlochVectorOfJoint432 L p)=p:=by
    rcases p with ⟨p1,p2⟩
    rfl
  change rawTopBlochPhysicalRead432 L hL (fun k=>(u k:ℂ)) offset i (rawTopBlochVectorOfJoint432 L p)=0
  unfold rawTopBlochPhysicalRead432
  rw [hp]
  obtain ⟨hc,hn⟩:=rawTopBlochGaugePhysicalZero432 L hL _ (fun i=>(u i).coe_ne_zero) offset q
  cases i with
  | inl x=>rcases x with ⟨r,j,k⟩;exact hc r j k
  | inr j=>exact hn j

theorem rawTopBlochQuotientEnergy432 {D:Type}[Fintype D][Nonempty D](L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432):
    ∃B:ℝ,0<B∧∀(u:Fin 4→Circle)(v:RawTopBlochSlot432 L→ℂ),
      ∃q:RawTopBlochCell432 L→ℂ,
        ∑i,‖v i-(rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset*ᵥq) i‖^2≤
            B*∑j,‖(rawTopBlochPhysicalMatrix432 L hL (fun k=>(u k:ℂ)) offset*ᵥv) j‖^2:=by
  obtain ⟨δ,hδ,hfloor⟩:=rawTopBlochJoinedFloor432 L hL offset
  let B:ℝ:=(Fintype.card (RawTopBlochSlot432 L):ℝ)*δ⁻¹^2
  refine ⟨B,by unfold B; positivity,?_⟩
  intro u v
  let R:=rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset
  let F:=rawTopBlochPhysicalMatrix432 L hL (fun k=>(u k:ℂ)) offset
  have hR:∀q,R*ᵥq=0→q=0:=rawTopBlochGaugeMatrixInjective432 L hL u offset
  have hF:∀q,F*ᵥ(R*ᵥq)=0:=rawTopBlochGaugeMatrixPhysicalZero432 L hL u offset
  have hf(w:RawTopBlochSlot432 L→ℂ)(hw:Rᴴ*ᵥw=0):δ*‖w‖≤‖F*ᵥw‖:=by
    refine (hfloor u w).trans ?_
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    cases i with
    | inl j=>exact norm_le_pi_norm (F*ᵥw) j
    | inr j=>
      change ‖(Rᴴ*ᵥw) j‖≤_
      rw [hw]
      simp
  obtain ⟨q,hq⟩:=rawTopNativeMatrixGaugeQuotient432 R F hR hF δ hδ hf v
  exact ⟨q,rawTopNativeCellQuotientEnergy432 (v-R*ᵥq) (F*ᵥv) δ⁻¹ (by positivity) hq⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochQuotientEnergy432
