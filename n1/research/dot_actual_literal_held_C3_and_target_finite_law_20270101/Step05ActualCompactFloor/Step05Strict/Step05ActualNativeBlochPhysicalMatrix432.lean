import Step05ActualNativeBlochReadMatrix432
import Step05ActualNativeCompactBlochMatrixFloor432

/-! Explicit linear matrix of actual curl and centered noise, joined
with the adjoint of the same gauge matrix; parameter space is the
full compact torus of Bloch phases, not the finite physical period. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section

def rawTopBlochPhysicalRead432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)
    (offset:D→RawTopBlochCoord432)(i:RawTopBlochPhysicalRow432 L)
    (v:RawTopBlochSlot432 L→ℂ):ℂ:=
  let p:=rawTopBlochJointOfVector432 L v
  match i with
  | .inl (r,j,k)=>rawTopBlochCurlData432 L hL u p.1 r j k
  | .inr j=>rawTopBlochNoiseData432 L hL u offset p j

def rawTopBlochPhysicalLinearRead432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)
    (offset:D→RawTopBlochCoord432)(i:RawTopBlochPhysicalRow432 L):
    ((RawTopBlochSlot432 L→ℂ)→ₗ[ℂ]ℂ) where
  toFun:=rawTopBlochPhysicalRead432 L hL u offset i
  map_add' v w:=by
    cases i with
    | inl r=>
      rcases r with ⟨x,j,k⟩
      simp [rawTopBlochPhysicalRead432,rawTopBlochJointOfVector432,rawTopBlochCurlData432,
        rawTopBlochFineLift432,rawTopBlochExtend432,mul_add]
      ring
    | inr j=>
      simp [rawTopBlochPhysicalRead432,rawTopBlochJointOfVector432,rawTopBlochNoiseData432,
        rawTopBlochCenteredLine432,rawTopBlochLine432,rawTopBlochFineLift432,rawTopBlochExtend432,
        mul_add,Finset.sum_add_distrib,add_div]
      ring
  map_smul' z v:=by
    cases i with
    | inl r=>
      rcases r with ⟨x,j,k⟩
      simp [rawTopBlochPhysicalRead432,rawTopBlochJointOfVector432,rawTopBlochCurlData432,
        rawTopBlochFineLift432,rawTopBlochExtend432,smul_eq_mul]
      ring
    | inr j=>
      simp [rawTopBlochPhysicalRead432,rawTopBlochJointOfVector432,rawTopBlochNoiseData432,
        rawTopBlochCenteredLine432,rawTopBlochLine432,rawTopBlochFineLift432,rawTopBlochExtend432,
        smul_eq_mul,mul_left_comm _ z _,←Finset.mul_sum]
      ring

def rawTopBlochPhysicalMatrix432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(offset:D→RawTopBlochCoord432):
    Matrix (RawTopBlochPhysicalRow432 L) (RawTopBlochSlot432 L) ℂ:=
  fun i j=>rawTopBlochPhysicalLinearRead432 L hL u offset i (Pi.single j 1)

def rawTopBlochJoinedMatrix432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→Circle)(offset:D→RawTopBlochCoord432):
    Matrix (RawTopBlochAllRow432 L) (RawTopBlochSlot432 L) ℂ:=
  fun i j=>match i with
  | .inl x=>rawTopBlochPhysicalMatrix432 L hL (fun k=>(u k:ℂ)) offset x j
  | .inr x=>(rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset)ᴴ x j

theorem rawTopBlochJoinedMatrixInjective432 {D:Type}[Fintype D][Nonempty D](L:ℕ)(hL:0<L)
    (u:Fin 4→Circle)(offset:D→RawTopBlochCoord432)(v:RawTopBlochSlot432 L→ℂ)
    (h:rawTopBlochJoinedMatrix432 L hL u offset*ᵥv=0):v=0:=by
  have hP:∀i:RawTopBlochPhysicalRow432 L,rawTopBlochPhysicalRead432 L hL (fun k=>(u k:ℂ)) offset i v=0:=by
    intro i
    have hh:=congrFun h (.inl i)
    change (rawTopBlochPhysicalMatrix432 L hL (fun k=>(u k:ℂ)) offset*ᵥv) i=0 at hh
    unfold rawTopBlochPhysicalMatrix432 at hh
    rw [rawTopBlochMatrixLinearRead432] at hh
    exact hh
  have hG:(rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset)ᴴ*ᵥv=0:=by
    funext i
    exact congrFun h (.inr i)
  apply rawTopBlochPhysicalGaugeKernel432 L hL u offset v
  · intro r i j;exact hP (.inl (r,i,j))
  · intro j;exact hP (.inr j)
  · exact hG

theorem rawTopBlochPhaseContinuous432(L:ℕ)(x:RawTopBlochCoord432):
    Continuous (fun u:Fin 4→Circle=>rawTopBlochCellPhase432 L (fun k=>(u k:ℂ)) x):=by
  unfold rawTopBlochCellPhase432
  apply continuous_finset_prod
  intro i _
  have h:Continuous (fun u:Fin 4→Circle=>(u i:ℂ)):=continuous_subtype_val.comp (continuous_apply i)
  exact h.zpow₀ _ (fun u=>Or.inl (u i).coe_ne_zero)

theorem rawTopBlochExtendContinuous432(L:ℕ)(hL:0<L)(f:RawTopBlochCell432 L→ℂ)(x:RawTopBlochCoord432):
    Continuous (fun u:Fin 4→Circle=>rawTopBlochExtend432 L hL (fun k=>(u k:ℂ)) f x):=by
  unfold rawTopBlochExtend432
  exact (rawTopBlochPhaseContinuous432 L x).mul continuous_const

theorem rawTopBlochGaugeMatrixContinuous432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)
    (offset:D→RawTopBlochCoord432)(i:RawTopBlochSlot432 L)(j:RawTopBlochCell432 L):
    Continuous (fun u:Fin 4→Circle=>rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset i j):=by
  cases i with
  | inl r=>
    rcases r with ⟨r,k⟩
    change Continuous (fun u:Fin 4→Circle=>(Pi.single j (1:ℂ):RawTopBlochCell432 L→ℂ) r-rawTopBlochExtend432 L hL (fun k=>(u k:ℂ))
      (Pi.single j 1) (rawTopBlochShift432 (rawTopBlochCellEmbed432 r) k 1))
    exact continuous_const.sub (rawTopBlochExtendContinuous432 L hL _ _)
  | inr r=>
    change Continuous (fun u:Fin 4→Circle=> -((∑d:D,rawTopBlochExtend432 L hL (fun k=>(u k:ℂ))
      (Pi.single j 1) (offset d))/(Fintype.card D:ℂ)))
    exact (continuous_finset_sum _ (fun d _=>rawTopBlochExtendContinuous432 L hL _ _)).div_const _ |>.neg

theorem rawTopBlochPhysicalMatrixContinuous432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)
    (offset:D→RawTopBlochCoord432)(i:RawTopBlochPhysicalRow432 L)(j:RawTopBlochSlot432 L):
    Continuous (fun u:Fin 4→Circle=>rawTopBlochPhysicalMatrix432 L hL (fun k=>(u k:ℂ)) offset i j):=by
  let p:=rawTopBlochJointOfVector432 L (Pi.single j 1)
  have hA (x:RawTopBlochCoord432)(k:Fin 4):Continuous (fun u:Fin 4→Circle=>rawTopBlochFineLift432 L hL (fun k=>(u k:ℂ)) p.1 x k):=
    rawTopBlochExtendContinuous432 L hL _ _
  cases i with
  | inl r=>
    rcases r with ⟨r,k,m⟩
    change Continuous (fun u:Fin 4→Circle=>rawTopBlochCurlData432 L hL (fun k=>(u k:ℂ)) p.1 r k m)
    unfold rawTopBlochCurlData432
    exact (((hA _ _).add (hA _ _)).sub (hA _ _)).sub (hA _ _)
  | inr k=>
    change Continuous (fun u:Fin 4→Circle=>rawTopBlochNoiseData432 L hL (fun k=>(u k:ℂ)) offset p k)
    unfold rawTopBlochNoiseData432 rawTopBlochCenteredLine432 rawTopBlochLine432
    have h:Continuous (fun u:Fin 4→Circle=>(u k:ℂ)):=continuous_subtype_val.comp (continuous_apply k)
    exact ((continuous_const.sub h).mul continuous_const).add
      ((continuous_finset_sum _ (fun d _=>continuous_finset_sum _ (fun z _=>hA _ _))).div_const _)

theorem rawTopBlochJoinedFloor432 {D:Type}[Fintype D][Nonempty D](L:ℕ)(hL:0<L)(offset:D→RawTopBlochCoord432):
    ∃δ:ℝ,0<δ∧∀(u:Fin 4→Circle)(v:RawTopBlochSlot432 L→ℂ),δ*‖v‖≤‖rawTopBlochJoinedMatrix432 L hL u offset*ᵥv‖:=by
  let C:=fun u=>rawTopBlochJoinedMatrix432 L hL u offset
  have hC:∀i j,Continuous (fun u=>C u i j):=by
    intro i j
    cases i with
    | inl x=>exact rawTopBlochPhysicalMatrixContinuous432 L hL offset x j
    | inr x=>
      change Continuous (fun u:Fin 4→Circle=>star (rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset j x))
      exact (rawTopBlochGaugeMatrixContinuous432 L hL offset j x).star
  exact rawTopNativeCompactMatrixFloor432 C hC (fun u v h=>rawTopBlochJoinedMatrixInjective432 L hL u offset v h)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochJoinedMatrixInjective432
#print axioms Step17Source.Occupied.Marked.rawTopBlochExtendContinuous432

#print axioms Step17Source.Occupied.Marked.rawTopBlochJoinedFloor432
