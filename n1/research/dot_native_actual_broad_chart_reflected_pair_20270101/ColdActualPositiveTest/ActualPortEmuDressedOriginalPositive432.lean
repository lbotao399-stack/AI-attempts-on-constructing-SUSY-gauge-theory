import ActualPortEmuDressedOriginalInRegion432
/-! A literal positive-time collar for the physical word pays the
original Fixed.positiveRegion: every actual four-step plaquette vertex
has time coordinate at the node or up to two positive lattice steps.
No selected time plane or artificial support is introduced. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortPhysicalSquareTimeRange432(N:Side)(x:Site (More N))(i rho sigma:Axis)
    (hx:0<(x i).val)(hcap:(x i).val+2<N.val)
    (y:Site (More N))(hy:y∈visits x (square rho sigma)):
    0<(y i).val∧(y i).val<N.val:=by
  have hcoord:∀k:Axis,(step k:Site (More N)) i=((if k=i then 1 else 0:ℕ):ZMod (More N).val):=by
    intro k
    rw [step_apply]
    by_cases h:k=i
    · subst k; simp only [ite_true,Nat.cast_one]
    · simp only [if_neg h,if_neg (Ne.symm h),Nat.cast_zero]
  have hsmall (k:ℕ)(hk:k≤2):
      0<((x i)+(k:ZMod (More N).val)).val ∧ ((x i)+(k:ZMod (More N).val)).val<N.val:=by
    have hlt:(x i).val+k<(More N).val:=by
      change (x i).val+k<N.val*2
      omega
    rw [←ZMod.natCast_zmod_val (x i),←Nat.cast_add,ZMod.val_natCast_of_lt hlt]
    omega
  have h1:x+step rho+step sigma-step rho=x+step sigma:=by abel
  have h2:x+step rho+step sigma-step rho-step sigma=x:=by abel
  simp only [visits,square,Step.vec_pos,Step.vec_neg,←sub_eq_add_neg,h1,add_sub_cancel_right,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact ⟨hx,by omega⟩
  · rw [Pi.add_apply,hcoord]
    exact hsmall _ (by split_ifs <;> omega)
  · rw [Pi.add_apply,Pi.add_apply,hcoord,hcoord,add_assoc,←Nat.cast_add]
    exact hsmall _ (by split_ifs <;> omega)
  · rw [Pi.add_apply,hcoord]
    exact hsmall _ (by split_ifs <;> omega)
  · exact ⟨hx,by omega⟩

theorem actualPortPhysicalReadRosterPositive432 {N:Side}(w:List (Site N×ActualPortFieldLight432))(i:Axis)
    (h:∀ a∈w,0<((node a.1) i).val∧((node a.1) i).val+2<N.val):
    actualPortPhysicalWordReadFinset432 w⊆YM.CF.Fixed.positiveRegion (N:=N) i:=by
  intro y hy
  have hy':y∈actualPortPhysicalWordReadRegion432 w:=by rw [actualPortPhysicalWordReadRegionFinset432]; exact hy
  obtain ⟨a,ha,rho,sigma,hy'⟩:=hy'
  have hh:=h a ha
  have hr:=actualPortPhysicalSquareTimeRange432 N (node a.1) i rho sigma hh.1 hh.2 y hy'
  simpa [YM.CF.Fixed.positiveRegion] using hr

theorem actualPortEmuDressedOriginalPositive432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(i:Axis)
    (h:∀ a∈w,0<((node a.1) i).val∧((node a.1) i).val+2<(CSide m B).val)
    (hp:actualPortPhysicalWordParity432 w=false):
    YM.CF.Fixed.PositiveTest i (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w):=by
  have hs:=actualPortEmuDressedOriginalInRegion432 X o t R hR ord d Z hZ w
  rw [hp] at hs
  exact hs.enlarge _ (actualPortPhysicalReadRosterPositive432 w i h)
end
end Paper
#print axioms Paper.actualPortPhysicalSquareTimeRange432
#print axioms Paper.actualPortPhysicalReadRosterPositive432
#print axioms Paper.actualPortEmuDressedOriginalPositive432
