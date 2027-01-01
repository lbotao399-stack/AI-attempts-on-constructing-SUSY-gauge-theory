import ActualMidpointDiagonalBlock

/-! Physical half-site channel assembly. Both boundary channels are
retained independently even if P=1. No artificial matrix entries. -/
namespace Paper.ActualMidpointAssembleCross
open Matrix Complex Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualPackedColorChannels Paper.ActualMidpointRawBlock
noncomputable section
variable {N : ℕ+}

abbrev HalfSite (P : ℕ) := {x : Lattice N // midPlus P 3 x}
abbrev HalfRow (P : ℕ) := HalfSite (N:=N) P × SC
abbrev EdgeChannel (P : ℕ) := Bool × HalfSite (N:=N) P × SC

theorem wrap_endpoint (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (p q : HalfSite (N:=N) P) :
    midReflect 3 p.val + unitStep 3 = q.val ↔ p=q ∧ (p.val 3).val=0 := by
  constructor
  · intro h
    have hpneg : ¬midPlus P 3 (midReflect 3 p.val) := by
      intro hh
      exact (midReflect_changes_half P hP hN 3 p.val).mp hh p.property
    have he := mid_entry_index P hP hN 3 (midReflect 3 p.val) hpneg
      (by rw [h]; exact q.property)
    rw [show midReflect 3 p.val 3 = -(p.val 3)-1 by simp [midReflect],
      val_mid_reflect (by omega)] at he
    have hp0 : (p.val 3).val=0 := by
      have := ZMod.val_lt (p.val 3)
      omega
    refine ⟨Subtype.ext ?_,hp0⟩
    rw [← h]
    funext i
    by_cases hi : i=3
    · subst i
      have hz : p.val 3=0 := (ZMod.val_eq_zero _).mp hp0
      simp [midReflect,unitStep,hz]
    · simp [midReflect,unitStep,hi]
  · rintro ⟨rfl,hp0⟩
    have hz : p.val 3=0 := (ZMod.val_eq_zero _).mp hp0
    funext i
    by_cases hi : i=3
    · subst i
      simp [midReflect,unitStep,hz]
    · simp [midReflect,unitStep,hi]

theorem exit_endpoint (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (p q : HalfSite (N:=N) P) :
    q.val + unitStep 3 = midReflect 3 p.val ↔ p=q ∧ (p.val 3).val+1=P := by
  constructor
  · intro h
    have hpneg : ¬midPlus P 3 (midReflect 3 p.val) := by
      intro hh
      exact (midReflect_changes_half P hP hN 3 p.val).mp hh p.property
    have hq := mid_exit_index P hP hN 3 q.val q.property (by rw [h]; exact hpneg)
    have ht := congrFun h 3
    have hv := congrArg ZMod.val ht
    rw [mid_succ_val (by omega),
      show midReflect 3 p.val 3 = -(p.val 3)-1 by simp [midReflect],
      val_mid_reflect (by omega),Nat.mod_eq_of_lt (by omega)] at hv
    have hp : (p.val 3).val+1=P := by
      have := ZMod.val_lt (p.val 3)
      omega
    refine ⟨Subtype.ext ?_,hp⟩
    funext i
    by_cases hi : i=3
    · subst i
      exact ZMod.val_injective N.val (by omega)
    · have hi' := congrFun h i
      simpa [unitStep,midReflect,hi] using hi'.symm
  · rintro ⟨rfl,hp⟩
    funext i
    by_cases hi : i=3
    · subst i
      apply ZMod.val_injective N.val
      rw [mid_succ_val (by omega),show midReflect 3 p.val 3 = -(p.val 3)-1 by simp [midReflect],
        val_mid_reflect (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    · simp [midReflect,unitStep,hi]

/-- Actual wrap and midpoint channel rows on the positive coordinate
carrier, with site delta (not a constant global Gram coupling). -/
def edgeRow (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (f : PField N 3) (e : EdgeChannel (N:=N) P)
    (r : HalfRow (N:=N) P) : ℂ :=
  if r.1=e.2.1 then
    if e.1 then
      if h : (e.2.1.val 3).val+1=P then
        channel (plusProj 3) (midRow e.2.1.val 3 (by omega) f) r.2 e.2.2
      else 0
    else
      if h : (e.2.1.val 3).val=0 then
        channel (minusProj 3) (wrapRow (midReflect 3 e.2.1.val) 3 (by
          rw [show midReflect 3 e.2.1.val 3 = -(e.2.1.val 3)-1 by simp [midReflect],
            val_mid_reflect (by omega)]
          omega) f) r.2 e.2.2
      else 0
  else 0

/-- Literal packed negative→positive entry equals the complete site
channel sum for the two unrelated positive half fields. -/
theorem physical_cross_all_channels (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (fx fy : PField N 3)
    (p q : HalfSite (N:=N) P) (s t : Fin 4) (a b : Fin 3) :
    packedCross P (fermionLinks (merge G fx (reflectHalf N 3 fy)))
      (midReflect 3 p.val) q.val s t a b =
      -(∑ e : EdgeChannel (N:=N) P,
        edgeRow P hP hN fy e (p,(s,a)) *
        star (edgeRow P hP hN fx e (q,(t,b)))) := by
  classical
  have hpneg : ¬midPlus P 3 (midReflect 3 p.val) := by
    intro hh
    exact (midReflect_changes_half P hP hN 3 p.val).mp hh p.property
  rw [physical_packed_cross_shared_color P hP hN G fx fy _ _ s t a b hpneg q.property]
  simp only [Fintype.sum_prod_type]
  have hsum (k : Bool) :
      (∑ z : HalfSite (N:=N) P, ∑ c : SC,
        edgeRow P hP hN fy (k,z,c) (p,(s,a)) *
          star (edgeRow P hP hN fx (k,z,c) (q,(t,b)))) =
      ∑ c : SC, edgeRow P hP hN fy (k,p,c) (p,(s,a)) *
          star (edgeRow P hP hN fx (k,p,c) (q,(t,b))) := by
    rw [Finset.sum_eq_single p]
    · intro z _ hz
      simp [edgeRow,Ne.symm hz]
    · simp
  simp_rw [hsum]
  rw [Fintype.sum_bool]
  by_cases hpq : p=q
  · subst q
    by_cases h0 : (p.val 3).val=0 <;> by_cases h1 : (p.val 3).val+1=P
    all_goals simp [edgeRow,wrap_endpoint P hP hN,exit_endpoint P hP hN,h0,h1,neg_add_rev,
      add_comm]
  · simp [edgeRow,wrap_endpoint P hP hN,exit_endpoint P hP hN,hpq,Ne.symm hpq]

end
end Paper.ActualMidpointAssembleCross
#print axioms Paper.ActualMidpointAssembleCross.wrap_endpoint
#print axioms Paper.ActualMidpointAssembleCross.exit_endpoint
#print axioms Paper.ActualMidpointAssembleCross.physical_cross_all_channels
