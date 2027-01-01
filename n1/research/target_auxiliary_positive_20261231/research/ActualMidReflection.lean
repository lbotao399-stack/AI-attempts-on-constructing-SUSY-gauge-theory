import ActualWilsonHeatRows
import FineCoarseCrossing
import FineReflectionWeight

/-! Exact link-plane reflection on the actual odd-root MID fermion
lattice, induced from the literal fine SITE reflection. -/
namespace Paper.ActualMidReflection
open Step18Aux.Boundary
open Paper.ActualWilsonHeatRows
noncomputable section

variable {N : ℕ+}

def midReflect (axis : Fin 4) (x : Lattice N) : Lattice N :=
  fun i => if i=axis then -x i-1 else x i

theorem midReflect_twice (axis : Fin 4) (x : Lattice N) :
    midReflect axis (midReflect axis x) = x := by
  funext i
  by_cases h : i=axis <;> simp [midReflect,h] <;> abel

theorem val_mid_reflect (hn : N.val ≠ 1) (z : ZMod N.val) :
    (-z-1).val = N.val-1-z.val := by
  have ht := ZMod.val_lt z
  have he : -z-1=-(z+1) := by abel
  rw [he,ZMod.neg_val]
  have hz : (z+1).val = (z.val+1)%N.val := by
    rw [ZMod.val_add,ZMod.val_one'' hn]
  by_cases h : z.val+1<N.val
  · rw [Nat.mod_eq_of_lt h] at hz
    have hnz : z+1≠0 := by intro h0; rw [h0,ZMod.val_zero] at hz; omega
    rw [if_neg hnz,hz]
    omega
  · have he' : z.val+1=N.val := by omega
    rw [he',Nat.mod_self] at hz
    rw [if_pos ((ZMod.val_eq_zero _).mp hz)]
    omega

theorem midReflect_changes_half (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (axis : Fin 4) (x : Lattice N) :
    midPlus P axis (midReflect axis x) ↔ ¬ midPlus P axis x := by
  unfold midPlus
  rw [show midReflect axis x axis = -x axis-1 by simp [midReflect],
    val_mid_reflect (by omega)]
  have := ZMod.val_lt (x axis)
  omega

theorem fineSite_midReflect (hn : N.val ≠ 1) (axis : Fin 4) (x : Lattice N) :
    fineSite (midReflect axis x) = reflectSite axis (fineSite x) := by
  funext i
  apply ZMod.val_injective (N*2 : ℕ+).val
  by_cases h : i=axis
  · subst i
    rw [fineSite_val,show midReflect axis x axis = -x axis-1 by simp [midReflect],
      val_mid_reflect hn,show reflectSite axis (fineSite x) axis = -fineSite x axis by simp [reflectSite],
      ZMod.neg_val]
    have hnz : fineSite x axis ≠ 0 := by
      intro he
      have hv := fineSite_val x axis
      rw [he,ZMod.val_zero] at hv
      omega
    rw [if_neg hnz,fineSite_val]
    have := ZMod.val_lt (x axis)
    change 2 * (N.val - 1 - (x axis).val) + 1 = N.val * 2 - (2 * (x axis).val + 1)
    omega
  · rw [fineSite_val,show midReflect axis x i=x i by simp [midReflect,h],
      reflectSite_tangent axis i _ h,fineSite_val]

/-- The doubled gauge path has exactly two fine steps for a single
coarse step, including the torus seam. -/
theorem fineSite_step (hn : N.val ≠ 1) (x : Lattice N) (i : Fin 4) :
    fineSite (x+unitStep i) =
      fineSite x+unitStep (N:=N*2) i+unitStep (N:=N*2) i := by
  funext j
  apply ZMod.val_injective (N*2 : ℕ+).val
  by_cases h : j=i
  · subst j
    rw [fineSite_val,mid_succ_val hn,val_shift_normal,val_shift_normal,fineSite_val]
    have hx := ZMod.val_lt (x i)
    change 2 * (((x i).val + 1) % N.val) + 1 = (((2 * (x i).val + 1 + 1) % (N.val * 2) + 1) % (N.val * 2))
    by_cases hlt : (x i).val+1<N.val
    · rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (show 2 * (x i).val + 1 + 1 < N.val * 2 by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    · have he : (x i).val+1=N.val := by omega
      rw [he,Nat.mod_self,show 2*(x i).val+1+1=N.val*2 by omega,Nat.mod_self,
        zero_add,Nat.mod_eq_of_lt (by omega)]
  · rw [fineSite_val,val_shift_axis _ j i (Ne.symm h),val_shift_axis _ j i (Ne.symm h),
      fineSite_val]
    simp [unitStep,h]

theorem midReflect_shift_tan (axis i : Fin 4) (x : Lattice N) (h : i ≠ axis) :
    midReflect axis (x+unitStep i)=midReflect axis x+unitStep i := by
  funext j
  by_cases hj : j=axis
  · subst j
    simp [midReflect,unitStep,Pi.single_eq_of_ne (Ne.symm h)]
  · simp [midReflect,hj]

theorem midReflect_shift_norm (axis : Fin 4) (x : Lattice N) :
    midReflect axis (x+unitStep axis)=midReflect axis x-unitStep axis := by
  funext j
  by_cases hj : j=axis
  · subst j
    simp [midReflect,unitStep]
    abel
  · simp [midReflect,unitStep,hj]

/-- Actual SAME-HALF tangential two-link fermion transporter reflection. -/
theorem fermion_reflect_tangent (hn : N.val ≠ 1) (axis i : Fin 4)
    (x : Lattice N) (U : GaugeField (N*2)) (h : i ≠ axis) :
    fermionLinks (reflectGauge axis U) (x,i) = fermionLinks U (midReflect axis x,i) := by
  unfold fermionLinks
  rw [reflectGauge_tangent axis i _ U h,reflectGauge_tangent axis i _ U h,
    reflectSite_shift_tan axis i _ h,← fineSite_midReflect hn]

/-- Actual normal two-link path is reversed and inverted, with both
fine halves in their literal order. -/
theorem fermion_reflect_normal (hn : N.val ≠ 1) (axis : Fin 4)
    (x : Lattice N) (U : GaugeField (N*2)) :
    fermionLinks (reflectGauge axis U) (x,axis) =
      (fermionLinks U (midReflect axis x-unitStep axis,axis))⁻¹ := by
  let y := midReflect axis x-unitStep axis
  have hy : y+unitStep axis=midReflect axis x := by dsimp [y]; abel
  have hs := fineSite_step hn y axis
  rw [hy,fineSite_midReflect hn] at hs
  unfold fermionLinks
  simp only [reflectGauge_normal]
  rw [reflectSite_shift_normal,hs]
  change (U (fineSite y+unitStep axis+unitStep axis-unitStep axis,axis))⁻¹ *
    (U (fineSite y+unitStep axis+unitStep axis-unitStep axis-unitStep axis,axis))⁻¹ =
    (U (fineSite y,axis)*U (fineSite y+unitStep axis,axis))⁻¹
  rw [add_sub_cancel_right,add_sub_cancel_right]
  group

/-- The literal target all-P cut, with just the temporal exit moved
one link backwards by the site sign at P. -/
def retimedCut (P : ℕ) (axis : Fin 4) : Lattice N :=
  fun i => if i=axis then (P:ZMod N.val)-1 else (P:ZMod N.val)

def reflectedRoot (z : ZMod N.val) : ZMod N.val := -(z+1)-1

theorem reflectedRoot_twice (z : ZMod N.val) : reflectedRoot (reflectedRoot z)=z := by
  unfold reflectedRoot
  abel

theorem retimedCut_fixed (P : ℕ) (hN : N.val=2*P) :
    reflectedRoot ((P:ZMod N.val)-1)=(P:ZMod N.val)-1 := by
  have hz : (P:ZMod N.val)+(P:ZMod N.val)=0 := by
    rw [← Nat.cast_add,← two_mul,← hN,ZMod.natCast_self]
  have he : -(P:ZMod N.val)=P := (eq_neg_of_add_eq_zero_left hz).symm
  unfold reflectedRoot
  rw [sub_add_cancel,he]

/-- Upon reflection, the forward temporal edge is re-rooted at the
mirror of its endpoint. The retimed seam sign is unchanged. -/
theorem retimed_normal_sign (P : ℕ) (hN : N.val=2*P)
    (axis : Fin 4) (x : Lattice N) :
    edgeSign (retimedCut P axis) axis (midReflect axis (x+unitStep axis)) =
      edgeSign (retimedCut P axis) axis x := by
  have hfix := retimedCut_fixed (N:=N) P hN
  have he : reflectedRoot (x axis) = (P:ZMod N.val)-1 ↔
      x axis = (P:ZMod N.val)-1 := by
    constructor
    · intro h
      have h' := congrArg reflectedRoot h
      rwa [reflectedRoot_twice,hfix] at h'
    · intro h
      rw [h,hfix]
  unfold edgeSign retimedCut midReflect
  simp only [ite_true,Pi.add_apply,unitStep,Pi.single_eq_same]
  change (if reflectedRoot (x axis) = (P:ZMod N.val)-1 then (-1:ℂ) else 1) =
    if x axis = (P:ZMod N.val)-1 then -1 else 1
  simp only [he]

theorem retimed_tangent_sign (P : ℕ) (axis i : Fin 4) (x : Lattice N) (h : i ≠ axis) :
    edgeSign (retimedCut P axis) i (midReflect axis x) =
      edgeSign (retimedCut P axis) i x := by
  simp [edgeSign,midReflect,h]

theorem retimedCut_val (P : ℕ) (hP : 0<P) (hN : N.val=2*P) (axis : Fin 4) :
    ((retimedCut P axis : Lattice N) axis).val=P-1 := by
  unfold retimedCut
  simp only [ite_true]
  rw [show ((P:ZMod N.val)-1) = (((P-1 : ℕ) : ZMod N.val)) by rw [Nat.cast_sub (show 1≤P by omega),Nat.cast_one], ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual wrap entry has no temporal AP minus after retiming. -/
theorem wrap_no_ap (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (axis : Fin 4) (x : Lattice N) (hx : (x axis).val+1=N.val) :
    edgeSign (retimedCut P axis) axis x = 1 := by
  unfold edgeSign
  rw [if_neg]
  intro h
  have hval := congrArg ZMod.val h
  rw [retimedCut_val P hP hN axis] at hval
  omega

/-- The actual internal exit has the unique temporal AP minus. -/
theorem exit_has_ap (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (axis : Fin 4) (x : Lattice N) (hx : (x axis).val+1=P) :
    edgeSign (retimedCut P axis) axis x = -1 := by
  unfold edgeSign
  rw [if_pos]
  apply ZMod.val_injective N.val
  rw [retimedCut_val P hP hN axis]
  omega

end
end Paper.ActualMidReflection
#print axioms Paper.ActualMidReflection.fineSite_midReflect
#print axioms Paper.ActualMidReflection.fermion_reflect_tangent
#print axioms Paper.ActualMidReflection.fermion_reflect_normal

#print axioms Paper.ActualMidReflection.retimed_normal_sign
#print axioms Paper.ActualMidReflection.wrap_no_ap
#print axioms Paper.ActualMidReflection.exit_has_ap
