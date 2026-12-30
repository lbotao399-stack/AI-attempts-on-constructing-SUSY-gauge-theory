import ActualHeatNativeLocalJet432
import Paper.Step03
noncomputable section
open Matrix Paper ActualHeatFlatBinding432 ActualHeatWilsonJet432 ActualHeatNativeLocalJet432
namespace ActualHeatHardTwoLocalJet432
variable {N:ℕ+}

theorem fine_val (x:Paper.Lattice N) (i:Fin 4) : (Paper.fineSite x i).val=2*(x i).val+1 := by
  unfold Paper.fineSite
  rw [ZMod.val_natCast]
  have hx:=ZMod.val_lt (x i)
  change (2*(x i).val+1)%(N.val*2)=_
  exact Nat.mod_eq_of_lt (by omega)

theorem fine_site_injective : Function.Injective (Paper.fineSite (N:=N)) := by
  intro x y h
  funext i
  apply ZMod.val_injective
  have hh:=congrArg (fun z:Paper.Lattice (N*2)=>(z i).val) h
  rw [fine_val,fine_val] at hh
  omega

theorem second_not_first (x y:Paper.Lattice N) (i:Fin 4) :
 Paper.fineSite x+unitStep (N:=N*2) i≠Paper.fineSite y := by
  intro h
  have hh:=congrArg (fun z:Paper.Lattice (N*2)=>(z i).val) h
  change ((Paper.fineSite x i)+unitStep (N:=N*2) i i).val=(Paper.fineSite y i).val at hh
  have hmod:1<(N*2:ℕ+).val := by have hn:=N.pos; change 1<N.val*2; omega
  simp only [Paper.unitStep,Pi.single_eq_same] at hh
  rw [ZMod.val_add,fine_val,fine_val,ZMod.val_one'' (by omega)] at hh
  have hx:=ZMod.val_lt (x i)
  have hy:=ZMod.val_lt (y i)
  change (2*(x i).val+1+1)%(N.val*2)=2*(y i).val+1 at hh
  by_cases he:(x i).val+1=N.val
  · rw [show 2*(x i).val+1+1=N.val*2 by omega,Nat.mod_self] at hh
    omega
  · rw [Nat.mod_eq_of_lt (by omega : 2*(x i).val+1+1<N.val*2)] at hh
    omega

def fineFirst (e:Paper.Lattice N×Fin 4) : Paper.Lattice (N*2)×Fin 4 := (Paper.fineSite e.1,e.2)

theorem fine_first_injective : Function.Injective (fineFirst (N:=N)) := by
  intro x y h
  exact Prod.ext (fine_site_injective (congrArg Prod.fst h)) (congrArg (fun z:Paper.Lattice (N*2)×Fin 4=>z.2) h)

def fineCurve (e:Paper.Lattice N×Fin 4) (f:ℝ→SU2) (t:ℝ) : GaugeField (N*2) :=
 Function.update (fun _=>(1:SU2)) (fineFirst e) (f t)

theorem actual_fine_curve_links (e:Paper.Lattice N×Fin 4) (f:ℝ→SU2) (t:ℝ) :
 fermionLinks (fineCurve e f t)=rawCurve e f t := by
  classical
  funext r
  have hn:(Paper.fineSite r.1+unitStep r.2,r.2)≠fineFirst e := by
    intro h
    exact second_not_first r.1 e.1 r.2 (congrArg Prod.fst h)
  unfold fermionLinks fineCurve rawCurve
  rw [Function.update_of_ne hn]
  by_cases h:r=e
  · subst r
    change Function.update (fun _=>(1:SU2)) (fineFirst e) (f t) (fineFirst e)*1 = _
    rw [Function.update_self,Function.update_self,mul_one]
  · have he:fineFirst r≠fineFirst e:=fun hh=>h (fine_first_injective hh)
    change Function.update (fun _=>(1:SU2)) (fineFirst e) (f t) (fineFirst r)*1 = _
    rw [Function.update_of_ne he,Function.update_of_ne h,one_mul]

/-- Literal linked, doubled fine physical scalar: every local finite
polynomial first jet vanishes on a true single fine constituent turn. -/
theorem actual_fine_local_polynomial_stationary (cut:Paper.Lattice N) (e:Paper.Lattice N×Fin 4)
 (f:ℝ→SU2) (X:Matrix (Fin 2) (Fin 2) ℂ) (h0:f 0=1)
 (hX:∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0)
 (m:ℕ) (coeff:ℕ→ℂ) (p q:Base N) :
 HasDerivAt (fun t=>∑ n∈Finset.range m,coeff n * ptr ((hermitianWilson cut (fermionLinks (fineCurve e f t)))^n) p q) 0 0 := by
  simpa only [actual_fine_curve_links] using actual_local_polynomial_stationary cut e f X h0 hX m coeff p q

#print axioms fine_val
#print axioms fine_site_injective
#print axioms second_not_first
#print axioms fine_first_injective
#print axioms actual_fine_curve_links
#print axioms actual_fine_local_polynomial_stationary
end ActualHeatHardTwoLocalJet432
