import ActualRegularHeatRows
import FineCoarseCrossing

/-! Literal hard-two link geometry. Vary the *first* fine constituent
at its odd-root site, with actual periodic representatives, leaving
every other coarse link exactly unchanged. This asserts no regularity
of the varied field (admitted endpoints are separately required). -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix YM.CF YM.CF.Lat
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

theorem fineSite_injective : Function.Injective (fineSite (N:=N)) := by
  intro x y h
  funext i
  apply ZMod.val_injective
  have hh := congrArg (fun z:Paper.Lattice (N*2)=> (z i).val) h
  rw [Boundary.fineSite_val,Boundary.fineSite_val] at hh
  omega

/-- The second constituent starts at an even vertex in its own
direction; it cannot be anyone's first constituent with that direction. -/
theorem second_ne_first (x y:Paper.Lattice N) (i:Fin 4) :
    fineSite x+unitStep (N:=N*2) i ≠ fineSite y := by
  intro h
  have hh := congrArg (fun z:Paper.Lattice (N*2)=> (z i).val) h
  rw [Boundary.val_shift_normal (N:=N),Boundary.fineSite_val,Boundary.fineSite_val] at hh
  have hx := ZMod.val_lt (x i)
  have hy := ZMod.val_lt (y i)
  have hn := N.pos
  change ((2*(x i).val+1+1)%(N.val*2))=2*(y i).val+1 at hh
  by_cases he : (x i).val+1=N.val
  · rw [show 2*(x i).val+1+1=N.val*2 by omega,Nat.mod_self] at hh
    omega
  · rw [Nat.mod_eq_of_lt (by omega : 2*(x i).val+1+1<N.val*2)] at hh
    omega

def fineFirst (e:Paper.Lattice N × Fin 4) : Paper.Lattice (N*2) × Fin 4 :=
  (fineSite e.1,e.2)

theorem fineFirst_injective : Function.Injective (fineFirst (N:=N)) := by
  intro x y h
  exact Prod.ext (fineSite_injective (congrArg Prod.fst h)) (congrArg (fun z:Paper.Lattice (N*2)×Fin 4=>z.2) h)

theorem first_change_links (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (g:SU2) :
    fermionLinks (Function.update U (fineFirst e) g)=
      Function.update (fermionLinks U) e (g*U (fineSite e.1+unitStep e.2,e.2)) := by
  classical
  funext r
  have hn : (fineSite r.1+unitStep (N:=N*2) r.2,r.2) ≠ fineFirst e := by
    intro h
    have hh := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    exact second_ne_first r.1 e.1 r.2 hh
  unfold fermionLinks
  rw [Function.update_of_ne hn]
  by_cases h : r=e
  · subst r
    rw [Function.update_self]
    change Function.update U (fineFirst e) g (fineFirst e)*_ = _
    rw [Function.update_self]
  · have he : fineFirst r≠fineFirst e := fun hh=>h (fineFirst_injective hh)
    rw [Function.update_of_ne h]
    change Function.update U (fineFirst e) g (fineFirst r)*_ = _
    rw [Function.update_of_ne he]
    rfl

/-- Left multiplication at the fine first constituent agrees exactly
with a left multiplication of the linked coarse transporter. -/
theorem first_left_change (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (g:SU2) :
    fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e)))=
      Function.update (fermionLinks U) e (g*fermionLinks U e) := by
  rw [first_change_links,mul_assoc]
  rfl

/-- An actual changed Wilson H entry must be adjacent to the marked
coarse root. No gauge-law substitution or exceptional extension. -/
theorem H_change_row_support (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (g:SU2) (p q a:Component N) (ha:a.1=e.1)
    (hp:1<dist a p) :
    actualH cut (Function.update U e g) p q=actualH cut U p q := by
  have h := (Hlocal Paper.adjointHom cut).localU p q (Function.update U e g) U
  simp_rw [Paper.hermitian_is] at h
  apply h
  intro r hr _
  rw [Function.update_of_ne]
  intro he
  subst r
  have hh : YM.Lattice.separation p.1 e.1 ≤ 1 := hr
  change Paper.distance a.1 p.1>1 at hp
  rw [ha] at hp
  have hc : Paper.distance p.1 e.1=Paper.distance e.1 p.1 := YM.Lattice.separation_comm _ _
  exact (not_le.mpr hp) (hc ▸ hh)

theorem H_change_col_support (cut:Paper.Lattice N) (U:GaugeField N)
    (e:Paper.Lattice N×Fin 4) (g:SU2) (p q a:Component N) (ha:a.1=e.1)
    (hq:1<dist a q) (hU:Regular U) (hV:Regular (Function.update U e g)) :
    actualH cut (Function.update U e g) p q=actualH cut U p q := by
  have he := H_change_row_support cut U e g q p a ha hq
  have h1 := congrArg (fun X:FieldOp N=>X p q) (actual_safe cut U hU).self.star_eq
  have h2 := congrArg (fun X:FieldOp N=>X p q) (actual_safe cut (Function.update U e g) hV).self.star_eq
  rw [Matrix.star_apply] at h1 h2
  rw [←h2,he,h1]

#print axioms fineSite_injective
#print axioms second_ne_first
#print axioms first_change_links
#print axioms first_left_change
#print axioms H_change_row_support
#print axioms H_change_col_support
end Step18Aux.LocalHeat.Mark
