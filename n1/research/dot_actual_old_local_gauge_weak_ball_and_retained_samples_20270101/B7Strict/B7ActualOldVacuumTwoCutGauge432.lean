import B7ActualOldLocalMagneticReadHaar432
import Mathlib.Tactic

/-! OA Gram Plane actual 2P time representatives shifted into Fin(2P).
Time axis 3, t=1−P becomes 0, t=0 becomes P−1,
t=1 becomes P, t=P becomes 2P−1. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01
variable (P:ℕ)(hP:2≤P)
variable [NeZero (2*P)]
abbrev Spatial := Fin (2*P) × Fin (2*P) × Fin (2*P)

def siteAt (x:Spatial P)(t:Fin (2*P)):Site (2*P):=(x.1,x.2.1,x.2.2,t)
def spatial (x:Site (2*P)):Spatial P:=(x.1,x.2.1,x.2.2.1)
def zeroRow : Fin (2*P) := ⟨0,by omega⟩
def entryRow : Fin (2*P) := ⟨P-1,by omega⟩
def posRow : Fin (2*P) := ⟨P,by omega⟩
def exitRow : Fin (2*P) := ⟨2*P-1,by omega⟩

def entry (x:Spatial P):Link (2*P):=(siteAt P x (entryRow P hP),3)
def exit (x:Spatial P):Link (2*P):=(siteAt P x (exitRow P hP),3)
def cutGauge (U:Config (2*P))(x:Site (2*P)):SU2 :=
  if x.2.2.2=entryRow P hP then (U (entry P hP (spatial P x)))⁻¹
  else if x.2.2.2=zeroRow P hP then U (exit P hP (spatial P x))
  else 1

def moved (U:Config (2*P))(e:Link (2*P)):SU2 :=
  cutGauge P hP U e.1 * U e * (cutGauge P hP U (advance e.1 e.2))⁻¹

theorem entry_end (x:Spatial P):
    advance (siteAt P x (entryRow P hP)) 3=siteAt P x (posRow P hP):=by
  have ht:entryRow P hP+1=posRow P hP:=by
    apply Fin.ext
    simp [entryRow,posRow,Fin.val_add,Nat.mod_eq_of_lt (by omega:1<2*P)]
    have hp:P-1+1=P:=by omega
    rw [hp,Nat.mod_eq_of_lt (by omega : P<2*P)]
  simp [advance,siteAt,ht]

theorem exit_end (x:Spatial P):
    advance (siteAt P x (exitRow P hP)) 3=siteAt P x (zeroRow P hP):=by
  have ht:exitRow P hP+1=zeroRow P hP:=by
    apply Fin.ext
    simp [exitRow,zeroRow,Fin.val_add,Nat.mod_eq_of_lt (by omega:1<2*P)]
    have : 2*P-1+1=2*P:=by omega
    simp [this]
  simp [advance,siteAt,ht]

theorem entry_fixed (U:Config (2*P))(x:Spatial P):
    moved P hP U (entry P hP x)=1:=by
  have h1:posRow P hP≠entryRow P hP:=by intro h;have:=congrArg Fin.val h; simp [posRow,entryRow] at this;omega
  have h2:posRow P hP≠zeroRow P hP:=by intro h;have:=congrArg Fin.val h;simp [posRow,zeroRow] at this;omega
  change cutGauge P hP U (siteAt P x (entryRow P hP)) * U (entry P hP x) * (cutGauge P hP U (advance (siteAt P x (entryRow P hP)) 3))⁻¹=1
  rw [entry_end]
  simp [cutGauge,siteAt,spatial,h1,h2]

theorem exit_fixed (U:Config (2*P))(x:Spatial P):
    moved P hP U (exit P hP x)=1:=by
  have h1:exitRow P hP≠entryRow P hP:=by intro h;have:=congrArg Fin.val h;simp [exitRow,entryRow] at this;omega
  have h2:exitRow P hP≠zeroRow P hP:=by intro h;have:=congrArg Fin.val h;simp [exitRow,zeroRow] at this;omega
  have h3:zeroRow P hP≠entryRow P hP:=by intro h;have:=congrArg Fin.val h;simp [zeroRow,entryRow] at this;omega
  change cutGauge P hP U (siteAt P x (exitRow P hP)) * U (exit P hP x) * (cutGauge P hP U (advance (siteAt P x (exitRow P hP)) 3))⁻¹=1
  rw [exit_end]
  simp [cutGauge,siteAt,spatial,h1,h2,h3]

end B7ActualOldVacuumTwoCut

#print axioms B7ActualOldVacuumTwoCut.entry_fixed
#print axioms B7ActualOldVacuumTwoCut.exit_fixed
