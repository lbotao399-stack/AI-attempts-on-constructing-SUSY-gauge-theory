import B7ActualOldVacuumTwoCutGauge432

/-! Actual original P magnetic deck-conjugated endpoint gauge, with the
currently changed axis placed at time axis 3. Other spatial seam
multipliers retained. No-seam proof alone is not enough. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

def cutGaugeSeam (Ω:Fin 4→SU2)(U:Config (2*P))(x:Site (2*P)):SU2 :=
  if x.2.2.2=entryRow P hP then (U (entry P hP (spatial P x)))⁻¹
  else if x.2.2.2=zeroRow P hP then (Ω 3)⁻¹*U (exit P hP (spatial P x))*Ω 3
  else 1

def endpointGauge (Ω:Fin 4→SU2)(g:Site (2*P)→SU2)(e:Link (2*P)):SU2 :=
  if (coord e.1 e.2).val+1=2*P then Ω e.2*g (advance e.1 e.2)*(Ω e.2)⁻¹
  else g (advance e.1 e.2)

def movedSeam (Ω:Fin 4→SU2)(U:Config (2*P))(e:Link (2*P)):SU2 :=
  cutGaugeSeam P hP Ω U e.1*U e*(endpointGauge P Ω (cutGaugeSeam P hP Ω U) e)⁻¹

theorem entrySeam_fixed (Ω:Fin 4→SU2)(U:Config (2*P))(x:Spatial P):
    movedSeam P hP Ω U (entry P hP x)=1:=by
  have h1:posRow P hP≠entryRow P hP:=by intro h;have:=congrArg Fin.val h;simp [posRow,entryRow] at this;omega
  have h2:posRow P hP≠zeroRow P hP:=by intro h;have:=congrArg Fin.val h;simp [posRow,zeroRow] at this;omega
  have hn:(coord (entry P hP x).1 (entry P hP x).2).val+1≠2*P:=by
    simp [entry,coord,siteAt,entryRow];omega
  unfold movedSeam endpointGauge
  rw [if_neg hn]
  change cutGaugeSeam P hP Ω U (siteAt P x (entryRow P hP))*U (entry P hP x)*
    (cutGaugeSeam P hP Ω U (advance (siteAt P x (entryRow P hP)) 3))⁻¹=1
  rw [entry_end]
  simp [cutGaugeSeam,siteAt,spatial,h1,h2]

theorem exitSeam_fixed (Ω:Fin 4→SU2)(U:Config (2*P))(x:Spatial P):
    movedSeam P hP Ω U (exit P hP x)=1:=by
  have h1:exitRow P hP≠entryRow P hP:=by intro h;have:=congrArg Fin.val h;simp [exitRow,entryRow] at this;omega
  have h2:exitRow P hP≠zeroRow P hP:=by intro h;have:=congrArg Fin.val h;simp [exitRow,zeroRow] at this;omega
  have h3:zeroRow P hP≠entryRow P hP:=by intro h;have:=congrArg Fin.val h;simp [zeroRow,entryRow] at this;omega
  have hn:(coord (exit P hP x).1 (exit P hP x).2).val+1=2*P:=by
    simp [exit,coord,siteAt,exitRow];omega
  unfold movedSeam endpointGauge
  rw [if_pos hn]
  change cutGaugeSeam P hP Ω U (siteAt P x (exitRow P hP))*U (exit P hP x)*
    (Ω 3*cutGaugeSeam P hP Ω U (advance (siteAt P x (exitRow P hP)) 3)*(Ω 3)⁻¹)⁻¹=1
  rw [exit_end]
  simp [cutGaugeSeam,siteAt,spatial,h1,h2,h3,mul_assoc]

end B7ActualOldVacuumTwoCut
