import ActualOldReversePhysicalOwnerGeometryValues432

/-! Fixed true physical row geometry under the reverse held chart:
same old per-channel actual fine/coarse face and bond keys,
distances, running coefficients and thresholds. Only actual
moving U/V/Q and the genuine current numerical row kernels change.
No reselecting labels after Gaussian z or after default complements.
The fields are genuine actual numerical source arguments, not
new independent fitted rows. Source-only. -/
namespace XuGap.ActualOldReversePhysicalOwnerGeometryValues432
open ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
open scoped Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]

/-- One chart's actual moving numerical values in the given
old fixed true physical row source. Fixed row parameters and
geometry remain exactly those of the same actual prepared stage. -/
def actualOldReverseMovingPhysicalRows432
    (Xref:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (U:Config n)(V:Config m)(Q:B→SU2)
    (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)
    (ellc:Matrix (C×Fin 3) (C×Fin 3) ℝ)
    (M:Matrix (InputRow F B) (CC C) ℝ)(N:Matrix K (CC C) ℝ):
    Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K):=
  {Xref with U:=U,V:=V,Q:=Q,ell:=ell,ellc:=ellc,M:=M,N:=N}

theorem actualOldReverseMovingRowGeometry432
    (Xref:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (U:Config n)(V:Config m)(Q:B→SU2)
    (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)(ellc:Matrix (C×Fin 3) (C×Fin 3) ℝ)
    (M:Matrix (InputRow F B) (CC C) ℝ)(N:Matrix K (CC C) ℝ):
    let X:=actualOldReverseMovingPhysicalRows432 Xref U V Q ell ellc M N
    X.fx=Xref.fx ∧ X.fμ=Xref.fμ ∧ X.fν=Xref.fν ∧
      X.bond=Xref.bond ∧ X.cx=Xref.cx ∧ X.cμ=Xref.cμ ∧ X.cν=Xref.cν ∧
      X.df=Xref.df ∧ X.dc=Xref.dc ∧ X.cd=Xref.cd ∧ X.bf=Xref.bf ∧ X.t=Xref.t ∧
      X.κ=Xref.κ ∧ X.cdc=Xref.cdc ∧ X.bc=Xref.bc ∧ X.tc=Xref.tc ∧ X.rsel=Xref.rsel:=by
  intro X
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Actual rows returned by this fixed-shape constructor
are exactly the six physical rows on the literal moving physical
arguments with the old held geometry/thresholds. -/
theorem actualOldReverseMovingRowRead432
    (Xref:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (U:Config n)(V:Config m)(Q:B→SU2)
    (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)(ellc:Matrix (C×Fin 3) (C×Fin 3) ℝ)
    (M:Matrix (InputRow F B) (CC C) ℝ)(N:Matrix K (CC C) ℝ):
    (actualOldReverseMovingPhysicalRows432 Xref U V Q ell ellc M N).eval=
      physicalRows U V Xref.fx Xref.fμ Xref.fν Xref.cx Xref.cμ Xref.cν Xref.bond Q
        Xref.cd Xref.bf Xref.t Xref.κ Xref.cdc Xref.bc Xref.tc Xref.rsel Xref.df Xref.dc ell ellc M N:=rfl
end
end XuGap.ActualOldReversePhysicalOwnerGeometryValues432
