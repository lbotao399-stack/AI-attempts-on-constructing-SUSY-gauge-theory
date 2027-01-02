import ActualOldComponentHeldRawAgreement432
import ActualOldNativeJoinedDensityUsedIntegral432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (Win:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
variable (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)
variable (Sraw:Finset (Link n))(Zreads:Finset I)
local notation "Used"=>actualOldComponentCoordinates432 Win Sraw Zreads
variable (F:Config n→(Zreads→ℝ)→ℂ)
def actualOldComponentLocalRawZ432 (u:I→ℝ)(z:Used→ℝ):ℂ:=
  F (actualHeldNativeField Win A g Ubar UF frozen (actualHeldCompletion Used z u))
    (fun i:Zreads=>z ⟨i.val,actualOldComponent_Z_mem432 Win Sraw Zreads i.val i.property⟩)
theorem actualOldComponentFullRawZAgreement432
    (hRead:∀V W:Config n,(∀l∈Sraw,V l=W l)→∀z,F V z=F W z)
    (u:I→ℝ)(z:I→ℝ):
    F (actualHeldNativeField Win A g Ubar UF frozen z) (fun i:Zreads=>z i.val)=
      actualOldComponentLocalRawZ432 Win A g Ubar UF frozen Sraw Zreads F u (fun i:Used=>z i.val):=by
  unfold actualOldComponentLocalRawZ432
  apply hRead
  intro l hl
  exact actualOldComponentFullRawAgreement432 Win A g Ubar UF frozen Sraw Zreads z u l hl
theorem actualOldComponentFullRawZIntegral432
    (hRead:∀V W:Config n,(∀l∈Sraw,V l=W l)→∀z,F V z=F W z)
    (u:I→ℝ)(hCov:(Win.cov A).PosDef)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hm:Measurable (actualOldComponentLocalRawZ432 Win A g Ubar UF frozen Sraw Zreads F u))
    (hUsed:Integrable (fun z=>MagneticGrid.originalJoinedDensity944
      (y⁻¹•((Win.cov A).submatrix (fun i:Used=>i.val) (fun i:Used=>i.val))⁻¹) β z*
        actualOldComponentLocalRawZ432 Win A g Ubar UF frozen Sraw Zreads F u z)):
    let Q:=y⁻¹•(Win.cov A)⁻¹
    let P:=y⁻¹•((Win.cov A).submatrix (fun i:Used=>i.val) (fun i:Used=>i.val))⁻¹
    let full:=fun z:I→ℝ=>MagneticGrid.originalJoinedDensity944 Q β z*
        F (actualHeldNativeField Win A g Ubar UF frozen z) (fun i:Zreads=>z i.val)
    Integrable full ∧ (∫z,full z)=
      ∫z:Used→ℝ,MagneticGrid.originalJoinedDensity944 P β z*
        actualOldComponentLocalRawZ432 Win A g Ubar UF frozen Sraw Zreads F u z:=by
  intro Q P full
  have h:=actualOldNativeJoinedDensityUsedIntegral432 (Win.cov A) hCov Used y hy β hβ
    (actualOldComponentLocalRawZ432 Win A g Ubar UF frozen Sraw Zreads F u) hm hUsed
  have he:full=fun z:I→ℝ=>MagneticGrid.originalJoinedDensity944 Q β z*
        actualOldComponentLocalRawZ432 Win A g Ubar UF frozen Sraw Zreads F u (fun i:Used=>z i.val):=by
    funext z
    unfold full
    rw [actualOldComponentFullRawZAgreement432 Win A g Ubar UF frozen Sraw Zreads F hRead u z]
  rw [he]
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldComponentFullRawZAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldComponentFullRawZIntegral432
