import XuGap.OriginalCanonicalRGContactPath851
import XuGap.ActualStationaryCompleteRepairRead944

/-! Literal all-rank ordered contact source on the full actual raw +
one-global-instruction/site-frame/priority observer. No normalization
denominator other than the supplied original carried bare ket weight.
The physical original U02 source instantiation is the separate primary
source-level bridge, not a rebuilt OccupiedLaws import. -/
noncomputable section
namespace XuGap.OriginalCanonicalRGSource851
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948

variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {K:Type*}[Fintype K] {S O:Type*} {y:ℝ}
variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]
variable {I J:Type}

/-- The complete sampled record is not shortened when a signed source
or pulled contact covector reads it. -/
abbrev FullRecord (O : Type*) (len : C → ℕ) (Aux G X : Type*) :=
  O × Colours len × (Aux → G) × (X → SU2) × (X → ℝ)

theorem complete_ordered_contact_read
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (len:C→ℕ)
    (P : FullRecord O len Aux G X → ContactPath I J)
    (F : FullRecord O len Aux G X → Ket I)
    (w : FullRecord O len Aux G X → ℂ)
    (a : FullRecord O len Aux G X → Bra J) (x:S) :
    completeRepairRead (Aux:=Aux) (G:=G) (X:=X) D len
      (fun o c u v p =>
        (w (o,c,u,v,p) • F (o,c,u,v,p)) ((P (o,c,u,v,p)).eval (a (o,c,u,v,p)))) x =
    completeRepairRead (Aux:=Aux) (G:=G) (X:=X) D len
      (fun o c u v p =>
        canonical (P (o,c,u,v,p)).rows (w (o,c,u,v,p) • F (o,c,u,v,p))
          (contactWord (P (o,c,u,v,p)).contacts (a (o,c,u,v,p)))) x := by
  have h := ContactPath.history_read P F w a
  have h' : (fun o c u v p =>
      (w (o,c,u,v,p) • F (o,c,u,v,p)) ((P (o,c,u,v,p)).eval (a (o,c,u,v,p)))) =
    (fun o c u v p =>
      canonical (P (o,c,u,v,p)).rows (w (o,c,u,v,p) • F (o,c,u,v,p))
        (contactWord (P (o,c,u,v,p)).contacts (a (o,c,u,v,p)))) := by
    funext o c u v p
    exact congrFun h (o,c,u,v,p)
  rw [h']

end XuGap.OriginalCanonicalRGSource851
end
#print axioms XuGap.OriginalCanonicalRGSource851.complete_ordered_contact_read
