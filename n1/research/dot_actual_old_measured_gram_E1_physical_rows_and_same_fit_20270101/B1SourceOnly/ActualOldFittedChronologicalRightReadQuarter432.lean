import ActualOldCompleteOneLabelArrayQuarter432
import ActualOldSameFitConjugatedPhysicalColumnCoordinates432

/-! The exact Eq8 projected right side comes from the same
unprojected chronological A_q and D_q and one complete reading
P, and its induced action is forced by that fit, not assumed
to be the coefficientwise action on projected readings. -/
noncomputable section
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter Recon.Quarter
namespace WeightTurn
variable (W:ActualOldFittedInducedColumnCoordinates432)
variable {A:Type*}[AddCommGroup A][Module ℂ A]

theorem actualOldFittedChronologicalRightReadQuarter432
    (d i N:ℕ)
    (P:A→ₗ[ℂ](Fin (W.readings d)→ℂ))
    (D:(Fin (W.n d)→ℂ)→ₗ[ℂ]A)(raw:Label→ₗ[ℂ]A)
    (Q:A→ₗ[ℂ]A)
    (hB:∀x,W.B d i N x=P (D x))
    (hA:∀v,W.A d i N v=P (raw v))
    (hKernel:∀a,P a=0→P (Q a)=0)
    (hD:∀x,D (actualOldCoordQuarter432 W d x)=Q (D x))
    (hRaw:∀v,raw (lQuarter v)=Q (raw v))(v:Label):
    W.A d i N (lQuarter v)=actualOldReadQuarter432 W d i N (W.A d i N v):=by
  let x:Fin (W.n d)→ℂ:=(W.B d i N).symm (W.A d i N v)
  have hx:P (D x)=P (raw v):=by
    rw [←hB,←hA]
    exact (W.B d i N).apply_symm_apply _
  have hz:P (D x-raw v)=0:=by rw [map_sub,hx,sub_self]
  have hq:=hKernel _ hz
  rw [map_sub,map_sub,←hD,←hRaw,sub_eq_zero] at hq
  rw [hA,actualOldReadQuarter432]
  exact hq.symm.trans (hB _).symm

end WeightTurn
