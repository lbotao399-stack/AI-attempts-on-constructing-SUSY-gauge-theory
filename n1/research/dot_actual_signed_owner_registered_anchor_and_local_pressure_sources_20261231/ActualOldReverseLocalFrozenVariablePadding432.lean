import ActualCompleteRawRosterReindex
import ActualOldReverseCompleteRawRecordConstructor432

/-! Actual variable frozen subset of one fixed legitimate declared
local raw-query support. The same true physical key embedding
I→Link n is retained; on each held tag only the actual generated
frozen subset is passed to the physical callback. Dummy coordinates
are independent normalized Haar for the proof, not additional
physical reads or changes of Used. F is fixed by the original
record/held tags before any numerical Haar or Gaussian draw.
Source-only. -/
namespace XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap ActualCompleteRawRosterReindex
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link gaugeHaar)
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {I:Type*}[Fintype I]{n:ℕ}

/-- The literal physical read projection on the same declared
potential key list. This is a proof container for unused Haar,
never a declaration that dummy links are physical overlap reads. -/
def actualOldReverseLocalFrozenRestrict432 (e:I↪Link n)(F:Finset (Link n))
    (V:I→SU2):{i:I//e i∈F}→SU2:=fun i=>V i.val

theorem actualOldReverseLocalFrozenRestrictPreserving432
    (e:I↪Link n)(F:Finset (Link n)):
    MeasurePreserving (actualOldReverseLocalFrozenRestrict432 e F)
      (Measure.pi fun _ :I=>gaugeHaar)
      (Measure.pi fun _ :{i:I//e i∈F}=>gaugeHaar):=by
  classical
  let I0:Type:={i:I//e i∈F}
  let J0:Type:={i:I//e i∉F}
  let k:I0⊕J0≃I:=queryComplementEquiv (fun i:I=>e i∈F)
  let K:=rosterEquiv k
  have hK:=rosterEquiv_preserving k
  have hsplit:=measurePreserving_sumPiEquivProdPi (fun _ :I0⊕J0=>gaugeHaar)
  have hfst:MeasurePreserving (Prod.fst : (I0→SU2)×(J0→SU2)→(I0→SU2))
      ((Measure.pi fun _ :I0=>gaugeHaar).prod (Measure.pi fun _ :J0=>gaugeHaar))
      (Measure.pi fun _ :I0=>gaugeHaar):=measurePreserving_fst
  have hproj:Measurable (actualOldReverseLocalFrozenRestrict432 e F):=by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply i.val
  refine ⟨hproj,?_⟩
  rw [←hK.map_eq,Measure.map_map hproj hK.measurable]
  have he:(actualOldReverseLocalFrozenRestrict432 e F ∘ K)=
      (fun V:(I0⊕J0)→SU2=>V∘Sum.inl):=by
    funext V i
    change rosterEquiv k V i.val=V (Sum.inl i)
    rw [rosterEquiv_read]
    simp [k,queryComplementEquiv,i.property]
  rw [he]
  exact (hfst.comp hsplit).map_eq

variable {Ag Bg Tg:Type*}{C Aux G X:Type*}
  [Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]

/-- The physical local group family on its actual tag-varying
frozen projection of a declared genuine complete read roster.
The whole AuxObserver, not separate coefficients, receives
the physical frozen input on that branch. -/
def actualOldReversePaddedLocalFrozenObserver432
    (e:I↪Link n)(len:C→ℕ)(F:Ag→Bg→Tg→Finset (Link n))
    (localF:∀a b t,({i:I//e i∈F a b t}→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (a:Ag)(b:Bg)(t:Tg)(V:I→SU2):AuxObserver (Aux:=Aux)(G:=G)(X:=X) len:=
  localF a b t (actualOldReverseLocalFrozenRestrict432 e (F a b t) V)

/-- Exact same actual local repaired observer after omitted
frozen inputs integrate one, at each fixed original tag. The
complete signed physical payload includes its own actual
moving-U likelihood and Used integral. No global factorization. -/
theorem actualOldReversePaddedLocalFrozenIntegral432
    (e:I↪Link n)(len:C→ℕ)(F:Ag→Bg→Tg→Finset (Link n))
    (localF:∀a b t,({i:I//e i∈F a b t}→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (a:Ag)(b:Bg)(t:Tg)
    (hf:Integrable (fun U=>repairAuxRead len (localF a b t U))
      (Measure.pi fun _ :{i:I//e i∈F a b t}=>gaugeHaar)):
    (∫V:I→SU2,repairAuxRead len (actualOldReversePaddedLocalFrozenObserver432 e len F localF a b t V)
      ∂(Measure.pi fun _ :I=>gaugeHaar))=
      ∫U:{i:I//e i∈F a b t}→SU2,repairAuxRead len (localF a b t U)
        ∂(Measure.pi fun _ :{i:I//e i∈F a b t}=>gaugeHaar):=by
  have hp:=actualOldReverseLocalFrozenRestrictPreserving432 e (F a b t)
  unfold actualOldReversePaddedLocalFrozenObserver432
  rw [←hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)).symm
end
end XuGap.ActualCompleteRepairTreeLiftSeamSource
