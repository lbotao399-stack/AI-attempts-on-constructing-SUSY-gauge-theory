import ActualRegisteredPositiveFaceCoreRebound432
import ActualOldNativePositiveLocalFaceBankRebound432

/-! Actual finite local bank of ORIGINAL registered positive faces.
Reindex once from true (stored anchor,sorted axes) via HistTwo.
No orientation multiplicity and no independent physical row roster. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeLocalFaceSorted432(x:Site n)(R:ℕ)
    (f:Site n×Fin 4×Fin 4)(hf:f∈actualOldNativePositiveLocalFaceBank432 x R):f.2.1<f.2.2:=by
  have hp:= (Finset.mem_product.mp hf).2
  exact (Finset.mem_filter.mp hp).2

def actualOldNativeLocalRegisteredFaceEmbed432(x:Site n)(R:ℕ):
    {p // p∈actualOldNativePositiveLocalFaceBank432 x R}↪RegisteredFace n where
  toFun p:=(p.val.1,actualOldPositivePairHistTwo432 p.val.2.1 p.val.2.2
    (actualOldNativeLocalFaceSorted432 x R p.val p.property))
  inj' p q h:=by
    have hp:=actualOldNativeLocalFaceSorted432 x R p.val p.property
    have hq:=actualOldNativeLocalFaceSorted432 x R q.val q.property
    apply Subtype.ext
    have h0:=congrArg Prod.fst h
    have h1:=congrArg (fun f:RegisteredFace n=>orderedFaceAxis f.2 0) h
    have h2:=congrArg (fun f:RegisteredFace n=>orderedFaceAxis f.2 1) h
    change p.val.1=q.val.1 at h0
    change orderedFaceAxis (actualOldPositivePairHistTwo432 p.val.2.1 p.val.2.2 hp) 0=
      orderedFaceAxis (actualOldPositivePairHistTwo432 q.val.2.1 q.val.2.2 hq) 0 at h1
    change orderedFaceAxis (actualOldPositivePairHistTwo432 p.val.2.1 p.val.2.2 hp) 1=
      orderedFaceAxis (actualOldPositivePairHistTwo432 q.val.2.1 q.val.2.2 hq) 1 at h2
    rw [(actualOldPositivePairHistTwoAxes432 _ _ hp).1,(actualOldPositivePairHistTwoAxes432 _ _ hq).1] at h1
    rw [(actualOldPositivePairHistTwoAxes432 _ _ hp).2,(actualOldPositivePairHistTwoAxes432 _ _ hq).2] at h2
    exact Prod.ext h0 (Prod.ext h1 h2)

def actualOldNativeLocalRegisteredFaceBank432(x:Site n)(R:ℕ):Finset (RegisteredFace n):=
  (actualOldNativePositiveLocalFaceBank432 x R).attach.map
    (actualOldNativeLocalRegisteredFaceEmbed432 x R)

theorem actualOldNativeLocalRegisteredFaceCard432(x:Site n)(R:ℕ):
    (actualOldNativeLocalRegisteredFaceBank432 x R).card≤6*(2*(R+2)+1)^4:=by
  unfold actualOldNativeLocalRegisteredFaceBank432
  rw [Finset.card_map,Finset.card_attach]
  exact actualOldNativePositiveLocalFaceBankCard432 x R

theorem actualOldNativeLocalRegisteredFaceEnergy432(A:Cochain n)(x:Site n)(R:ℕ)(cd:ℝ):
    actualOldLocalFlatFineEnergy432 A (actualOldNativePositiveLocalFaceBank432 x R) cd=
      ∑f∈actualOldNativeLocalRegisteredFaceBank432 x R,
        (Real.sqrt (1/384:ℝ)*Real.sqrt cd*
          curl A f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))^2:=by
  unfold actualOldLocalFlatFineEnergy432 actualOldNativeLocalRegisteredFaceBank432
  rw [Finset.sum_map,←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro f hf
  have hs:=actualOldNativeLocalFaceSorted432 x R f.val f.property
  change (Real.sqrt (cd/384)*curl A f.val.1 f.val.2.1 f.val.2.2)^2=
    (Real.sqrt (1/384:ℝ)*Real.sqrt cd*
      curl A f.val.1 (orderedFaceAxis (actualOldPositivePairHistTwo432 f.val.2.1 f.val.2.2 hs) 0)
        (orderedFaceAxis (actualOldPositivePairHistTwo432 f.val.2.1 f.val.2.2 hs) 1))^2
  rw [(actualOldPositivePairHistTwoAxes432 _ _ hs).1,(actualOldPositivePairHistTwoAxes432 _ _ hs).2]
  by_cases hcd:0≤cd
  · exact (actualOldFlatIdentityRowWeight432 cd _ hcd).symm
  · have hz:Real.sqrt cd=0:=Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hcd)
    have hz':Real.sqrt (cd/384)=0:=Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp [hz,hz']

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalRegisteredFaceCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalRegisteredFaceEnergy432
