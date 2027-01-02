import ActualOldNativeAnnularSecondaryReadLocal432
import ActualOldNativeAnnularFineSecondaryFold432
/-! Actual finite lift-hit roster of the original cut secondary
ell row. Outside this geometric roster BOTH old and new coefficients
are exactly zero, so its true-vs-affine difference has no invented
nonlocal support or extra tail. The cutoff-versus-full kernel tail
for other original energy rows is a different estimate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldNativeAnnularSecondaryHit432(x y:Site n)(R:ℕ):Prop:=
  ∃u:Fin 4→Fin (2*R+1),
    let p:=canonicalRoute (boundedLiftVector R u)
    p.length≤R∧endSigned x p=y

theorem actualOldNativeAnnularSecondaryOutsideHitZero432
    {A B:Type}(T:FlatSymbol A B)(U:Config n)(R:ℕ)(x y:Site n)
    (a:A)(b:B)(ca cb:Fin 3)(h:¬actualOldNativeAnnularSecondaryHit432 x y R):
    actualCanonicalGaugeCoefficient T U R x y a b ca cb=0:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro u _
  have hn:¬((canonicalRoute (boundedLiftVector R u)).length≤R∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y):=by
    intro h'
    exact h ⟨u,h'⟩
  simp [hn]

theorem actualOldNativeAnnularSecondaryHitFaceReads432
    (x y:Site n)(R:ℕ)(h:actualOldNativeAnnularSecondaryHit432 x y R)
    (μ ν:Fin 4)(e:Link n)(he:e∈actualRouteReads y (nativeSelectedFaceRoute μ ν)):
    e∈actualOldNativeAnnularSecondaryReadSet432 x R:=by
  obtain ⟨u,hp,hy⟩:=h
  apply actualOldNativeAnnularSecondaryReadMem432 x R u μ ν e hp
  rw [actualOldNativeAnnularRouteReadAppend432,hy]
  exact List.mem_append.mpr (Or.inr he)

/-- Exact original same-level cut row, with local primary curvature
and affine Taylor error required only on the true geometric hit.
The two tail sums in the generic secondary fold are exactly zero.
The real row variation is the simultaneous full original ell row
difference, not a per-site bound times volume. -/
theorem actualOldNativeAnnularSecondaryHitFold432
    {A B J:Type}[Fintype J][DecidableEq J]
    (T:FlatSymbol A B)(U Ubar:Config n)(R:ℕ)(x:Site n)(a:A)(ca:Fin 3)
    (y:J→Site n)(b:J→B)(cb c:J→Fin 3)(μ ν:J→Fin 4)(DF:J→ℝ)
    (Fcap Rowcap Varcap Err:ℝ)(hFcap:0≤Fcap)(hRowcap:0≤Rowcap)
    (hVarcap:0≤Varcap)(hErr:0≤Err)
    (hF:∀j:J,actualOldNativeAnnularSecondaryHit432 x (y j) R→
      |faceK U (y j) (μ j) (ν j) (c j)|≤Fcap)
    (hE:∀j:J,actualOldNativeAnnularSecondaryHit432 x (y j) R→
      |faceK U (y j) (μ j) (ν j) (c j)-faceK Ubar (y j) (μ j) (ν j) (c j)-DF j|≤Err)
    (hRow:∑j:J,|actualCanonicalGaugeCoefficient T Ubar R x (y j) a (b j) ca (cb j)|≤Rowcap)
    (hVar:∑j:J,|actualCanonicalGaugeCoefficient T U R x (y j) a (b j) ca (cb j)-
      actualCanonicalGaugeCoefficient T Ubar R x (y j) a (b j) ca (cb j)|≤Varcap):
    |(∑j:J,actualCanonicalGaugeCoefficient T U R x (y j) a (b j) ca (cb j)*
      faceK U (y j) (μ j) (ν j) (c j))-
      (∑j:J,actualCanonicalGaugeCoefficient T Ubar R x (y j) a (b j) ca (cb j)*
        (faceK Ubar (y j) (μ j) (ν j) (c j)+DF j))|≤Rowcap*Err+Varcap*Fcap:=by
  classical
  let E:=Finset.univ.filter (fun j:J=>actualOldNativeAnnularSecondaryHit432 x (y j) R)
  let ell:=fun j=>actualCanonicalGaugeCoefficient T U R x (y j) a (b j) ca (cb j)
  let ellbar:=fun j=>actualCanonicalGaugeCoefficient T Ubar R x (y j) a (b j) ca (cb j)
  let F:=fun j=>faceK U (y j) (μ j) (ν j) (c j)
  let Fbar:=fun j=>faceK Ubar (y j) (μ j) (ν j) (c j)
  have hR:∑j∈E,|ellbar j|≤Rowcap:=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun j _ _=>abs_nonneg _)).trans hRow
  have hV:∑j∈E,|ell j-ellbar j|≤Varcap:=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun j _ _=>abs_nonneg _)).trans hVar
  have hT1:∑j∈Finset.univ\E,|ell j*F j|≤0:=by
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j hj
    have hn:¬actualOldNativeAnnularSecondaryHit432 x (y j) R:=by
      simpa [E] using (Finset.mem_sdiff.mp hj).2
    unfold ell
    rw [actualOldNativeAnnularSecondaryOutsideHitZero432 T U R x (y j) a (b j) ca (cb j) hn,zero_mul,abs_zero]
  have hT2:∑j∈Finset.univ\E,|ellbar j*(Fbar j+DF j)|≤0:=by
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j hj
    have hn:¬actualOldNativeAnnularSecondaryHit432 x (y j) R:=by
      simpa [E] using (Finset.mem_sdiff.mp hj).2
    unfold ellbar
    rw [actualOldNativeAnnularSecondaryOutsideHitZero432 T Ubar R x (y j) a (b j) ca (cb j) hn,zero_mul,abs_zero]
  have h:=actualOldNativeAnnularFineSecondaryFold432 E ell ellbar F Fbar DF Fcap Rowcap Varcap Err 0 0
    hFcap hRowcap hVarcap hErr (fun j hj=>hF j (Finset.mem_filter.mp hj).2)
    (fun j hj=>hE j (Finset.mem_filter.mp hj).2) hR hV hT1 hT2
  simpa only [ell,ellbar,F,Fbar,add_zero] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryOutsideHitZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryHitFaceReads432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryHitFold432
