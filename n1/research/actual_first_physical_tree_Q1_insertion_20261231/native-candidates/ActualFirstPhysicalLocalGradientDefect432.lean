import ActualFirstPhysicalCoverRectangle432
import ActualFirstUncutPhysicalCurlRebind432

/-! Actual raw hard fine local gradient defect in a common physical
cover rectangle. Outer control is ONLY the actual first Wilson E1
positive fine face rows in that rectangle; every native swap
lower-base is an explicit bounded lifted physical site. The local
potential's gradient is evaluated on the same true stored edge.
No periodic global gradient projection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851
variable {N:ℕ+}

/-- The actual stored positive lower base of a signed elementary
square is reached by zero, one or two genuine predecessor steps. -/
def actualSquareLowerBasePath432 : Step→Step→List Step
  | .inl _,.inl _=>[]
  | .inr j,.inl _=>[.inr j]
  | .inl _,.inr i=>[.inr i]
  | .inr j,.inr i=>[.inr j,.inr i]

theorem actualSquareLowerBasePath_end432 {n:ℕ}[NeZero n](x:Site n)(s t:Step):
    endSigned x (actualSquareLowerBasePath432 s t)=actualLinearSquareBase432 x s t:=by
  cases s <;> cases t <;> rfl

theorem actualSquareLowerBasePath_length432 (s t:Step):
    (actualSquareLowerBasePath432 s t).length≤2:=by
  cases s <;> cases t <;> decide

/-- A cap by actual first raw Wilson positive E1 fine-face rows on
the true outer rectangle gives the exact native local prefix-square
cap. This is the actual physical read rebind for every recorded
possible swap prefix, not a separate curvature receiver. -/
theorem actualFirstPhysicalOuterCurlPrefixCap432
    (cutHard:Paper.Lattice (N*2))(A:FirstStationaryPotential (N*2))(c:Fin 3)
    (root:Paper.Lattice (N*2))(P S:ℕ)(hPS:P+2≤S)(D:ℝ)(hD:0≤D)
    (hCurl:∀x:Paper.Lattice (N*2),
      (∃d:ActualPhysicalCoverRectLift432 S,actualPhysicalCoverPoint432 root d.val=x)→
      ∀p:HistTwo,|actualOrdinaryStationaryF1 A (x,p,c)|≤D):
    ActualLocalPrefixSquareCap432 (actualFirstRawHardNativeCochain432 cutHard A c)
      ((siteEquiv (N*2) cutHard).symm root) P D:=by
  intro a ha s t
  let r:Site (N*2).val:=(siteEquiv (N*2) cutHard).symm root
  let w:=a++actualSquareLowerBasePath432 s t
  let y:=actualLinearSquareBase432 (endSigned r a) s t
  have hw:w.length≤S:=by
    simp only [w,List.length_append]
    exact (Nat.add_le_add ha (actualSquareLowerBasePath_length432 s t)).trans hPS
  have hd:∀μ,|signedNet w μ|≤(S:ℤ):=fun μ=>(actualSignedNet_abs_le_length432 w μ).trans (by exact_mod_cast hw)
  let d:ActualPhysicalCoverRectLift432 S:=⟨signedNet w,hd⟩
  have hy:siteEquiv (N*2) cutHard y=actualPhysicalCoverPoint432 root d.val:=by
    dsimp [y,d]
    rw [←actualSquareLowerBasePath_end432,←endSigned_append]
    change siteEquiv (N*2) cutHard (endSigned r w)=_
    rw [actualFirstRawHardSite_route432,actualPhysicalRouteEndCover432]
    simp [r]
  have hc:=actualFirstUncutSignedSquarePhysicalCurl432
      (N:=N) cutHard A c (endSigned r a) s t
  dsimp at hc
  rcases hc with h0|⟨p,hp⟩
  · rw [show |actualLinearSignedSquare432
        (actualFirstRawHardNativeCochain432 cutHard A c) (endSigned r a) s t|=0 from h0]
    exact hD
  · change |actualLinearSignedSquare432
        (actualFirstRawHardNativeCochain432 cutHard A c) (endSigned r a) s t|≤D
    rw [hp]
    exact hCurl _ ⟨d,hy.symm⟩ p

/-- Physical local axial potential residual on the true hard fine
stored positive edge. Inner radius R is where Q1 and actual tree
paths read the same extended scalar φ; outer radius S pays the
literal local padding/swap prefixes plus positive lower-base steps.
Fixed first width can pay this conservative quadratic radius. -/
theorem actualFirstPhysicalLocalGradientDefect432
    (cutHard:Paper.Lattice (N*2))(A:FirstStationaryPotential (N*2))(c:Fin 3)
    (root:Paper.Lattice (N*2))(R S:ℕ)(hside:2*R<(N*2).val)
    (d d':ActualPhysicalCoverRectLift432 R)(i:Fin 4)
    (hd':d'.val=fun μ=>d.val μ+actualSignedStepLift432 (.inl i) μ)
    (hS:(canonicalRoute d.val++[.inl i]).length+2*(canonicalRoute d'.val).length+2≤S)
    (D:ℝ)(hD:0≤D)
    (hCurl:∀x:Paper.Lattice (N*2),
      (∃u:ActualPhysicalCoverRectLift432 S,actualPhysicalCoverPoint432 root u.val=x)→
      ∀p:HistTwo,|actualOrdinaryStationaryF1 A (x,p,c)|≤D):
    |A ((actualPhysicalCoverPoint432 root d.val,i),c)-
      actualPhysicalGradient432 (actualPhysicalCoverPotential432 A root R)
        ((actualPhysicalCoverPoint432 root d.val,i),c)|≤
      (((canonicalRoute d.val++[.inl i]).length+2*(canonicalRoute d'.val).length:ℕ):ℝ)^2*D:=by
  let r:Site (N*2).val:=(siteEquiv (N*2) cutHard).symm root
  let U:=actualFirstRawHardNativeCochain432 cutHard A c
  have hPrefix:=actualFirstPhysicalOuterCurlPrefixCap432 cutHard A c root
    ((canonicalRoute d.val++[.inl i]).length+2*(canonicalRoute d'.val).length) S hS D hD hCurl
  rw [hd'] at hPrefix
  have hb:=actualLocalAxialGradientDefect432 U r d.val (.inl i) D hD hPrefix
  have hr:siteEquiv (N*2) cutHard r=root:=by simp [r]
  have hx:siteEquiv (N*2) cutHard (endSigned r (canonicalRoute d.val))=
      actualPhysicalCoverPoint432 root d.val:=by
    rw [actualFirstRawHardSite_route432,hr,actualPhysicalCanonicalEndCover432]
  have hstep:stepVal U (endSigned r (canonicalRoute d.val)) (.inl i)=
      A ((actualPhysicalCoverPoint432 root d.val,i),c):=by
    unfold U
    rw [actualFirstRawHardNativeStep432,hx]
    rfl
  have hread (v:LiftVector):actualLocalAxialPotential432 U r v=
      actualPhysicalLinearPathRead432 A c root (canonicalRoute v):=by
    unfold actualLocalAxialPotential432 U
    rw [actualFirstRawHardNativePath432,hr]
  rw [hstep,hread (fun μ=>d.val μ+actualSignedStepLift432 (.inl i) μ),hread d.val,←hd'] at hb
  rw [actualPhysicalCoverGradient_at432 A root R hside d d' i c hd']
  exact hb

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstPhysicalOuterCurlPrefixCap432
#print axioms Step17Source.Occupied.Marked.actualFirstPhysicalLocalGradientDefect432
