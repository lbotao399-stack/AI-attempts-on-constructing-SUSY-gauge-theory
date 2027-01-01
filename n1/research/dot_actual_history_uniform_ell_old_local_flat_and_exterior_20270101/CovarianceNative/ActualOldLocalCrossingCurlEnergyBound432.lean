import ActualOldLocalTreeCrossingRootedBond432
import ActualOldLocalInternalCurlEnergyBound432

/-! True old native centered forest crossing, using the ORIGINAL
rootedBond formula directly on its physical pair and connector
tables. Table-specific endpoint, normalization and read receipts
are retained. No unknown linear functional or hard-half model. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {S T J K P:Type}[Fintype S][Nonempty S][Fintype T][Nonempty T]
  [Fintype J][Fintype K][Fintype P]
theorem actualOldLocalCrossingCurlEnergyBound432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (e:Link N.val)(A:Cochain N.val)(x:Site N.val)(lift:Site N.val→LiftVector)
    (Faces:Finset (Site N.val × Fin 4 × Fin 4))(R:ℕ)
    (hRead:∀a:List Step,a.length≤R→∀s t:Step,
      actualLinearSquareAxis432 s≠actualLinearSquareAxis432 t→
      (actualLinearSquareBase432 (endSigned x a) s t,
       min (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t),
       max (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t))∈Faces)
    (hTree:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0)
    (site:S→Site N.val)(site':T→Site N.val)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(hw:∀o,0≤w o)(hw':∀o,0≤w' o)
    (hwn:∑o,w o=1)(hwn':∑o,w' o=1)
    (he:∀x y o,endSigned (site x) (path x y o)=site y)
    (he':∀x y o,endSigned (site' x) (path' x y o)=site' y)
    (root:S)(root':T)(left:P→S)(right:P→T)(conn:P→List Step)(weight:P→ℝ)
    (hweight:∀i,0≤weight i)(hweightN:∑i,weight i=1)
    (hc:∀i,endSigned (site (left i)) (conn i)=site' (right i))
    (hroot:site root=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (hroot':site' root'=actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
    (KL KR KC:ℕ)
    (hlenL:∀x y o,(path x y o).length≤KL)(hlenR:∀x y o,(path' x y o).length≤KR)
    (hlenC:∀i,(conn i).length≤KC)
    (hGeom:∀f:Link N.val,
      f=e ∨ f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
        (actualOldNativeTreeRoute432 L tag e.1) ∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
        (actualOldNativeTreeRoute432 L tag (advance e.1 e.2)) ∨
      (∃u v o,f∈actualRouteReads (site u) (path u v o)) ∨
      (∃u v o,f∈actualRouteReads (site' u) (path' u v o)) ∨
      (∃i,f∈actualRouteReads (site (left i)) (conn i)) →
      endSigned x (canonicalRoute (lift f.1))=f.1 ∧
      SameLift (canonicalRoute (lift f.1)++[Sum.inl f.2])
        (canonicalRoute (lift (advance f.1 f.2))) ∧
      (canonicalRoute (lift f.1)++[Sum.inl f.2]).length+
        2*(canonicalRoute (lift (advance f.1 f.2))).length≤R):
    |A e-rootedBond site site' path path' w w' root root' left right conn weight A|≤
      (1+2*(KL:ℝ)+2*(KR:ℝ)+KC+2*(4*(L-1):ℕ))*
        ((R:ℝ)^2*Real.sqrt (actualOldLocalCurlEnergy432 A Faces)):=by
  let δ:ℝ:=(R:ℝ)^2*Real.sqrt (actualOldLocalCurlEnergy432 A Faces)
  have hδ:0≤δ:=by dsimp [δ]; positivity
  let φ:=actualOldLocalAxialPotential432 A x lift
  have hcap (f:Link N.val)(hf:f=e ∨ f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
        (actualOldNativeTreeRoute432 L tag e.1) ∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
        (actualOldNativeTreeRoute432 L tag (advance e.1 e.2)) ∨
      (∃u v o,f∈actualRouteReads (site u) (path u v o)) ∨
      (∃u v o,f∈actualRouteReads (site' u) (path' u v o)) ∨
      (∃i,f∈actualRouteReads (site (left i)) (conn i))):
      |(A-gradient φ) f|≤δ:=
    actualOldLocalAxialResidualUniform432 A x lift Faces R hRead f
      (hGeom f hf).1 (hGeom f hf).2.1 (hGeom f hf).2.2
  exact actualOldLocalTreeCrossingRootedBond432 L hL hNM tag e A φ δ hδ hTree
    site site' path path' w w' hw hw' hwn hwn' he he' root root' left right conn weight
    hweight hweightN hc hroot hroot' KL KR KC hlenL hlenR hlenC
    (fun u v o f hf=>hcap f (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,v,o,hf⟩)))))
    (fun u v o f hf=>hcap f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,v,o,hf⟩))))))
    (fun i f hf=>hcap f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hf⟩))))))
    (hcap e (Or.inl rfl))
    (fun f hf=>hcap f (Or.inr (Or.inl hf)))
    (fun f hf=>hcap f (Or.inr (Or.inr (Or.inl hf))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalCrossingCurlEnergyBound432
