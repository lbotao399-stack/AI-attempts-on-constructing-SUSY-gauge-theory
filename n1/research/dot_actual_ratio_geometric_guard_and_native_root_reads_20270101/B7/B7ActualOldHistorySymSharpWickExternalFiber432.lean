import B7ActualOldSymCompressionResolventExternalFiber432

/-! Direct all-nine actual old symmetric same-X W endpoint-spin
geometry. No independently fitted numerical path bank. All raw
and grouped sharp-End definitions are the literal existing
actual old physical source. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
namespace ActualOldColorPathExternalFiber432
variable {I J X Y X' Y' Read:Type}
def changeGeometry {A:ActualCountableColorPath I J Read}{l:I→X}{m:J→Y}
    (a:ActualOldColorPathExternalFiber432 A l m)(l':I→X')(m':J→Y')
    (hl:∀i i',l' i=l' i'→l i=l i')(hm:∀j j',m' j=m' j'→m j=m j'):
    ActualOldColorPathExternalFiber432 A l' m' where
  shape i i' j j' hi hj:=a.shape i i' j j' (hl i i' hi) (hm j j' hj)
  sameRead i i' j j' hi hj p:=a.sameRead i i' j j' (hl i i' hi) (hm j j' hj) p
  sameLift i i' j j' hi hj p:=a.sameLift i i' j j' (hl i i' hi) (hm j j' hj) p
  sameWeight i i' j j' hi hj p:=a.sameWeight i i' j j' (hl i i' hi) (hm j j' hj) p
end ActualOldColorPathExternalFiber432

variable {N M:ℕ+}{Read:Type}
local notation "Fiber"=>ActualOldColorPathExternalFiber432
local notation "P"=>actualOldCompressionPhysicalEndpoint432

structure ActualOldWickPrimitiveExternal432 (W:ActualPhysicalWickPrimitiveBank N M Read) where
  plus:Fiber W.Pplus Prod.fst Prod.fst
  J:Fiber W.J Prod.fst Prod.fst
  minus:Fiber W.Pminus Prod.fst Prod.fst
  projection:Fiber W.P Prod.fst Prod.fst
  complement:Fiber W.Pc Prod.fst Prod.fst
  internal:Fiber W.M0 Prod.fst Prod.fst
  internalComplement:Fiber W.Mc Prod.fst Prod.fst
  particle:Fiber W.Ep Prod.fst Prod.fst
  hole:Fiber W.Eh Prod.fst Prod.fst

def actualOldBuildWickPrimitiveExternal432
    {S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {B Q:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {KT:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}
    (s:Fiber S Prod.fst Prod.fst)(b:Fiber B Prod.fst Prod.fst)
    (q:Fiber Q Prod.fst Prod.fst)(h:Fiber H Prod.fst Prod.fst)
    (kt:Fiber KT (Sum.map Prod.fst Prod.fst) P)(z:ℂ):
    ActualOldWickPrimitiveExternal432 (actualBuildPhysicalWickPrimitives S B Q H KT z):=
  let k:Fiber KT.left Prod.fst P:=
    ((kt.pull (Sum.inl : SpinSite N→SpinSite N⊕SpinSite M) id).changeGeometry
      Prod.fst P (fun _ _ e=>congrArg Sum.inl e) (fun _ _ e=>e))
  let t:Fiber KT.right Prod.fst P:=
    ((kt.pull (Sum.inr : SpinSite M→SpinSite N⊕SpinSite M) id).changeGeometry
      Prod.fst P (fun _ _ e=>congrArg Sum.inr e) (fun _ _ e=>e))
  let m:=(b.mul k).mul (actualOldColorAFExternal432 s z)
  ⟨actualOldColorSpinBlockExternal432 _,actualOldColorSpinBlockExternal432 _,
    actualOldColorSpinBlockExternal432 _,q,
    (ActualOldColorPathExternalFiber432.one _).add (q.scale (-1)),
    m,(ActualOldColorPathExternalFiber432.one _).add (m.scale (-1)),
    t.mul (actualOldColorAFExternal432 s z),
    ((b.mul k).mul (actualOldColorAGExternal432 s z)).mul h⟩

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (g:Fiber Gin Prod.fst Prod.fst)

def actualOldHistorySymWickRawExternal432(z:ℂ):
    ActualOldWickPrimitiveExternal432
      (actualOldHistorySymWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z):=
  let hS:=actualOldHistoryCurrentSExternal432 (M:=M) s X cutF a rX
  let hP:=actualOldHistorySymmetricProjectionExternal432 hs X cutF η K rX 1 a
  let hB:=(ActualOldColorPathExternalFiber432.one _).add (actualOldColorStationaryCExternal432 g hP)
  let hH:=actualOldHistorySymmetricProjectionExternal432 (hs++[s]) Ustar cutC η K rC s.L a
  let hZ:=actualOldHistorySymCompressionResolventExternal432 hs s X Ustar cutF cutC η K a rX rC Gin g z 0
  let hKT:=actualOldColorKTExternal432 hS hP hB hH hZ z
  actualOldBuildWickPrimitiveExternal432 hS hB hP hH hKT z

variable (Vs:Paper.GaugeField N)(rVs:(Paper.Lattice N×Fin 4)→List Read)

/-- Actual sharp physical bank. The original raw-vs-flat End
lift iso is used verbatim; geometry of their grouped raw labels
does not depend on the numerical flat matrix entry. -/
def actualOldHistorySymSharpWickExternal432(z:ℂ):
    ActualOldWickPrimitiveExternal432
      (actualOldHistorySymSharpWickExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin Vs rVs z):=
  let raw:=actualOldHistorySymWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z
  let flat:=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin.scale 0) 0
  let epIso:=actualOldHistorySymParticleBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ehIso:=actualOldHistorySymHoleBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let f:=actualOldHistorySymWickRawExternal432 hs s X Ustar cutF cutC η K a rX rC Gin g z
  let ep:=actualOldGroupedEndExternal432 f.particle epIso.shape
    (fun i=>actualSmoothRoot s.L i.1) (fun _ _ h=>congrArg (actualSmoothRoot s.L) h) X rX a
  let eh:=actualOldGroupedEndExternal432 f.hole ehIso.shape Prod.fst (fun _ _ h=>h) X rX a
  let p1:=actualOldHistorySymmetricProjectionExternal432 hs Vs cutF η K rVs 1 a
  ⟨f.plus,f.J,f.minus,p1,(ActualOldColorPathExternalFiber432.one _).add (p1.scale (-1)),
    f.internal,f.internalComplement,
    (actualOldHistoryFreeParticleExternal432 (M:=M) hs s X cutF rX a).add ep,
    (actualOldHistoryFreeHoleExternal432 (M:=M) hs s X cutF rX a).add eh⟩

end
end Step17Source.Occupied.Marked
