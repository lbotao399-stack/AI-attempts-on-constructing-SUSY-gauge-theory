import ActualCorrectedSymmetricWickJan02
import ActualCorrectedSelectedPostGraphPricesJan02

/-! Literal current ordinary symmetric nine primitive positive
source. All countable block labels remain unfurled. Universal
triangle fallback is allowed only for a genuinely paid
off-cap/forced branch; original sharp grouped residual prices
on protected charts must come from the matching telescope. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section

namespace ActualColorLabelMajorantJan02
variable {I J K Read:Type}
def left {A:ActualCountableColorPath (I⊕J) K Read}
    (p:ActualColorLabelMajorantJan02 A):ActualColorLabelMajorantJan02 A.left where
  price i k r:=p.price (.inl i) k r
  nonneg i k r:=p.nonneg (.inl i) k r
  bound i k r:=p.bound (.inl i) k r
end ActualColorLabelMajorantJan02

variable {N M:ℕ+}{Read:Type}
def actualColorSpinBlockMajorantJan02(T:Matrix (Fin 4) (Fin 4) ℂ):
    ActualColorLabelMajorantJan02 (actualColorSpinBlock (N:=N)(Read:=Read) T) where
  price i j _:=if i.1=j.1 then ‖T i.2 j.2‖ else 0
  nonneg i j p:=by split <;> positivity
  bound i j p:=by
    unfold actualColorSpinBlock
    split <;> simp [norm_smul]

variable (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
variable (B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (KT:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read)

def actualColorInternalMajorantJan02
    (s:ActualColorLabelMajorantJan02 S)(b:ActualColorLabelMajorantJan02 B)
    (k:ActualColorLabelMajorantJan02 KT)(z:ℂ):
    ActualColorLabelMajorantJan02 (actualColorInternal S B KT z):=
  (b.mul k.left).mul (actualColorAFMajorantJan02 S s z)
def actualColorParticleEndMajorantJan02
    (s:ActualColorLabelMajorantJan02 S)(k:ActualColorLabelMajorantJan02 KT)(z:ℂ):
    ActualColorLabelMajorantJan02 (actualColorParticleEnd S KT z):=
  k.right.mul (actualColorAFMajorantJan02 S s z)
def actualColorHoleEndMajorantJan02
    (s:ActualColorLabelMajorantJan02 S)(b:ActualColorLabelMajorantJan02 B)
    (h:ActualColorLabelMajorantJan02 H)(k:ActualColorLabelMajorantJan02 KT)(z:ℂ):
    ActualColorLabelMajorantJan02 (actualColorHoleEnd S B H KT z):=
  ((b.mul k.left).mul (actualColorAGMajorantJan02 S s z)).mul h

def actualGroupedEndUniversalMajorantJan02 {I J:Type}
    (raw flat:ActualCountableColorPath I J Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (site:I→Paper.Lattice N)(X:Paper.GaugeField N)
    (rX:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (p:ActualColorLabelMajorantJan02 raw)(q:ActualColorLabelMajorantJan02 flat)
    (hX:∀i j r,‖Paper.adjoint (actualOccupiedPaperTransport X (site i)
      (canonicalRoute (raw.lift i j r)))‖≤1):
    ActualColorLabelMajorantJan02 (actualGroupedEndDifference raw flat shape site X rX a) where
  price i j r:=p.price i j r+q.price i j (shape i j r)
  nonneg i j r:=add_nonneg (p.nonneg _ _ _) (q.nonneg _ _ _)
  bound i j r:=by
    unfold actualGroupedEndDifference
    apply (norm_sub_le _ _).trans
    apply add_le_add (p.bound _ _ _)
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hX i j r)).trans (q.bound _ _ _))

structure ActualPhysicalWickMajorantsJan02 (W:ActualPhysicalWickPrimitiveBank N M Read) where
  plus:ActualColorLabelMajorantJan02 W.Pplus
  J:ActualColorLabelMajorantJan02 W.J
  minus:ActualColorLabelMajorantJan02 W.Pminus
  P:ActualColorLabelMajorantJan02 W.P
  Pc:ActualColorLabelMajorantJan02 W.Pc
  M0:ActualColorLabelMajorantJan02 W.M0
  Mc:ActualColorLabelMajorantJan02 W.Mc
  Ep:ActualColorLabelMajorantJan02 W.Ep
  Eh:ActualColorLabelMajorantJan02 W.Eh

def actualBuildPhysicalWickMajorantsJan02
    (P:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (s:ActualColorLabelMajorantJan02 S)(b:ActualColorLabelMajorantJan02 B)
    (p:ActualColorLabelMajorantJan02 P)(h:ActualColorLabelMajorantJan02 H)
    (k:ActualColorLabelMajorantJan02 KT)(z:ℂ):
    ActualPhysicalWickMajorantsJan02 (actualBuildPhysicalWickPrimitives S B P H KT z):=
  let M0:=actualColorInternalMajorantJan02 S B KT s b k z
  ⟨actualColorSpinBlockMajorantJan02 _,actualColorSpinBlockMajorantJan02 _,
   actualColorSpinBlockMajorantJan02 _,p,
   ActualColorLabelMajorantJan02.one.add (p.scale (-1)),M0,
   ActualColorLabelMajorantJan02.one.add (M0.scale (-1)),
   actualColorParticleEndMajorantJan02 S KT s k z,
   actualColorHoleEndMajorantJan02 S B H KT s b h k z⟩

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X F Vs:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
local notation "S0"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "P0"=>actualOldHistorySymCurrentP0432 hs F cutF η K a rF
local notation "B0"=>actualOldHistorySymCurrentB432 hs F cutF η K a rF Gin
local notation "H0"=>actualOldHistorySymCurrentH432 hs s Ustar cutC η K a rC
local notation "P1"=>actualOldHistorySymCurrentP1432 hs Vs cutF η K a rVs
local notation "Z0" z=>actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z 0
local notation "raw" z=>actualCorrectedSymWickRawExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z
local notation "flat"=>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (Gin.scale 0) 0
local notation "epIso" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "ehIso" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "ep" z=>actualGroupedEndDifference (raw z).Ep flat.Ep (epIso z).shape
    (fun i=>actualSmoothRoot s.L i.1) X rX a
local notation "eh" z=>actualGroupedEndDifference (raw z).Eh flat.Eh (ehIso z).shape Prod.fst X rX a

/-- Exact actual sharp nine source. In protected cap use the
paired same-label defect majorants pEp/pEh. They are not
obtained by multiplying a raw triangle cap by g. -/
def actualCorrectedSymSharpNineMajorantsJan02(z:ℂ)
    (pS:ActualColorLabelMajorantJan02 S0)(pB:ActualColorLabelMajorantJan02 B0)
    (pP:ActualColorLabelMajorantJan02 P0)(pH:ActualColorLabelMajorantJan02 H0)
    (pZ:ActualColorLabelMajorantJan02 (Z0 z))
    (p1:ActualColorLabelMajorantJan02 P1)
    (pFreeEp:ActualColorLabelMajorantJan02 (actualOldHistoryFreeParticleEndBank432 hs s X cutF rX a))
    (pFreeEh:ActualColorLabelMajorantJan02 (actualOldHistoryFreeHoleEndBank432 hs s X cutF rX a))
    (pEp:ActualColorLabelMajorantJan02 (ep z))
    (pEh:ActualColorLabelMajorantJan02 (eh z)):
    ActualPhysicalWickMajorantsJan02
      (actualCorrectedSymSharpWickExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin Vs rVs z):=
  let k:=actualColorKTMajorantJan02 S0 H0 P0 B0 pS pP pB pH (Z0 z) pZ z
  let R:=actualBuildPhysicalWickMajorantsJan02 S0 B0 H0 _ P0 pS pB pP pH k z
  {plus:=R.plus,J:=R.J,minus:=R.minus,P:=p1,
    Pc:=ActualColorLabelMajorantJan02.one.add (p1.scale (-1)),M0:=R.M0,Mc:=R.Mc,
    Ep:=pFreeEp.add pEp,Eh:=pFreeEh.add pEh}

end
end Step17Source.Occupied.Marked
