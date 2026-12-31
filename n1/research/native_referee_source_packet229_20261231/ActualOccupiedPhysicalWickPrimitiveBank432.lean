import ActualOccupiedCountableRootLog432

/-! Actual first/ordinary physical primitive three-list source from
one complete compression, with real author P+/P−/J constant
spin blocks and grouped output graph. Counts resolved color only
after full grouped correction. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped Matrix BigOperators
variable {N M:ℕ+}{Read:Type}

def actualColorSpinBlock (T:Matrix (Fin 4) (Fin 4) ℂ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=Unit
  coeff i j _:=if i.1=j.1 then T i.2 j.2 • (1:ActualColorBlock) else 0
  lift _ _ _:=0
  reads _ _ _:=[]
  weight _ _ _:=1
  weight_nonneg _ _ _:=by norm_num

def actualColorPlusBlock:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualColorSpinBlock ((1/2:ℂ) • (1+Paper.gammaFive))
def actualColorMinusBlock:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualColorSpinBlock ((1/2:ℂ) • (1-Paper.gammaFive))
def actualColorJBlock:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualColorSpinBlock Paper.realForm

structure ActualPhysicalWickPrimitiveBank (N M:ℕ+)(Read:Type) where
  Pplus J Pminus P Pc M0 Mc:ActualCountableColorPath (SpinSite N) (SpinSite N) Read
  Ep:ActualCountableColorPath (SpinSite M) (SpinSite N) Read
  Eh:ActualCountableColorPath (SpinSite N) (SpinSite M) Read

def actualBuildPhysicalWickPrimitives
    (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
    (B P:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (KT:ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read)
    (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let M0:=actualColorInternal S B KT z
  ⟨actualColorPlusBlock,actualColorJBlock,actualColorMinusBlock,P,
      ActualCountableColorPath.one.add (P.scale (-1)),M0,
      ActualCountableColorPath.one.add (M0.scale (-1)),
      actualColorParticleEnd S KT z,actualColorHoleEnd S B H KT z⟩

def actualFirstPhysicalWickPrimitives
    (L:ℕ)(hL:0<L)(Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(z:ℂ):
    ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives (actualFirstColorS L Vcolumn cutF a readColumn)
    ActualCountableColorPath.one (actualFirstColorP Vf cutF a readF)
    (actualFirstColorH L hL Ustar cutC η K a readC)
    (actualFirstCompressionKTBank L hL Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC z) z

def actualOrdinaryPhysicalWickPrimitives
    (W L:ℕ)(hW:0<W)(hL:0<L)(Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)(z:ℂ):
    ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives (actualOrdinaryColorS L Vcolumn cutF a readColumn)
    (actualOrdinaryColorB W hW Vf cutF η K a readF Gin)
    (actualOrdinaryColorP W hW Vf cutF η K a readF)
    (actualOrdinaryColorH W L hW hL Ustar cutC η K a readC)
    (actualOrdinaryCompressionKTBank W L hW hL Vf Vcolumn Ustar cutF cutC
      η K a readF readColumn readC Gin z) z

/-- Actual author equivalence used by the existing three-list read.
No new flattening or field-order sign. -/
def actualSpinSlotSplit (N:ℕ+)(i:Slot N):SpinSite N×Fin 3:=
  let p:Paper.Component N:=(slotEquiv N).symm i
  ((p.1,p.2.1),p.2.2)

def actualAuthorResolvedFinite {I J:ℕ+}
    (A:ActualCountableColorPath (SpinSite I) (SpinSite J) Read)
    (keep:∀i j,Finset (A.Path i j)):
    OriginalActualCompletePathMatrix948.PathMatrix (Slot I) (Slot J) where
  Path i j:=keep (actualSpinSlotSplit I i).1 (actualSpinSlotSplit J j).1
  finite i j:=inferInstance
  coef i j p:=actualResolvedColorCoefficient A (actualSpinSlotSplit I i)
    (actualSpinSlotSplit J j) p.val
  weight i j p:=A.weight _ _ p.val
  weight_nonneg i j p:=A.weight_nonneg _ _ p.val

/-- Output graph paired with its actual zero-wave flat expression.
The original lift is measured in fine units; the coarse common
transport uses the exact integer quotient by L on every live path.
The complete signed flat graph is zero per lift, not at a finite
truncation. -/
def actualColorGroupedOutputGraph
    (raw flat:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (L:ℕ)(Ustar:Paper.GaugeField M)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read where
  Path:=raw.Path
  coeff i j p:=raw.coeff i j p-flat.coeff i j (shape i j p)*
    Paper.adjoint (actualOccupiedPaperTransport Ustar i.1
      (canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))))
  lift:=raw.lift
  reads i j p:=raw.reads i j p++(actualOccupiedPaperReadList i.1
    (canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ)))).flatMap readC
  weight i j p:=raw.weight i j p*Real.exp
    (a*L*(canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))).length)
  weight_nonneg i j p:=mul_nonneg (raw.weight_nonneg i j p) (Real.exp_pos _).le

end Step17Source.Occupied.Marked
