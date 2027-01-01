import ActualOccupiedCountablePhysicalEnds432

/-! Actual rooted log-compression path source via the SAME countable
contour resolvent as K/T. No total trace cyclicity at a root. The
corrector above uses (Gram−ζ)^−1; Cauchy log uses the opposite
(ζ−Gram)^−1, hence the explicit minus sign. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {N M:ℕ+}{Read:Type}

def actualCompressionContourPoint (lo hi t:ℝ):ℂ:=
  (((lo+hi)/2:ℝ):ℂ)+((hi/2:ℝ):ℂ)*
    Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))
def actualCompressionContourSpeed (hi t:ℝ):ℂ:=
  ((hi/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))

/-- A path family with exact same selected root and shape for all
contour values. In actual first/ordinary Neumann expressions the
shape is definitional; coefficients alone depend on ζ. -/
structure ActualRootContourPathFamily (I Read:Type) where
  bank:ℂ→ActualCountableColorPath I I Read
  sameShape:∀ζ i j,(bank 0).Path i j≃(bank ζ).Path i j

def actualRootLogPathCoeff {I:Type}
    (A:ActualRootContourPathFamily I Read)(lo hi:ℝ)(i:I)
    (p:(A.bank 0).Path i i):ℂ:=
  -(1/2:ℂ)*∫ t in (0:ℝ)..1,
    let ζ:=actualCompressionContourPoint lo hi t
    Complex.log ζ*Matrix.trace ((A.bank ζ).coeff i i (A.sameShape ζ i i p))*
      actualCompressionContourSpeed hi t

/-- Actual separately grouped raw-minus-flat rooted scalar. All
intermediate color contracted before absolute and source flat scalar
is emitted once from the same original numerical ledger. -/
def actualRootLogPathDifference {I:Type}
    (raw flat:ActualRootContourPathFamily I Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(i:I)(p:(raw.bank 0).Path i i):ℂ:=
  actualRootLogPathCoeff raw lo hi i p-
    actualRootLogPathCoeff flat lo hi i (matchPath i p)

/-- Actual first contour family, path keys independent of ζ.
No extra stochastic contour integral or fresh chart. -/
def actualFirstRootContourFamily
    (L:ℕ)(hL:0<L)(Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(z:ℂ):
    ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualFirstCompressionResolventBank L hL Vf Vcolumn Ustar cutF cutC
    η K a readF readColumn readC z ζ
  sameShape _ _ _:=Equiv.refl _

def actualOrdinaryRootContourFamily
    (W L:ℕ)(hW:0<W)(hL:0<L)(Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)(z:ℂ):
    ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualOrdinaryCompressionResolventBank W L hW hL Vf Vcolumn Ustar cutF cutC
    η K a readF readColumn readC Gin z ζ
  sameShape _ _ _:=Equiv.refl _

end Step17Source.Occupied.Marked
