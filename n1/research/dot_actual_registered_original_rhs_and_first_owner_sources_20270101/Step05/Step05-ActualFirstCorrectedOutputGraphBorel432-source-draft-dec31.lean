import Step05ActualFirstHeldCorrectedVariableWickBorel432

/-! True corrected variable-m output graph: actual measured Gout,
same coarse Us and H/out stationary C, same KT compatible W and
raw column X. Flat branch is the original zero-wave and full
Gout.scale0 *same* path shape, not deleted graph support. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
local notation "C" => SpinSite M
open ActualFirstHeldCountableColorPath432
variable (W X:Z→Paper.GaugeField N)(Ustar:Z→Paper.GaugeField M)
variable (hW:∀e,Measurable (fun z=>W z e))(hX:∀e,Measurable (fun z=>X z e))
variable (hUs:∀e,Measurable (fun z=>Ustar z e))
variable (z0:Z)(L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readW readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gout:HB Z C C Read)(hG:Gout.borel)
local notation "S" => actualFirstHeldVariableSmoothColumn432 X z0 L m cutF readX 1 a (M:=M)
local notation "H" => actualFirstHeldVariableBandProjection432 Ustar z0 L hL m cutC η K readC L a
local notation "KT" => fun w=>actualFirstHeldOriginalCorrectedKT432 W X Ustar z0 L m hL cutF cutC
  η K a readW readX readC w

def actualFirstHeldCorrectedGraphRaw432 (w:ℂ):HB Z C C Read:=
  actualFirstHeldColorOutputGraph432 S H (actualFirstHeldStationaryColor432 Gout H) (KT w) w

theorem actualFirstHeldCorrectedGraphRawBorel432(w:ℂ):
    (actualFirstHeldCorrectedGraphRaw432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC Gout w).borel:=by
  have hH:=actualFirstHeldVariableBandProjectionBorel432 Ustar hUs z0 L hL m cutC η K readC L a
  exact actualFirstHeldColorOutputGraphBorel432 S H _ (KT w) w
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a) hH
    (actualFirstHeldStationaryColorBorel432 Gout H hG hH)
    (actualFirstHeldOriginalCorrectedKTBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w)

theorem actualFirstHeldCorrectedGraphRawAt432(w:ℂ)(z:Z):
    (actualFirstHeldCorrectedGraphRaw432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC Gout w).at z=
      actualColorOutputGraph (actualFirstVariableS L m (X z) cutF a readX)
        (actualFirstVariableH L m hL (Ustar z) cutC η K a readC)
        (actualColorStationaryC (Gout.at z) (actualFirstVariableH L m hL (Ustar z) cutC η K a readC))
        (actualFirstVariableCorrectedKT L m hL (W z) (X z) (Ustar z) cutF cutC η K a readW readX readC w) w:=by
  simp only [actualFirstHeldCorrectedGraphRaw432,actualFirstHeldColorOutputGraphAt432,actualFirstHeldStationaryColorAt432,
    actualFirstHeldVariableSmoothColumnAt432,actualFirstHeldVariableBandProjectionAt432,
    actualFirstHeldOriginalCorrectedKTAt432,actualFirstVariableS,actualFirstVariableH]

local notation "Raw" => fun w=>actualFirstHeldCorrectedGraphRaw432 W X Ustar z0 L m hL cutF cutC
  η K a readW readX readC Gout w
local notation "Flat" => actualFirstHeldCorrectedGraphRaw432 (fun _=>1) (fun _=>1) (fun _=>1)
  z0 L m hL cutF cutC η K a readW readX readC (scale 0 Gout) 0

def actualFirstHeldCorrectedGroupedGraph432(w:ℂ):HB Z C C Read:=
  actualFirstHeldGroupedOutputGraph432 z0 a L (Raw w) Flat (fun _ _=>Equiv.refl _) Ustar readC

theorem actualFirstHeldCorrectedGroupedGraphBorel432(w:ℂ):
    (actualFirstHeldCorrectedGroupedGraph432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC Gout w).borel:=
  actualFirstHeldGroupedOutputGraphBorel432 z0 a L _ _ _ Ustar readC
    (actualFirstHeldCorrectedGraphRawBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC η K a
      readW readX readC Gout hG w)
    (actualFirstHeldCorrectedGraphRawBorel432 (fun _=>1) (fun _=>1) (fun _=>1)
      (fun _=>measurable_const) (fun _=>measurable_const) (fun _=>measurable_const)
      z0 L m hL cutF cutC η K a readW readX readC (scale 0 Gout) (scale_borel _ _ hG) 0) hUs

theorem actualFirstHeldCorrectedGroupedGraphAt432(w:ℂ)(z:Z):
    (actualFirstHeldCorrectedGroupedGraph432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC Gout w).at z=
      actualFirstVariableCorrectedGraph L m hL (W z) (X z) (Ustar z)
        cutF cutC η K a readW readX readC (Gout.at z) w:=by
  simp only [actualFirstHeldCorrectedGroupedGraph432,actualFirstHeldGroupedOutputGraphAt432,
    actualFirstHeldCorrectedGraphRawAt432,scale_at,actualFirstVariableCorrectedGraph]

end
end Step17Source.Occupied.Marked
