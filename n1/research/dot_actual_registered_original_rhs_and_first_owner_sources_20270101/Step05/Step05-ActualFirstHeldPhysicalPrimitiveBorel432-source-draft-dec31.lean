import Step05ActualFirstHeldCompressionKTPathBorel432
import Step05ActualFirstHeldGroupedPhysicalDifferenceBorel432

/-! Literal physical raw M0/particle/hole primitives from the
same KT, with comparison P1 separate and constant realForm spin.
Actual author slot split and finite resolver are preserved. -/
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
local notation "F" => SpinSite N
local notation "C" => SpinSite M
local notation "P" => SpinCompression N M
open ActualFirstHeldCountableColorPath432
variable (S:HB Z F C Read)(B:HB Z F F Read)(H:HB Z C C Read)
variable (KT:HB Z (F⊕C) P Read)

def actualFirstHeldColorInternal432 (w:ℂ):HB Z F F Read:=
  mul (mul B (left KT)) (actualFirstHeldColorAF432 S w)

def actualFirstHeldColorParticleEnd432 (w:ℂ):HB Z C F Read:=
  mul (right KT) (actualFirstHeldColorAF432 S w)

def actualFirstHeldColorHoleEnd432 (w:ℂ):HB Z F C Read:=
  mul (mul (mul B (left KT)) (actualFirstHeldColorAG432 S w)) H

theorem actualFirstHeldColorInternalAt432 (w:ℂ)(z:Z):
    (actualFirstHeldColorInternal432 S B KT w).at z=
      actualColorInternal (S.at z) (B.at z) (KT.at z) w:=by
  simp [actualFirstHeldColorInternal432,actualColorInternal,mul_at,left_at,actualFirstHeldColorAFAt432]

theorem actualFirstHeldColorParticleEndAt432 (w:ℂ)(z:Z):
    (actualFirstHeldColorParticleEnd432 S KT w).at z=
      actualColorParticleEnd (S.at z) (KT.at z) w:=by
  simp [actualFirstHeldColorParticleEnd432,actualColorParticleEnd,mul_at,right_at,actualFirstHeldColorAFAt432]

theorem actualFirstHeldColorHoleEndAt432 (w:ℂ)(z:Z):
    (actualFirstHeldColorHoleEnd432 S B H KT w).at z=
      actualColorHoleEnd (S.at z) (B.at z) (H.at z) (KT.at z) w:=by
  simp [actualFirstHeldColorHoleEnd432,actualColorHoleEnd,mul_at,left_at,actualFirstHeldColorAGAt432]

theorem actualFirstHeldColorInternalBorel432 (w:ℂ)(hS:S.borel)(hB:B.borel)(hK:KT.borel):
    (actualFirstHeldColorInternal432 S B KT w).borel:=
  mul_borel _ _ (mul_borel _ _ hB (left_borel _ hK)) (actualFirstHeldColorAFBorel432 S w hS)

theorem actualFirstHeldColorParticleEndBorel432 (w:ℂ)(hS:S.borel)(hK:KT.borel):
    (actualFirstHeldColorParticleEnd432 S KT w).borel:=
  mul_borel _ _ (right_borel _ hK) (actualFirstHeldColorAFBorel432 S w hS)

theorem actualFirstHeldColorHoleEndBorel432 (w:ℂ)(hS:S.borel)(hB:B.borel)(hH:H.borel)(hK:KT.borel):
    (actualFirstHeldColorHoleEnd432 S B H KT w).borel:=
  mul_borel _ _ (mul_borel _ _ (mul_borel _ _ hB (left_borel _ hK))
    (actualFirstHeldColorAGBorel432 S w hS)) hH

def actualFirstHeldComplement432 (Q:HB Z F F Read):HB Z F F Read:=
  add (const ActualCountableColorPath.one) (scale (-1) Q)

theorem actualFirstHeldComplementAt432 (Q:HB Z F F Read)(z:Z):
    (actualFirstHeldComplement432 Q).at z=ActualCountableColorPath.one.add ((Q.at z).scale (-1)):=by
  simp [actualFirstHeldComplement432,add_at,scale_at,const_at]

theorem actualFirstHeldComplementBorel432 (Q:HB Z F F Read)(hQ:Q.borel):
    (actualFirstHeldComplement432 Q).borel:=add_borel _ _ (const_borel _) (scale_borel _ _ hQ)

variable (Cout:HB Z C C Read)

def actualFirstHeldStationaryColor432 (G Q:HB Z C C Read):HB Z C C Read:=
  mul (mul (add (const ActualCountableColorPath.one) (scale (-1) Q)) G) Q

theorem actualFirstHeldStationaryColorAt432 (G Q:HB Z C C Read)(z:Z):
    (actualFirstHeldStationaryColor432 G Q).at z=actualColorStationaryC (G.at z) (Q.at z):=by
  simp [actualFirstHeldStationaryColor432,actualColorStationaryC,mul_at,add_at,scale_at,const_at]

theorem actualFirstHeldStationaryColorBorel432 (G Q:HB Z C C Read)(hG:G.borel)(hQ:Q.borel):
    (actualFirstHeldStationaryColor432 G Q).borel:=
  mul_borel _ _ (mul_borel _ _ (add_borel _ _ (const_borel _) (scale_borel _ _ hQ)) hG) hQ

def actualFirstHeldColorOutputGraph432 (w:ℂ):HB Z C C Read:=
  add (scale (-1) (mul (mul (right KT) (actualFirstHeldColorAG432 S w)) H)) (scale (-1) Cout)

theorem actualFirstHeldColorOutputGraphAt432 (w:ℂ)(z:Z):
    (actualFirstHeldColorOutputGraph432 S H Cout KT w).at z=
      actualColorOutputGraph (S.at z) (H.at z) (Cout.at z) (KT.at z) w:=by
  simp [actualFirstHeldColorOutputGraph432,actualColorOutputGraph,mul_at,add_at,scale_at,right_at,
    actualFirstHeldColorAGAt432]

theorem actualFirstHeldColorOutputGraphBorel432 (w:ℂ)(hS:S.borel)(hH:H.borel)(hC:Cout.borel)(hK:KT.borel):
    (actualFirstHeldColorOutputGraph432 S H Cout KT w).borel:=
  add_borel _ _ (scale_borel _ _ (mul_borel _ _
    (mul_borel _ _ (right_borel _ hK) (actualFirstHeldColorAGBorel432 S w hS)) hH))
    (scale_borel _ _ hC)

variable {I J:ℕ+}

def actualFirstHeldAuthorResolvedFinite432 (A:HB Z (SpinSite I) (SpinSite J) Read)
    (keep:∀i j,Finset (A.shape.Path i j)):ActualHeldPathFamily Z (Slot I) (Slot J) where
  shape:=actualAuthorResolvedFinite A.shape keep
  coeff z i j p:=A.coeff z (actualSpinSlotSplit I i).1 (actualSpinSlotSplit J j).1 p.val
    (actualSpinSlotSplit I i).2 (actualSpinSlotSplit J j).2

theorem actualFirstHeldAuthorResolvedFiniteAt432 (A:HB Z (SpinSite I) (SpinSite J) Read)
    (keep:∀i j,Finset (A.shape.Path i j))(z:Z):
    (actualFirstHeldAuthorResolvedFinite432 A keep).at z=actualAuthorResolvedFinite (A.at z) keep:=rfl

theorem actualFirstHeldAuthorResolvedFiniteBorel432 (A:HB Z (SpinSite I) (SpinSite J) Read)
    (keep:∀i j,Finset (A.shape.Path i j))(hA:A.borel):
    actualHeldPathBorel432 (actualFirstHeldAuthorResolvedFinite432 A keep):=by
  intro i j p
  exact hA _ _ p.val _ _

end
end Step17Source.Occupied.Marked
