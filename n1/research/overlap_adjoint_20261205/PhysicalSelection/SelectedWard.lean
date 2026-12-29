import PhysicalSelection.HeatBandWard
import PhysicalSelection.BarGraph
import CommonRing.RegistryWard

/-! Original Hilbert Ward identities on the heat sequence act on every
selected registration of the indicated field and supercharge columns. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 4200000
set_option maxRecDepth 6200
variable {H K W J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [AddCommGroup W] [Module ℂ W] [Encodable J] [Encodable I]
 (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (F:ContinuumFields S.resolution (Bool×W)) (B:ℕ→H→L[ℂ]H)
 (M:Bool×W→OriginalU06HeatFamily851 S) (b:J→Bool×W)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 L n)) (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (hGen:∀ j,IsTranslationGenerator S j (F.susy.P j))
 (hCharge:∀ e i k,originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff e i k∈
    closure (range (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b)))))
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum D0 C.R hRead
local notation "hBand" => originalRNPhysicalReadBand851 L S C.spectrum D0 C.R hOld
local notation "R0" => originalRNPhysicalBasisContinuum851 L B M b C hRead F hM hLin

local notation "reg" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge
local notation "act" => originalRNPhysicalChargeAct851 S F.susy
local notation "matrix" => originalRNPhysicalBasisActualHeat851 L B M b C hRead F hM hLin

omit [AddCommGroup W] [Module ℂ W] in
theorem selected_charge_ward (e : Bool) (i : Fin 2) (x y : Bool × W) (p : Bool)
    (h : SmoothHeatWard (M x) (M y) (act e i) (act (!e) i) p) :
    BandWard (reg e i) (reg (!e) i) ((R0).point x).form ((R0).point y).form p := by
  apply heat_band_ward C (M x) (M y) (matrix x) (matrix y) hBand
    (originalRNPhysicalBasisHeightRead851 L B M b C hRead F hM hLin x)
    (originalRNPhysicalBasisHeightRead851 L B M b C hRead F hM hLin y)
    (reg e i) (reg (!e) i) (originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff e i)
    (originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff (!e) i)
    (originalRNPhysicalSelectedChargeFamily_read851 F hGen C hBand hCharge e i)
    (originalRNPhysicalSelectedChargeFamily_read851 F hGen C hBand hCharge (!e) i)
  intro n j k u w
  rw [originalRNPhysicalChargeCol_read851,originalRNPhysicalChargeCol_read851]
  exact h n (originalRNPhysicalBandCore851 S j u) (originalRNPhysicalBandCore851 S k w)

variable {G : Type} [Group G] [TopologicalSpace G] (A : ActualRNU18Registry C.spectrum W G)
    (q bar : Fin 2 → Module.End ℂ W)

theorem selected_registry_ward (par : ∀ i, F.parity i = i.1)
    (left : ∀ i p w, SmoothHeatWard (M (p,w)) (M (!p,q i w)) (F.susy.Q i) (F.susy.bar i) p)
    (right : ∀ i p w, SmoothHeatWard (M (p,w)) (M (!p,bar i w)) (F.susy.bar i) (F.susy.Q i) p)
    (fields : A.F = R0) (charge : A.Q = reg false) (conjCharge : A.B = reg true) :
    RegistryWard A q bar := by
  constructor
  · intro i
    rw [fields]
    exact par i
  · intro i p w
    rw [fields,charge,conjCharge]
    exact selected_charge_ward L F B M b C hRead hM hLin hGen hCharge false i
      (p,w) (!p,q i w) p (left i p w)
  · intro i p w
    rw [fields,charge,conjCharge]
    exact selected_charge_ward L F B M b C hRead hM hLin hGen hCharge true i
      (p,w) (!p,bar i w) p (right i p w)

#print axioms XuGap.NativeSchwartz.selected_charge_ward
#print axioms XuGap.NativeSchwartz.selected_registry_ward
end XuGap.NativeSchwartz
