import PhysicalSelection.PhysicalRegistry
import PhysicalSelection.SelectedWard
import XuGap.ActualOriginalPhysicalGradeWitness

/-! Assemble a selected registry without assuming a chosen selected vacuum,
a list of generated fields, the field action, or supercharge Ward laws there. -/
noncomputable section
open Set Filter Topology
open scoped CompactlySupported BigOperators InnerProductSpace
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 1800000
variable {H K W J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [AddCommGroup W] [Module ℂ W] [Encodable J] [Encodable I]
 {S:JointSpectrum H}
 {G:Type} [Group G] [TopologicalSpace G] (P0:ActualOriginalPoincareFiber (L:=G) S) (g:I→G)
 (F:ContinuumFields S.resolution (Bool×W)) (B:ℕ→H→L[ℂ]H)
 (M:Bool×W→OriginalU06HeatFamily851 S) (b:J→Bool×W)
variable {v:ℕ→K}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) v actualRNPrimitiveRoster_step
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n)) (C.spectrum.read (originalRNPhysicalCutFamily851 (fun i:I=>P0.P (g i)) n)))
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (hGen:∀ j,IsTranslationGenerator S j (F.susy.P j))
 (hCharge:∀ e i k,originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff e i k∈
    closure (range (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b)))))
 (nΓ:ℕ) (hΓ:B nΓ=F.grade.sign)
 (hU:∀ x,Commute F.grade.sign (S.U x))

local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 (fun i:I=>P0.P (g i)) S C.spectrum D0 C.R hRead
local notation "hBand" => originalRNPhysicalReadBand851 (fun i:I=>P0.P (g i)) S C.spectrum D0 C.R hOld
local notation "R0" => originalRNPhysicalBasisContinuum851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin
local notation "Γ" => originalRNPhysicalBasisGrade851 (fun i:I=>P0.P (g i)) B M b C F nΓ hΓ
local notation "Q" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge false
local notation "Bar" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge true
variable (T:ActualOriginalPoincareFiber (L:=G) C.spectrum) (hPos:T.P=P0.P) (hMom:T.G=P0.G)
 (a:G→*Module.End ℂ W) (z:G) (hOrig:ActualPrimaryBareFiber F P0 a z)
 (hW:∀ i,OriginalRNReadEq851
   (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 (fun i:I=>P0.P (g i)) B (M ∘ b))) C.R
   (P0.W (g i):H→L[ℂ]H) (T.W (g i):K→L[ℂ]K))

 (hFixed:∀ l u,C.spectrum.cut 0 u=u→T.W l u=u)
variable [TopologicalSpace.SeparableSpace K] [FrechetUrysohnSpace G]
  (hg : DenseRange g) (hG : Continuous P0.G)
  (hLabel : ∀ i : Bool × W, ∃ A : Finset J, ∃ c : G → J → ℂ,
    (∀ j ∈ A, Continuous (fun l => c l j)) ∧
    ∀ l f, (F.smear (i.1, a l i.2) f).act = ∑ j ∈ A, c l j • (F.smear (b j) f).act)
  (hTest : ∀ f : SpaceTest, Continuous (fun l : G => actualShapePush (P0.P l) f))


local notation "step" => actualRNPrimitiveRoster_step (originalRNPhysicalOldCode851 J I nΓ)
local notation "heat" => originalRNPhysicalBasisActualHeat851 (fun i:I=>P0.P (g i)) B M b C hRead F hM hLin

include hOrig hW hFixed hPos hMom hg hG hLabel hTest hU in
theorem physical_carrier
    (q bar : Fin 2 → Module.End ℂ W)
    (par : ∀ i, F.parity i = i.1)
    (left : ∀ i p w, SmoothHeatWard (M (p,w)) (M (!p,q i w)) (F.susy.Q i) (F.susy.bar i) p)
    (right : ∀ i p w, SmoothHeatWard (M (p,w)) (M (!p,bar i w)) (F.susy.bar i) (F.susy.Q i) p)
    (dense : ∀ F0 : ContinuumFields C.spectrum.resolution (Bool × W),
      (F0.vacuum:K) = v 0 →
      (∀ i f, (F0.smear i f).act = (originalU06RNFullRegister851 (heat i) f).act) →
      Dense (↑(F0.generated.map C.spectrum.resolution.smooth.subtype) : Set K))
    (odd : ∀ Y : K →L[ℂ] K, (∀ i, Y (v i) = v (step i)) → ∃ w : K, w ≠ 0 ∧ Y w = -w)
    (even : Γ (v 0) = v 0)
    (unit : ⟪v 0, v 0⟫_ℂ = 1)
    (rank : ∀ w : K, C.spectrum.cut 0 w = ⟪v 0,w⟫_ℂ • v 0) :
    ∃ R : ActualRNU18Registry C.spectrum W G,
      R.F = R0 ∧ (R.Ω : K) = v 0 ∧ R.A = T ∧ R.a = a ∧ R.z = z ∧
      R.Q = Q ∧ R.B = Bar ∧ R.T = Γ ∧ RegistryWard R q bar := by
  have fixed : C.spectrum.cut 0 (v 0) = v 0 := by rw [rank, unit, one_smul]
  let Ω : C.spectrum.resolution.smooth := ⟨v 0,by
    have hm := C.spectrum.cut_smooth 0 (v 0)
    rwa [fixed] at hm⟩
  have hΩ : ‖(Ω:K)‖ = 1 := by
    change ‖v 0‖ = 1
    have hm := congrArg Complex.re unit
    rw [inner_self_eq_norm_sq_to_K] at hm
    norm_cast at hm
    change ‖v 0‖ ^ 2 = 1 at hm
    nlinarith only [hm, norm_nonneg (v 0)]
  have he : Γ Ω = Ω := even
  let out := originalRNPhysicalBasisSelectedFields851 (fun i:I=>P0.P (g i)) F B M b C hRead hM hLin
    hGen hCharge nΓ hΓ hU Ω hΩ he
  have hd := dense out rfl (fun _ _ => rfl)
  obtain ⟨R,hF,hV,ha,hl,hz,hq,hb,hΓ',_⟩ := physical_registry P0 g F B M b C hRead hM hLin
    hGen hCharge nΓ hΓ hU Ω hΩ he T hPos hMom a z hOrig hW fixed (fun l => hFixed l _ fixed)
    hg hG hLabel hTest hd
    (actualOriginalPhysicalGradeWitness (fun i:I=>P0.P (g i)) B M b F nΓ hΓ C odd) rank
  refine ⟨R,hF,congrArg Subtype.val hV,ha,hl,hz,hq,hb,hΓ',?_⟩
  exact selected_registry_ward (fun i:I=>P0.P (g i)) F B M b C hRead hM hLin hGen hCharge R q bar
    par left right hF hq hb

#print axioms XuGap.NativeSchwartz.physical_carrier
end XuGap.NativeSchwartz
