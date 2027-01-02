import YM.CF.Vp929.Ladder.Record
import YM.CF.Vp929.Ladder.Hop
import YM.CF.Vp929.Ladder.CommonReference

/-! Compare a branch to one starting a step earlier (or at same mesh, budget switched). -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief VolumeRate
open scoped Mew
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
variable {d : ℝ} {m m' n n' N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
  {h x x' delay : ℝ} {C D R0 : ℝ → ℝ} {N0 k k' : ℕ} {P : Prescription R B}

namespace Branch
local notation "Z₀" => sites (cell m B R.L 0)
local notation "Rₓ" => (strip x/8)

/-- For the actual new-pivot reference start, keep the old positive-slit
solution as an exact zero-offset solution on the new branch. No
offset comparison to a different hard startup is required. -/
lemma switch_reference (H : Service V U W J q h D C R0 P N0 delay)
    (hh : 0 ≤ h) (hk : 0 < k) {A : Branch W m k x N0}
    (a : Bon J q h D delay A) (ref : Reference B)
    (old : RepresentsReference P A ref)
    (z : ℝ) {A' : Branch W m k (x+z) N0}
    (a' : Bon J q h D delay A') (new : RepresentsReference P A' ref)
    (e : A'.toSpine = A.toSpine)
    {b : Bet k} (hz : 0 ≤ z) (t : z ≤ Rₓ/8) (ht : Solved P A z b) :
    Solved P A' 0 b ∧
    Real.exp (-((dleaf R.L x/1000+dleaf R.L (x+z)/1000)*Z₀)) *
      ‖A.bottom b P‖ ≤ ‖A'.bottom b P‖ := by
  have he := Under.refl A.toSpine
  nth_rw 1 [←e] at he
  exact pay_switch_same H hh hk a z a' e
    (fun h h' => commonTopReference P he h h' (fun _ _ => rfl) ref new old)
    hz t ht

/-- Select an exact new-pivot solution at each cutoff, not a neighboring
hard solution. For positive depth it is the very bet obtained at the
old positive slit. At depth zero a fresh ordinary solve suffices. -/
lemma exact_selected_reference (H : Service V U W J q h D C R0 P N0 delay)
    (hh : 1 ≤ h) {τ : ℝ} (hτ : 0 ≤ τ) (tτ : τ ≤ 1/8)
    (A : ∀ k, Branch W m k x N0)
    (A' : ∀ k, Branch W m k (x+τ*Rx x) N0)
    (a : ∀ k, Bon J q h D delay (A k))
    (a' : ∀ k, Bon J q h D delay (A' k))
    (ref : Reference B)
    (old : ∀ k, RepresentsReference P (A k) ref)
    (new : ∀ k, RepresentsReference P (A' k) ref)
    (e : ∀ k, (A' k).toSpine = (A k).toSpine)
    (Z : ∀ k, Record (A k) P) :
    ∀ k, ∃ b : Bet k, Solved P (A' k) 0 b ∧
      (0 < k →
        Real.exp (-((dleaf R.L x/1000+dleaf R.L (x+τ*Rx x)/1000)*Z₀)) *
          ‖(Z k).f τ‖ ≤ ‖(A' k).bottom b P‖) := by
  intro k
  have hx : 1 ≤ x := ((a k).prices _ le_rfl).grade
  have hr : 0 < Rx x := Rx_pos hx
  have hz : 0 ≤ τ*Rx x := mul_nonneg hτ hr.le
  have hz' : τ*Rx x ≤ Rx x/8 := by nlinarith
  by_cases hk : 0 < k
  · obtain ⟨b,hb⟩ := existsSolve H (a k) (z:=τ*Rx x)
      (by rw [abs_of_nonneg hz]; linarith)
    obtain ⟨b',hp⟩ := switch_reference H (zero_le_one.trans hh) hk
      (a k) ref (old k) (τ*Rx x) (a' k) (new k) (e k) hz hz' hb
    refine ⟨b,b',fun _=>?_⟩
    rw [(Z k).real τ ((range_scale hx).mpr (by rw [abs_of_nonneg hz]; linarith)) b hb]
    exact hp
  · obtain ⟨b,hb⟩ := existsSolve H (a' k) (z:=0)
      (by rw [abs_zero]; exact Rx_pos ((a' k).prices _ le_rfl).grade)
    exact ⟨b,hb,fun hk' => False.elim (hk hk')⟩

end Branch
end YM.CF.Py.Rate
