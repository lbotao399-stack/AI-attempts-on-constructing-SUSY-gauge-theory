import YM.CF.Ups.Fawn
import YM.CF.Vp929.Fixed.Delivery
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Py.FixedCollar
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

open Pyx Girt
/-! Candidate native zero-step. The cutoff is fixed below the absolute
repair threshold. The scalar is the normalized physical Wilson weight,
NOT Vale.capP and NOT the hard running masked action. -/
def fixedCutoff (ψ : ℝ → ℝ) (r : ℝ) (u : SU.group.El) : ℝ :=
  ψ (SU.group.chord u ^ 2 / r^2)

def fixedWeight {n : Side} (ψ : ℝ → ℝ) (r β : ℝ) (U : Pane n) : ℂ :=
  ((Wilson.bare β U * ∏ p : Face (Per (More n)), fixedCutoff ψ r (faceValue U p)) : ℝ)

lemma fixedWeight_gauge {n : Side} (ψ : ℝ → ℝ) (r β : ℝ)
    (U : Pane n) (g : Seat n → SU.group.El) :
    fixedWeight ψ r β (Lattice.gauge g U) = fixedWeight ψ r β U := by
  unfold fixedWeight Wilson.bare
  rw [energy_gauge]
  simp_rw [fixedCutoff, face_gauge, Gauge.chord_conj]

lemma fixedWeight_unflagged {n : Side} (ψ : ℝ → ℝ) {r k : ℝ}
    (hr : 0 < r) (hk : r < k)
    (hψ : ∀ t ≥ 1, ψ t = 0) (β : ℝ) (U : Pane n)
    (hw : fixedWeight ψ r β U ≠ 0) : flags k U = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨p,_,hp⟩ := (flags_spec ..).mp hi
  have h1 : 1 ≤ SU.group.chord (faceValue U p)^2 / r^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    nlinarith [show r < SU.group.chord (faceValue U p) from hk.trans hp]
  have hz : fixedCutoff ψ r (faceValue U p) = 0 := hψ _ h1
  apply hw
  unfold fixedWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ p) hz, mul_zero, Complex.ofReal_zero]

variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group}
    {V : Grace K R L} {d : ℝ} {N B m : Side}
    {U : Grasp V.U B d} {W : GivenX V U}
    (J : Robes N V W) {q : Chi}
    {S : Cape m B R.L} (l : ℕ) (H : Rate.CanCape J q m S)
    (ψ : ℝ → ℝ) (r β : ℝ)

/-- The raw Fock density with one fixed scalar Wilson collar. -/
def physicalRef (y : Orbit (cell m B R.L l)) : Phys (cell m B R.L l) :=
  fixedWeight ψ r β y.1 • changeM U y.1 babyM

/-- Gauge transport of the concrete soft startup source. The zero case is
handled before reading the raw ket. Nonzero weight only forces flags at J.k
empty; nothing is asserted about the current Month threshold. -/
lemma physicalRef_frame (hr : 0 < r) (hk : r < J.k)
    (hψ : ∀ t ≥ 1, ψ t = 0) (g : Seat (cell m B R.L l) → SU.group.El)
    (y : Orbit (cell m B R.L l)) :
    physicalRef (U:=U) (m:=m) l ψ r β (gird g y) =
      effectK (tradew (cell m B R.L l) g).val (physicalRef (U:=U) (m:=m) l ψ r β y) := by
  change fixedWeight ψ r β (Lattice.gauge g y.1) • changeM U (Lattice.gauge g y.1) babyM =
      effectK (tradew (cell m B R.L l) g).val (fixedWeight ψ r β y.1 • changeM U y.1 babyM)
  rw [fixedWeight_gauge]
  by_cases h : fixedWeight ψ r β y.1 = 0
  · rw [h,zero_smul,zero_smul,map_zero]
  have hf := fixedWeight_unflagged ψ hr hk hψ β y.1 h
  let T := (H l).paid
  have he : S l y = y.1 := funext fun i => T.lamp y.1 y.2 i (by simp [hf])
  have hguard : Guard y.1 d := he ▸ (T.paid y).shrink J.hr.le
  rw [Hive.honey_x W.pearl V.note (J.gran.trans (H l).size)
    (by have hv := V.L.lobby; have hw := R.order_cut; omega) hguard]
  exact (map_smul (acts _) ..).symm

end YM.CF.Py.FixedCollar
