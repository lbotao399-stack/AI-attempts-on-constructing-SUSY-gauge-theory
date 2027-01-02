import YM.CF.Vp929.Stage.Limsup

/-! Exact original native fixed-period denominator transfer to any
new same-Month/same-Spine Bon branch. Source candidate, unelaborated. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief VolumeRate
open scoped Mew

variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
variable {d : ℝ} {m N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
  {h x delay : ℝ} {C D R0 : ℝ → ℝ} {N0 : ℕ} {P : Prescription R B}

lemma smoothLimsupDenominatorJan02
    (H : Service V U W J q h D C R0 P N0 delay) (hh : 1≤h)
    (T : Month x 1 6 2 N0 V W)
    (A A' : (k : ℕ) → Branch W m k x N0)
    (b b' : (k : ℕ) → Bet k) (z : ℝ)
    (hT : ∀ k,(A k).T=T) (hT' : ∀ k,(A' k).T=T)
    (hSp : ∀ k,(A k).toSpine=(A' k).toSpine)
    (ha : ∀ k,(A k).Bon J q h D delay)
    (ha' : ∀ k,(A' k).Bon J q h D delay)
    (hs : ∀ k,Solved P (A k) z (b k))
    (hs' : ∀ k,Solved P (A' k) z (b' k))
    (n : ℕ → ℕ) (hn : StrictMono n)
    (E : ℝ)
    (hOld : ∀ᶠ t in atTop, Real.exp (-E * sites (cell m B R.L 0)) ≤
      ‖compensated U ((A (n t)).gram P (b (n t)) 0) ((A (n t)).loom 0)‖) :
    ∀ᶠ t in atTop, Real.exp (-(E+Real.log 2) * sites (cell m B R.L 0)) ≤
      ‖compensated U ((A' (n t)).gram P (b' (n t)) 0) ((A' (n t)).loom 0)‖ := by
  let V0 := sites (cell m B R.L 0)
  let a := Real.exp (-E * V0)
  have ha0 : 0<a := Real.exp_pos _
  have hc := Branch.limsup H hh (m:=m) T (a/2) (by positivity) 0
  filter_upwards [hOld,hn.tendsto_atTop.eventually hc] with t ht hc
  let k:=n t
  obtain ⟨_,_,hl⟩ := hc (A k) (A' k) (b k) (b' k) z (hT k) (hT' k)
    (hSp k) (ha k) (ha' k) (hs k) (hs' k)
  let f := compensated U ((A k).gram P (b k) 0) ((A k).loom 0)
  let g := compensated U ((A' k).gram P (b' k) 0) ((A' k).loom 0)
  have hlow : a/2 ≤ ‖g‖ := by
    change a≤‖f‖ at ht
    change ‖f-g‖≤a/2 at hl
    linarith [norm_sub_norm_le f g]
  have hV : 1≤V0 := sites_pos _
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    Real.exp (-(E+Real.log 2)*V0)
        ≤ Real.exp (-E*V0-Real.log 2) := by
          apply Real.exp_monotone
          nlinarith [mul_nonneg h2 (sub_nonneg.mpr hV)]
    _ = a/2 := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2)]; rfl
    _ ≤ ‖g‖ := hlow

end YM.CF.Py.Rate
