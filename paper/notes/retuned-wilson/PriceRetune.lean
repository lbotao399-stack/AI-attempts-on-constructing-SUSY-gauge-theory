import PriceFilm
import YM.CF.Vp929.Stage.Limsup
import YM.CF.Vp929.Fixed.Move

/-! # Retuning a smooth fixed Wilson regulator on the original branch -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7500
set_option maxHeartbeats 1800000
noncomputable section
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.RG
open YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Tulip YM.CF.Ione
open YM.CF.Py YM.CF.Py.Rate YM.CF.Vale YM.CF.Vale.Grace
open YM.CF.Thera YM.CF.Paige YM.CF.Spire YM.CF.Peaks YM.CF.Dial YM.Tree
open Cascade
open YM.Push.SectorMeasure (Chi)
open YM.CF.VolumeRate YM.CF.Fock YM.Tree
open Filter MeasureTheory ConnectedCutoff
open scoped Matrix.Norms.L2Operator ContDiff
attribute [local instance] opCStarAlgebra

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ x h delay : ℝ} {B m N : Side} {U : Grasp V.U B δ}
    {W : GivenX V U} {N₀ k : ℕ} {J : Robes N V W} {q : Chi} {D C R₀ : ℝ → ℝ}
    {P : Prescription R B} {A : Py.Rate.Branch W m k x N₀}

theorem price_bon (f r : ℝ → ℝ) (ha : A.Bon J q h D delay)
    (hcap : ∀ z : ℂ, enters (hat R.L x k) z →
      (priceBranch A f r).allCorr h k ((priceBranch A f r).start z) ∧
      (z.im = 0 → ((priceBranch A f r).start z).2 = 0)) :
    (priceBranch A f r).Bon J q h D delay :=
  ⟨ha.can,ha.late,ha.prices,ha.pilots,hcap,
    fun _ hs _ _ hb => priceFilm K.top.clip (A.T.a k) f r hs hb⟩

theorem price_branch_top (f r : ℝ → ℝ) {b : Bet k}
    (hb : Branch.RealQ (priceBranch A f r) b) (P : Prescription R B) :
    (priceBranch A f r).gram P b k =
      priceLaunch V.L (b.read k).re (A.T.a k) f r (cell m B R.L k) := by
  have hc := (priceBranch A f r).corr_top P b
  rw [← hb.coeRe k le_rfl,priceBranch_real] at hc
  have hv : (priceBranch A f r).offset P b k = 0 := by
    rw [Branch.offset.eq_1 P _ b k,dif_neg (lt_irrefl _)]
  unfold Branch.gram Branch.chargeLevel
  rw [hc,hv,Nat.sub_self,Gold.Last.top]
  rfl

theorem price_partition_top (H : Service V U W J q h D C R₀ P N₀ delay)
    (ha : A.Bon J q h D delay) {b : Bet k} {z : ℝ} (hb : Branch.Solved P A z b)
    (j : ℕ) (hj : j ≤ k) :
    partitionZ (A.gram P b j) U (A.loom j) = partitionZ (A.gram P b k) U (A.loom k) := by
  exact Nat.decreasingInduction (motive:=fun i _ =>
    partitionZ (A.gram P b i) U (A.loom i) = partitionZ (A.gram P b k) U (A.loom k))
    (fun i hi ih => (ha.partition H hb i hi).trans ih) rfl hj

/-- For each sufficiently deep cutoff, use the same last scale coupling
and the same blocking choices. Only the top activities and the trajectory
of inverse couplings change. -/
theorem price_retuned (H : Service V U W J q h D C R₀ P N₀ delay)
    (hh : 1 ≤ h) (hx : 0 < x) (hD : K.top.clip.direct ≤ 1)
    {w : SU2 → ℝ} (hw : IsCutoff w) (hs : ∀ g : SU2, J.k < size g → w g = 0) :
    ∃ (d : ℝ) (f r : ℝ → ℝ), matchedShift w d ∧
    ∀ᶠ i : ℕ in atTop, ∀ (m : Side) (A : Py.Rate.Branch W m (i+1) x N₀),
      A.Bon J q h D delay →
      let Y := priceBranch A f r
      let M := mesh m R.L (i+1)
      let n := cell m B R.L (i+1)
      Y.Bon J q h D delay ∧
      ∃ b : Bet (i+1), Branch.Solved P Y 0 b ∧ b.read 0 = (x:ℂ) ∧
        let u := (b.read (i+1)).re
        let Z := Y.gram P b (i+1)
        let c := (Real.exp (u-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (Domain M B))
        matchedX (hat R.L x (i+1)) u ∧ Z = priceLaunch V.L u (A.T.a (i+1)) f r n ∧
        (∀ j ≤ i+1, partitionZ (Y.gram P b j) U (Y.loom j) = partitionZ Z U (Y.loom (i+1))) ∧
        (c : ℂ) * partitionZ Z U (Y.loom (i+1)) =
          latticeIntegral (N:=n) (u-d) w (fun _ => 1) / massIntegral n ∧
        partitionZ Z U (Y.loom (i+1)) ≠ 0 ∧
        ∀ O : GaugeField (Domain M B) → Grassmann n, Tame O →
          orbitValue (priceMark M B O (denZ Z U (Y.loom (i+1)))) /
            partitionZ Z U (Y.loom (i+1)) = expectation (u-d) w O := by
  obtain ⟨d,f,r,hd,_,_,_,_,hrw,hc⟩ := price_cap W hw hx hD
  refine ⟨d,f,r,hd,?_⟩
  filter_upwards [hc] with i hi
  intro m A ha
  obtain ⟨hcap,hdec,hlog⟩ :=
    hi N₀ m A h (zero_le_one.trans hh) D (ha.clocks (i+1))
  have hy := price_bon f r ha hcap
  obtain ⟨b,hb⟩ := Branch.existsSolve H hy (z:=0) (by
    rw [abs_zero]
    exact Branch.Rx_pos (ha.prices _ le_rfl).grade)
  have hm := matched_of_enters (ha.clocks (i+1))
    (hy.beta_ok H hb.toRealQ (i+1) le_rfl).2
  have htop := price_branch_top f r hb.toRealQ P
  refine ⟨hy,b,hb,?_,hm,htop,price_partition_top H hy hb,?_⟩
  · simpa using Branch.Bon.anchor hb
  rw [htop]
  have ht := (ha.can.cape (i+1)).paid
  have hu := J.gran.trans (ha.can.cape (i+1)).size
  obtain ⟨hZ,hNZ,hO⟩ := price_physical U (b.read (i+1)).re (A.T.a (i+1)) f r
    (m:=mesh m R.L (i+1)) (x:=J.k) {ht with paid := fun j => (ht.paid j).shrink J.hr.le}
    hu hdec (ha.can.isle (i+1)) hw hrw hlog hs
  exact ⟨hZ,hNZ,fun O hO' => (hO O hO').2.2⟩

end Paper.Occupied
