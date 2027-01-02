import PriceRetune
import Paper.Flow

/-! # Nonvanishing on the periods and depths selected by the sharp theory -/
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
open Filter MeasureTheory ConnectedCutoff YM.CF.Py.Rate.LocalLimit YM.CF.Cloak
open scoped Matrix.Norms.L2Operator ContDiff
attribute [local instance] opCStarAlgebra

variable {P : Setting} {F : (s : Side) → Scree.Loom s → Prop}

/-- Use the exact spine of each elected sharp parcel, in particular the
frequency of the base period. The depth threshold is independent of the
period. The statement includes the Wilson numerator on this same solution. -/
theorem price_course_solutions (Y : Preparation.Course P F) {w : SU2 → ℝ}
    (hw : IsCutoff w) (hs : ∀ g : SU2, P.J.k < size g → w g = 0) :
    ∃ (d : ℝ) (f r : ℝ → ℝ), matchedShift w d ∧
    ∀ᶠ l : ℕ in atTop, ∀ i : ℕ,
      let A := Actual Y.meter (Y.voyage i).funds (Y.voyage i).CapeT
        (Preparation.gaugeFreq P (Y.tile*P.M)) (Y.uv l)
      let B := priceBranch A f r
      B.Bon P.J Chi.canonical P.h P.δ P.delay ∧
      ∃ b' : Bet (Y.uv l), Branch.Solved P.P B 0 b' ∧ b'.read 0 = (P.x:ℂ) ∧
        let u := (b'.read (Y.uv l)).re
        let Z := B.gram P.P b' (Y.uv l)
        let L := mesh (Y.ir i) P.R.L (Y.uv l)
        let n := P.Ctor (Y.ir i) (Y.uv l)
        matchedX (hat P.R.L P.x (Y.uv l)) u ∧
        partitionZ Z P.U (B.loom (Y.uv l)) ≠ 0 ∧
        ∀ O : GaugeField (Domain L P.block) → Grassmann n, Tame O →
          orbitValue (priceMark L P.block O (denZ Z P.U (B.loom (Y.uv l)))) /
            partitionZ Z P.U (B.loom (Y.uv l)) = expectation (u-d) w O := by
  obtain ⟨d,f,r,hd,ht⟩ := price_retuned P.H P.height (zero_lt_one.trans_le Y.oneP) P.direct hw hs
  obtain ⟨n,hn⟩ := eventually_atTop.mp ht
  refine ⟨d,f,r,hd,?_⟩
  filter_upwards [Y.uv_grows.tendsto_atTop.eventually_ge_atTop (n+1)] with l hl
  intro i
  generalize Y.uv l = k at hl ⊢
  cases k with
  | zero => omega
  | succ k =>
    intro A B
    have hA := ((Y.voyage i).paths (k+1)).paid
    obtain ⟨hB,b',hb',h0,hm,_,_,_,hz,ho⟩ := hn k (Nat.le_of_succ_le_succ hl) (Y.ir i) A hA
    exact ⟨hB,b',hb',h0,hm,hz,ho⟩

theorem price_ratio_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z z' : ℂ} {u u' : E} {a ε M : ℝ} (hz : z ≠ 0) (ha : 0 < a) (hs : a ≤ ‖z'‖)
    (hF : ‖u - u'‖ ≤ ε) (he : ‖z - z'‖ ≤ ε) (hm : ‖z⁻¹ • u‖ ≤ M) :
    ‖z⁻¹ • u - z'⁻¹ • u'‖ ≤ ε * (1 + M) / a := by
  have hz' : z' ≠ 0 := norm_pos_iff.mp (ha.trans_le hs)
  have hv : z' • (z⁻¹ • u - z'⁻¹ • u') = (u-u') - (z-z') • (z⁻¹ • u) := by
    simp only [smul_sub,sub_smul,smul_smul,mul_inv_cancel₀ hz,mul_inv_cancel₀ hz',one_smul]
    abel
  rw [le_div_iff₀ ha,mul_comm]
  refine (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ?_
  rw [← norm_smul,hv]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,mul_add,mul_one]
  exact add_le_add hF (mul_le_mul he hm (norm_nonneg _) ((norm_nonneg _).trans he))

/-- No new sharp solution is chosen. The denominator estimate is for one
fixed elected period and level, and for every paired solution at that depth.
The admissible depth threshold here can depend on the period and the level. -/
theorem price_course_lower (Y : Preparation.Course P F) (i j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop,
      let A := Actual Y.meter (Y.voyage i).funds (Y.voyage i).CapeT
        (Preparation.gaugeFreq P (Y.tile*P.M)) (Y.uv l)
      let S := (Y.voyage i).CapeT j
      let η := Real.exp (-Y.charge j * sites (P.Ctor (Y.ir i) j))
      ∃ b : Bet (Y.uv l), Branch.Solved P.P A 0 b ∧
        ((Y.voyage i).X (Y.uv l)).gram = A.gram P.P b ∧
        η ≤ ‖compensated P.U (A.gram P.P b j) S‖ ∧
        ∀ (f r : ℝ → ℝ) (b' : Bet (Y.uv l)),
          let B := priceBranch A f r
          B.Bon P.J Chi.canonical P.h P.δ P.delay → Branch.Solved P.P B 0 b' →
          let Z := A.gram P.P b j
          let Z' := B.gram P.P b' j
          |Z.beta - Z'.beta| ≤ ε ∧
          (∀ y, ‖field P.U Z S y - field P.U Z' S y‖ ≤ ε) ∧
          ‖compensated P.U Z S - compensated P.U Z' S‖ ≤ ε ∧
          η / 2 ≤ ‖compensated P.U Z' S‖ ∧
          ∀ y, ‖(compensated P.U Z S)⁻¹ • field P.U Z S y -
                  (compensated P.U Z' S)⁻¹ • field P.U Z' S y‖ ≤
            ε * (1 + Real.exp (Y.debt j * sites (P.Ctor (Y.ir i) j))) / (η/2) := by
  let η := Real.exp (-Y.charge j * sites (P.Ctor (Y.ir i) j))
  have hη : 0 < η := Real.exp_pos _
  have h := Branch.limsup P.H P.height (m:=Y.ir i) Y.meter (min ε (η/2))
    (lt_min he (half_pos hη)) j
  filter_upwards [eventually_ge_atTop (Y.voyage i).kick,
    Y.uv_grows.tendsto_atTop.eventually_ge_atTop j,
    Y.uv_grows.tendsto_atTop.eventually h] with l hl hj hc
  intro A S η'
  have hp := (Y.voyage i).paths (Y.uv l)
  obtain ⟨b,hb,hgram,_⟩ := hp.issued
  have hprice := Y.each_level i l j hl hj
  rw [hgram] at hprice
  have hz := hprice.lower
  have hz' : η ≤ ‖compensated P.U (A.gram P.P b j) S‖ := hz
  refine ⟨b,hb,hgram,hz',?_⟩
  intro f r b' B hB hb' Z Z'
  obtain ⟨hβ,hF,hZ⟩ := hc A B b b' 0 rfl rfl rfl hp.paid hB hb hb'
  have hmin : min ε (η/2) ≤ ε := min_le_left _ _
  refine ⟨hβ.trans hmin,fun y => (hF y).trans hmin,hZ.trans hmin,?_⟩
  have hdist : ‖compensated P.U Z S - compensated P.U Z' S‖ ≤ η/2 :=
    hZ.trans (min_le_right _ _)
  have hd := (norm_sub_norm_le (compensated P.U Z S) (compensated P.U Z' S)).trans hdist
  change η ≤ ‖compensated P.U Z S‖ at hz'
  have hlow : η/2 ≤ ‖compensated P.U Z' S‖ := by linarith only [hz',hd]
  refine ⟨hlow,fun y => ?_⟩
  refine price_ratio_error (norm_pos_iff.mp (hη.trans_le hz')) (half_pos hη)
    hlow ((hF y).trans hmin) (hZ.trans hmin) ?_
  have hid : ratioField P.V Z S P.U y = (compensated P.U Z S)⁻¹ • field P.U Z S y := by
    have hne : partitionZ Z P.U S ≠ 0 := hprice.valid
    unfold ratioField field compensated
    rw [smul_smul]
    congr 1
    field_simp
  rw [← hid]
  exact hprice.rate y

end Paper.Occupied
