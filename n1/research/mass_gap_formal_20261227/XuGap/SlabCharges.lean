import XuGap.ChargeCompression
import XuGap.ChargeCoordinates
import XuGap.DyadicGrowth

/-!
# Actual low and high pieces of the hook charge

The left time derivative uses the extended slab moment. Only its
restriction to the selected interval enters the smeared block.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


variable {a b d r h M : ℝ}

def JointSpectrum.slabBlock (Y : H →L[ℂ] H) (a b d r : ℝ) (x : Momentum) :=
  S.slabLeft a b r x * Y * S.bandWave d (-(r • x))

theorem JointSpectrum.slabBlock_transfer (Y : H →L[ℂ] H)
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : a ≤ b) (hg : h ≤ a - d) (hm : ‖Y‖ ≤ M) :
    TranslatedBlock (axis 0) r M h (S.slabBlock Y a b d r) := by
  have ha' := hd.trans ha
  have hb' := ha'.trans hb
  have hl (w : H) : a * ‖w‖ ≤ ‖S.read (slabMoment a b) w‖ := by
    rcases ha'.eq_or_lt with h₀|hp
    · rw [← h₀,zero_mul]
      exact norm_nonneg _
    exact S.slab_lower hp b w
  refine translated_compression (axis 0) (S.slabLeft a b r)
    (fun x => S.bandWave d (-(r • x))) Y (S.read (slabMoment a b)) (S.HP d)
    hm ?_ (fun _ => S.bandWave_norm _ _) ?_ ?_ ?_ ?_
    hl (S.HP_bound hd) hg
  · intro x
    exact (norm_mul_le _ _).trans (mul_le_one₀ (S.slab_norm a b)
      (norm_nonneg _) (S.bandWave_norm _ _))
  · exact continuous_const.mul ((S.bandWave_cont hb').comp (continuous_const.smul continuous_id))
  · exact (S.bandWave_cont hd).comp (continuous_const.smul continuous_id).neg
  · exact S.slab_slope hb r
  · exact S.time_right d r

variable [CompleteSpace H]

theorem JointSpectrum.slab_smear (Y : H →L[ℂ] H) (a : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (r : ℝ) (f : Profiles Momentum (axis 0)) :
    S.slab a b * smear volume r (f.f 0) (S.pointWave Y b d r) =
      smear volume r (f.f 0) (S.slabBlock Y a b d r) := by
  have hi : Integrable (fun x => f.f 0 x • S.pointWave Y b d r x) :=
    ((f.cont 0).smul (S.pointWave_cont Y hb hd r)).integrable_of_hasCompactSupport
      (f.supp 0).smul_right
  let A := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (S.slab a b)
  change A _ = _
  rw [smear,smear,map_smul,← A.integral_comp_comm hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  change _ • (S.slab a b * (S.bandWave b (r • x) * Y * S.bandWave d (-(r • x)))) =
    _ • (S.slab a b * S.bandWave b (r • x) * Y * S.bandWave d (-(r • x)))
  simp only [mul_assoc]

variable {S} {ι L : Type*} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)
  (i : TripleIndex → ι) (j : HookIdx)

theorem ContinuumSector.low_charge_block (b d r : ℝ)
    (hm : ∀ p, ‖originOp (X.fields.form (i p)) b‖ ≤ M) :
    ChargeBlock (chargeCost j) r M 0 (X.boundedCharge i j b d r) :=
  physical_charge_block j _ (fun p x => (S.pointWave_bound _ _ _ _ x).trans (hm p))
    (fun hh => False.elim (lt_irrefl _ hh))

def ContinuumSector.highCharge (a b d r : ℝ) :=
  S.slab a b * X.boundedCharge i j b d r

theorem ContinuumSector.high_charge_block (hd : 0 ≤ d) (ha : d ≤ a) (hb : a ≤ b)
    (hg : h ≤ a - d) (hm : ∀ p, ‖originOp (X.fields.form (i p)) b‖ ≤ M) :
    ChargeBlock (chargeCost j) r M h (X.highCharge i j a b d r) := by
  unfold highCharge boundedCharge
  rw [Finset.mul_sum]
  simp_rw [S.slab_smear _ _ (hd.trans (ha.trans hb)) hd r]
  exact physical_charge_block j _
    (fun p => (S.slabBlock_transfer _ hd ha hb hg (hm p)).2.1)
    (fun _ p => S.slabBlock_transfer _ hd ha hb hg (hm p))

theorem ContinuumSector.highCharge_apply (hd : 0 ≤ d) (ha : d ≤ a) (hb : a ≤ b)
    (hr : 0 < r) (v : H) :
    X.highCharge i j a b d r v =
      S.slab a b (X.fields.localCharge i j r ((S.input d).includeBand v)) := by
  rw [highCharge,ContinuousLinearMap.mul_apply,X.boundedCharge_apply i j hd (ha.trans hb) hr,
    ← ContinuousLinearMap.mul_apply,JointSpectrum.slab,sub_mul,S.nested le_rfl,S.nested hb]

#print axioms XuGap.JointSpectrum.slabBlock_transfer
#print axioms XuGap.JointSpectrum.slab_smear
#print axioms XuGap.ContinuumSector.low_charge_block
#print axioms XuGap.ContinuumSector.high_charge_block
#print axioms XuGap.ContinuumSector.highCharge_apply

end XuGap
