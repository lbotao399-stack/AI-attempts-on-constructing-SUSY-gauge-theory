import PriceCap
import YM.CF.Vp929.Stage.Real

/-! # Comparison at ratio 1/4 for branches with a common anchor

The interaction estimate goes backwards. The coupling error starts
at zero and accumulates in the opposite direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000
noncomputable section
namespace Paper.Occupied
open Finset

/-- After multiplication by 4^(k-i), use 3 R - B to telescope. -/
theorem price_quarter_sum (k : ℕ) (R B a : ℕ → ℝ)
    (h0 : B 0 = 0) (hr : 0 ≤ R 0) (hb : ∀ i ≤ k, 0 ≤ B i)
    (ha : ∀ i < k, 0 ≤ a i) (hs : ∑ i ∈ range k, a i ≤ 1/4)
    (hR : ∀ i < k, R i = R (i+1) + B (i+1))
    (hB : ∀ i < k, B (i+1) ≤ B i / 4 + a i * R i) :
    (3 - 4 * ∑ i ∈ range k, a i) * R 0 + B k ≤ 3 * R k ∧
      ∀ i ≤ k, R i + B i ≤ 3/2 * R k := by
  have hle (i : ℕ) (hi : i ≤ k) : R i + B i ≤ R 0 := by
    induction i with
    | zero => simp [h0]
    | succ j ih =>
      rw [← hR j hi]
      exact (le_add_of_nonneg_right (hb j (by omega))).trans (ih (by omega))
  have hpot (i : ℕ) (hi : i ≤ k) :
      (3 - 4 * ∑ j ∈ range i, a j) * R 0 + B i ≤ 3 * R i := by
    induction i with
    | zero => simp [h0]
    | succ j ih =>
      have hj : R j ≤ R 0 :=
        (le_add_of_nonneg_right (hb j (by omega))).trans (hle j (by omega))
      rw [sum_range_succ]
      linarith only [ih (by omega),hR j hi,hB j hi,
        mul_le_mul_of_nonneg_left hj (ha j hi)]
  have hend := hpot k le_rfl
  refine ⟨hend,fun i hi => (hle i hi).trans ?_⟩
  linarith only [hend,hb k le_rfl,mul_le_mul_of_nonneg_right hs hr]

def priceTail (k : ℕ) (p : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if _ : i < k then (priceTail k p t (i+1) + p (i+1))/4 else t
termination_by k-i

theorem priceTail_step {k i : ℕ} {p : ℕ → ℝ} {t : ℝ} (hi : i < k) :
    priceTail k p t i = (priceTail k p t (i+1) + p (i+1))/4 := by
  rw [priceTail.eq_1,dif_pos hi]

theorem priceTail_top (k : ℕ) (p : ℕ → ℝ) (t : ℝ) : priceTail k p t k = t := by
  rw [priceTail.eq_1,dif_neg (lt_irrefl _)]

theorem priceTail_nonneg {k : ℕ} {p : ℕ → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : 0 ≤ t) (i : ℕ) (hi : i ≤ k) : 0 ≤ priceTail k p t i := by
  refine Nat.decreasingInduction (motive:=fun j _ => 0 ≤ priceTail k p t j) ?_ ?_ hi
  · intro j hj ih
    rw [priceTail_step hj]
    exact div_nonneg (add_nonneg ih (hp _)) (by norm_num)
  · rwa [priceTail_top]

theorem price_quarter_scale (k : ℕ) (p a : ℕ → ℝ) {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : 0 ≤ t) (h0 : p 0 = 0)
    (ha : ∀ i < k, 0 ≤ a i) (hs : ∑ i ∈ range k, a i ≤ 1/4)
    (hstep : ∀ i < k, p (i+1) ≤ p i +
      a i * (priceTail k p t (i+1) + p (i+1))) :
    ∀ i ≤ k, 4^(k-i) * (priceTail k p t i + p i) ≤ 3/2 * t := by
  let R (i : ℕ) := 4^(k-i) * priceTail k p t i
  let B (i : ℕ) := 4^(k-i) * p i
  have he (i : ℕ) (hi : i < k) :
      (4:ℝ)^(k-i) = 4^(k-(i+1))*4 := by
    rw [← pow_succ,show k-(i+1)+1 = k-i by omega]
  have hR (i : ℕ) (hi : i < k) : R i = R (i+1) + B (i+1) := by
    dsimp only [R,B]
    rw [he i hi,priceTail_step hi]
    ring
  have hB (i : ℕ) (hi : i < k) : B (i+1) ≤ B i / 4 + a i * R i := by
    dsimp only [B,R]
    rw [he i hi,priceTail_step hi]
    exact (mul_le_mul_of_nonneg_left (hstep i hi)
      (show (0:ℝ) ≤ 4^(k-(i+1)) by positivity)).trans_eq (by ring)
  have H := (price_quarter_sum k R B a (by simp [B,h0])
    (show 0 ≤ R 0 from mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _)
      (priceTail_nonneg hp ht 0 (Nat.zero_le k)))
    (fun i _ => mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _) (hp i)) ha hs hR hB).2
  intro i hi
  rw [mul_add]
  have h := H i hi
  have htop : R k = t := by simp [R,priceTail_top]
  rw [htop] at h
  exact h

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

/-- A bound valid at all retained scales for the two actually solved
trajectories. The input t measures the interaction difference at the
finest scale in units of dleaf. -/
theorem price_quarter_run (H : Service V U W J q h D C R₀ P N₀ delay)
    {f r : ℝ → ℝ} (ha : A.Bon J q h D delay)
    (hy : (priceBranch A f r).Bon J q h D delay)
    {b b' : Bet k} {z : ℝ} (hb : Branch.Solved P A z b)
    (hb' : Branch.Solved P (priceBranch A f r) z b')
    {t : ℝ} (ht : 0 ≤ t)
    (htop : Cost (A.T.a k) h (dleaf R.L (hat R.L x k) * t)
        (A.chargeLevel P b k - (priceBranch A f r).chargeLevel P b' k)) :
    let p := fun i => |(b.read i).re - (b'.read i).re| / strip (hat R.L x i)
    let u := priceTail k p t
    (∀ i ≤ k, Cost (A.T.a i) h (dleaf R.L (hat R.L x i) * u i)
      (A.chargeLevel P b i - (priceBranch A f r).chargeLevel P b' i) ∧
      4^(k-i) * (u i + p i) ≤ 3/2 * t) ∧
    (∀ i < k, 4^(k-(i+1)) *
      |((b.read (i+1)).re - (b'.read (i+1)).re) - ((b.read i).re - (b'.read i).re)| ≤
      150 * t * D (hat R.L x i)) := by
  intro p u
  let Y := priceBranch A f r
  let X := hat R.L x
  let s (i : ℕ) := strip (X i)
  let d (i : ℕ) := (b.read i).re - (b'.read i).re
  let a (i : ℕ) := 100 * (D (X i) / s (i+1))
  have spos (i : ℕ) : 0 < s i := strip_pos (ha.clocks i).grade
  have hp (i : ℕ) : 0 ≤ p i := div_nonneg (abs_nonneg _) (spos i).le
  have hdp (i : ℕ) : |d i| = s i * p i := by
    rw [mul_comm]
    exact (div_mul_cancel₀ (|d i|) (spos i).ne').symm
  have hu (i : ℕ) (hi : i ≤ k) : 0 ≤ u i := priceTail_nonneg hp ht i hi
  have h0 : p 0 = 0 := by
    dsimp only [p]
    rw [Branch.Bon.anchor hb,Branch.Bon.anchor hb',sub_self,abs_zero,zero_div]
  have hstep (i : ℕ) (hi : i < k)
      (hv : Cost (A.T.a (i+1)) h (dleaf R.L (X (i+1)) * u (i+1))
        (A.chargeLevel P b (i+1) - Y.chargeLevel P b' (i+1))) :
      Cost (A.T.a i) h (dleaf R.L (X i) * u i) (A.chargeLevel P b i - Y.chargeLevel P b' i) ∧
      |d (i+1) - d i| ≤ 100 * D (X i) * (u (i+1) + p (i+1)) := by
    have hl := (ha.certified H i hi).stars (u (i+1)) (p (i+1)) (b.read (i+1)).re
      (b'.read (i+1)).re (A.chargeLevel P b (i+1)) (Y.chargeLevel P b' (i+1))
      (by
        rintro v (rfl|e)
        · exact ⟨hat_step i ▸ (ha.beta_ok H hb.toRealQ _ hi).1,
            hat_step i ▸ ha.charged H hb.toRealQ _ hi⟩
        rw [Set.mem_singleton_iff] at e
        subst v
        exact ⟨hat_step i ▸ (hy.beta_ok H hb'.toRealQ _ hi).1,
          hat_step i ▸ hy.charged H hb'.toRealQ _ hi⟩)
      (hu _ hi) (hp _) (by rw [← hat_step]; exact hv) (by rw [← hat_step]; exact (hdp (i+1)).le)
    constructor
    · have he : u i = (u (i+1) + p (i+1))/4 := priceTail_step hi
      rw [he,ha.corr_successor H hb.toRealQ i hi,hy.corr_successor H hb'.toRealQ i hi]
      exact hl.1
    · have he := ha.paysStep H hb i hi
      have he' := hy.paysStep H hb' i hi
      change (b.read (i+1)).re + A.last.move i -
        (A.op P i).posted (b.read (i+1)).re (A.chargeLevel P b (i+1)) = (b.read i).re at he
      change (b'.read (i+1)).re + A.last.move i -
        (A.op P i).posted (b'.read (i+1)).re (Y.chargeLevel P b' (i+1)) = (b'.read i).re at he'
      have hd : d (i+1) - d i =
          (A.op P i).posted (b.read (i+1)).re (A.chargeLevel P b (i+1)) -
          (A.op P i).posted (b'.read (i+1)).re (Y.chargeLevel P b' (i+1)) := by
        dsimp only [d]
        rw [← he,← he']
        ring
      rw [hd]
      exact hl.2
  have hcost (i : ℕ) (hi : i ≤ k) :
      Cost (A.T.a i) h (dleaf R.L (X i) * u i) (A.chargeLevel P b i - Y.chargeLevel P b' i) := by
    refine Nat.decreasingInduction (motive:=fun j _ =>
      Cost (A.T.a j) h (dleaf R.L (X j) * u j)
        (A.chargeLevel P b j - Y.chargeLevel P b' j))
      (fun j hj ih => (hstep j hj ih).1) ?_ hi
    have hu' : u k = t := priceTail_top k p t
    rw [hu']
    exact htop
  have hsum : ∑ i ∈ range k, a i ≤ 1/4 := by
    dsimp only [a]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (prices_sum ha.prices k)
      (show (0:ℝ) ≤ 100 by norm_num)).trans (by norm_num)
  have hnon (i : ℕ) (_ : i < k) : 0 ≤ a i :=
    mul_nonneg (by norm_num) (div_nonneg (ha.clocks i).bank (spos _).le)
  have hscalar (i : ℕ) (hi : i < k) :
      p (i+1) ≤ p i + a i * (u (i+1) + p (i+1)) := by
    have dm := (hstep i hi (hcost _ hi)).2
    have sm : s i ≤ s (i+1) := (ha.clocks i).increase _ (hat_mono (Nat.le_succ i))
    have hd : s (i+1) * a i = 100 * D (X i) := by
      unfold a
      rw [mul_left_comm,mul_comm (s (i+1)),div_mul_cancel₀ _ (spos _).ne']
    apply le_of_mul_le_mul_left _ (spos (i+1))
    rw [mul_add,← mul_assoc,hd,← hdp]
    have htri := abs_add_le (d (i+1) - d i) (d i)
    rw [sub_add_cancel,hdp i] at htri
    linarith only [dm,htri,mul_le_mul_of_nonneg_right sm (hp i)]
  have hq := price_quarter_scale k p a hp ht h0 hnon hsum hscalar
  refine ⟨fun i hi => ⟨hcost i hi,hq i hi⟩,fun i hi => ?_⟩
  have hleft := mul_le_mul_of_nonneg_left (hstep i hi (hcost _ hi)).2
    (show (0:ℝ) ≤ 4^(k-(i+1)) by positivity)
  have hright := mul_le_mul_of_nonneg_left (hq (i+1) hi)
    (mul_nonneg (show (0:ℝ) ≤ 100 by norm_num) (ha.clocks i).bank)
  change 4^(k-(i+1)) * |d (i+1) - d i| ≤ 150 * t * D (X i)
  change 100 * D (X i) * (4^(k-(i+1)) * (u (i+1) + p (i+1))) ≤
    100 * D (X i) * (3/2 * t) at hright
  exact hleft.trans ((le_of_eq (mul_left_comm _ _ _)).trans (hright.trans_eq (by ring)))

/-- Both charges have their original budget at the top. This gives a
uniform constant without invoking a further smallness hypothesis. -/
theorem price_quarter_native (H : Service V U W J q h D C R₀ P N₀ delay)
    {f r : ℝ → ℝ} (ha : A.Bon J q h D delay)
    (hy : (priceBranch A f r).Bon J q h D delay)
    {b b' : Bet k} {z : ℝ} (hb : Branch.Solved P A z b)
    (hb' : Branch.Solved P (priceBranch A f r) z b') :
    (∀ i ≤ k, Cost (A.T.a i) h
          (dleaf R.L (hat R.L x i) * ((3/1000) / 4^(k-i)))
          (A.chargeLevel P b i - (priceBranch A f r).chargeLevel P b' i) ∧
        |(b.read i).re - (b'.read i).re| ≤ strip (hat R.L x i) * ((3/1000) / 4^(k-i))) ∧
    (∀ i < k, 4^(k-(i+1)) * |((b.read (i+1)).re - (b'.read (i+1)).re) -
         ((b.read i).re - (b'.read i).re)| ≤ 3/10 * D (hat R.L x i)) := by
  let Y := priceBranch A f r
  let p := fun i => |(b.read i).re - (b'.read i).re| / strip (hat R.L x i)
  have hs (i : ℕ) := strip_pos (ha.clocks i).grade
  have hp (i : ℕ) : 0 ≤ p i := div_nonneg (abs_nonneg _) (hs i).le
  have ht : Cost (A.T.a k) h (dleaf R.L (hat R.L x k) * (1/500))
      (A.chargeLevel P b k - Y.chargeLevel P b' k) :=
    ((ha.charged H hb.toRealQ k le_rfl).toCost.sub
      (hy.charged H hb'.toRealQ k le_rfl).toCost).mono (by apply le_of_eq; ring)
  obtain ⟨hcost,hstep⟩ := price_quarter_run H ha hy hb hb' (by norm_num : 0 ≤ (1/500:ℝ)) ht
  constructor
  · intro i hi
    obtain ⟨hc,hq⟩ := hcost i hi
    have hle : priceTail k p (1/500) i + p i ≤ (3/1000)/4^(k-i) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact hq.trans_eq (by norm_num)
    have hu := priceTail_nonneg hp (by norm_num : 0 ≤ (1/500:ℝ)) i hi
    refine ⟨hc.mono (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (hp i)).trans hle)
        (ha.clocks i).leaf.le),?_⟩
    rw [mul_comm,← div_le_iff₀ (hs i)]
    exact (le_add_of_nonneg_left hu).trans hle
  · intro i hi
    exact (hstep i hi).trans_eq (by ring)

/-- The actual launch of the sharp law is Branch.unchanged. The cost
of its zero initial arrays can be removed completely. -/
theorem price_quarter_sharp_top (H : Service V U W J q h D C R₀ P N₀ delay)
    {f r : ℝ → ℝ} (hz : ∀ z, A.start z = 0)
    (hy : (priceBranch A f r).Bon J q h D delay)
    (b : Bet k) {b' : Bet k} {z : ℝ} (hb' : Branch.Solved P (priceBranch A f r) z b') :
    Cost (A.T.a k) h (dleaf R.L (hat R.L x k) * (1/1000))
      (A.chargeLevel P b k - (priceBranch A f r).chargeLevel P b' k) := by
  have h0 : A.ChargedAt h k (A.chargeLevel P b k) 0 := by
    unfold Branch.chargeLevel
    rw [A.corr_top P b,hz]
    exact Charged.zero
  exact (h0.toCost.sub (hy.charged H hb'.toRealQ k le_rfl).toCost).mono (by
    apply le_of_eq
    ring)

end Paper.Occupied
