import Su2Exchange.FixedLinks

/-! Real extension on the fixed tree gauge, also defined when the fiber has zero mass under the measure. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

def gap (i : Slot (n*3)) (l : Remaining n) :=
  Network.length i.1 l.val.val.1

def atomDistance (s m : ℝ) (i : Slot (n*3)) (y z : Remaining n → SU2) :=
  logCost s m * ∑ l, Real.exp (-(4*s) * (gap i l : ℝ)) *
    ‖adMatrix (y l) - adMatrix (z l)‖

omit [NeZero n] in
theorem atom_diagonal (s m : ℝ) (i : Slot (n*3)) (y : Remaining n → SU2) :
    atomDistance s m i y y = 0 := by simp [atomDistance]

omit [NeZero n] in
theorem atom_symmetric (s m : ℝ) (i : Slot (n*3)) (y z : Remaining n → SU2) :
    atomDistance s m i y z = atomDistance s m i z y := by
  unfold atomDistance
  simp only [norm_sub_rev (adMatrix (y _)) (adMatrix (z _))]

omit [NeZero n] in
theorem atom_triangle (s m : ℝ) (i : Slot (n*3)) (y z w : Remaining n → SU2) :
    atomDistance s m i y w ≤ atomDistance s m i y z + atomDistance s m i z w := by
  unfold atomDistance
  rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (logCost_pos _ _).le
  refine sum_le_sum fun l _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le

omit [NeZero n] in
theorem atom_continuous (s m : ℝ) (i : Slot (n*3)) (z : Remaining n → SU2) :
    Continuous (fun y => atomDistance s m i y z) := by
  have ha : Continuous adMatrix := by
    apply continuous_matrix
    intro k r
    exact Complex.continuous_ofReal.comp (ActualU1SourceWellDefinedU01.adjColor_continuous k r)
  exact continuous_const.mul (continuous_finset_sum _ (fun l _ =>
    continuous_const.mul (((ha.comp (continuous_apply l)).sub continuous_const).norm)))

def Extension (β m : ℝ) (V : Config n) (s : ℝ)
    (f : Slot (n*3) → (Remaining n → SU2) → ℝ) : Prop :=
  ∀ i, Continuous (f i) ∧
    (∀ y, gaugeDensity β (slice V y) ≠ 0 → f i y = atom m (slice V y) i) ∧
    ∀ y z, |f i y - f i z| ≤ atomDistance s m i y z

theorem extend_log (hm : 0 ≤ m) (hm' : m ≤ 1) (hd : Room d 1) (V : Config n) (β : ℝ) :
    ∃ f, Extension β m V d.rate f := by
  let p := fun y => gaugeDensity β (slice V y) ≠ 0
  by_cases h : Nonempty (Subtype p)
  · have hx (i : Slot (n*3)) := real_extension (p:=p)
      (atom_diagonal d.rate m i) (atom_symmetric d.rate m i) (atom_triangle d.rate m i)
      (fun y => atom m (slice V y) i)
      (fun _ _ hy hz => (le_abs_self _).trans (slice_local hy hz hm hm' hd i))
    choose f hf hg using hx
    refine ⟨f,fun i => ⟨continuous_iff_continuousAt.mpr ?_,hf i,hg i⟩⟩
    intro y
    have ht := (atom_continuous d.rate m i y).tendsto y
    rw [atom_diagonal] at ht
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun z => by rw [Real.norm_eq_abs]; exact hg i z y) ht)
  refine ⟨fun _ _ => 0,fun i => ⟨continuous_const,fun y hy => (h ⟨⟨y,hy⟩⟩).elim,?_⟩⟩
  intro y z
  rw [sub_self,abs_zero]
  exact mul_nonneg (logCost_pos _ _).le (sum_nonneg fun _ _ => by positivity)

end XuGap.Su2Construction.Exchange
end

/-! Finite concentric shells about each spin and color slot, keeping every terminal shell on every torus. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}

def depth (n : ℕ) := (univ : Finset (Slot (n*3))).sup
  (fun i => (univ : Finset (Remaining n)).sup (gap i)) + 1

abbrev Index (n : ℕ) := Slot (n*3) × Fin (depth n)

def inside (i : Slot (n*3)) (k : ℕ) (z y : Remaining n → SU2) (l : Remaining n) :=
  if gap i l < k then y l else z l

def layerLog (f : Slot (n*3) → (Remaining n → SU2) → ℝ)
    (z : Remaining n → SU2) (i : Slot (n*3)) (k : ℕ) (y : Remaining n → SU2) :=
  f i (inside i (k+1) z y) - f i (inside i k z y)

def factor (f : Slot (n*3) → (Remaining n → SU2) → ℝ)
    (z : Remaining n → SU2) (e : Index n) (y : Remaining n → SU2) :=
  Real.exp (layerLog f z e.1 e.2.val y)

def support (e : Index n) := univ.filter fun l => gap e.1 l ≤ e.2.val

omit [NeZero n] in
theorem reaches (i : Slot (n*3)) (l : Remaining n) : gap i l < depth n :=
  Nat.lt_succ_of_le ((le_sup (f:=gap i) (mem_univ l)).trans
    (le_sup (f:=fun i => univ.sup (gap (n:=n) i)) (mem_univ i)))

omit [NeZero n] in
theorem shells (f : Slot (n*3) → (Remaining n → SU2) → ℝ)
    (z y : Remaining n → SU2) (i : Slot (n*3)) :
    ∑ k : Fin (depth n), layerLog f z i k.val y = f i y - f i z := by
  have he : inside i (depth n) z y = y := by funext l; simp [inside,reaches i l]
  have hz : inside i 0 z y = z := by funext l; simp [inside]
  rw [Fin.sum_univ_eq_sum_range (fun k => layerLog f z i k y)]
  unfold layerLog
  rw [sum_range_sub (fun k => f i (inside i k z y)),he,hz]

omit [NeZero n] in
theorem independent_of_exterior (f : Slot (n*3) → (Remaining n → SU2) → ℝ)
    (z : Remaining n → SU2) : Supported support (factor f z) := by
  intro e w w' h
  have he (k : ℕ) (hk : k ≤ e.2.val + 1) : inside e.1 k z w = inside e.1 k z w' := by
    funext l
    unfold inside
    split
    · exact h l (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    rfl
  rw [factor,factor,layerLog,layerLog,he _ le_rfl,he _ (Nat.le_succ _)]

omit [NeZero n] in
theorem inside_continuous (z : Remaining n → SU2) (i : Slot (n*3)) (k : ℕ) :
    Continuous (inside i k z) := by
  apply continuous_pi
  intro l
  by_cases h : gap i l < k
  · simpa only [inside,if_pos h] using
      (continuous_apply l : Continuous (fun y : Remaining n → SU2 => y l))
  simp only [inside,if_neg h]
  exact continuous_const

theorem continuous_factor (h : Extension β m V s f) (z : Remaining n → SU2) (e : Index n) :
    Continuous (factor f z e) :=
  Real.continuous_exp.comp (((h e.1).1.comp (inside_continuous z _ _)).sub
    ((h e.1).1.comp (inside_continuous z _ _)))

end XuGap.Su2Construction.Exchange
end

/-! Pointwise identity for the entire gauge and lifted Pfaffian weight, including every zero and the fixed Gaussian divisor. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}

omit [NeZero n] in
theorem layer_product (f : Slot (n*3) → (Remaining n → SU2) → ℝ) (z y : Remaining n → SU2) :
    Real.exp (∑ i, f i z) * ∏ e : Index n, factor f z e y = Real.exp (∑ i, f i y) := by
  simp only [factor,← Real.exp_sum,← Real.exp_add]
  rw [Fintype.sum_prod_type (fun e : Index n => layerLog f z e.1 e.2.val y)]
  change Real.exp ((∑ i, f i z) + ∑ i, ∑ k : Fin (depth n), layerLog f z i k.val y) = _
  simp_rw [shells]
  rw [sum_sub_distrib,add_sub_cancel]

theorem all_fields (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (h : Extension β m V s f)
    (z y : Remaining n → SU2) :
    sliceWeight β m V y = gaugeDensity β (slice V y) * ((3:ℝ)⁻¹^(6*n^4) *
      (Real.exp (∑ i, f i z) * ∏ r : Index n, factor f z r y)) := by
  rw [sliceWeight,density,layer_product]
  by_cases hg : gaugeDensity β (slice V y) = 0
  · simp [hg]
  have hx : ∑ i, f i y = Real.log (Scalar.pf (Fine.lifted (slice V y) m)).re :=
    (sum_congr rfl fun i _ => (h i).2.1 y hg).trans (log_pf e (active hg) hm hm')
  rw [hx,Real.exp_log (Scalar.positive e (active hg) hm).1]

theorem ring_oscillation (h : Extension β m V s f) (z y : Remaining n → SU2)
    (i : Slot (n*3)) (k : ℕ) :
    |layerLog f z i k y| ≤ logCost s m *
      ∑ l with gap i l = k, Real.exp (-(4*s) * (gap i l : ℝ)) * ‖adMatrix (y l) - adMatrix (z l)‖ := by
  apply ((h i).2.2 (inside i (k+1) z y) (inside i k z y)).trans_eq
  rw [atomDistance,sum_filter]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy (gap i l) k with hl|hl|hl
  · simp [inside,if_pos hl,if_pos (hl.trans (Nat.lt_succ_self _)),hl.ne]
  · simp [inside,hl]
  simp [inside,if_neg (not_lt.mpr (Nat.succ_le_iff.mpr hl)),if_neg (not_lt.mpr hl.le),hl.ne']

end XuGap.Su2Construction.Exchange
end

/-! Uniform exponential shell bound at every point of the product and a refined bound for small inputs. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}

theorem remaining_sum (x : Site (n*3)) {u : ℝ} (hu : 0 < u) :
    (∑ l : Remaining n, Real.exp (-u * (Network.length x l.val.val.1 : ℝ))) ≤
      4 * siteCost u := by
  let a := fun e : Link (n*3) => Real.exp (-u * (Network.length x e.1 : ℝ))
  have h : ∑ e : Remaining n, a e.val.val ≤ ∑ e : Link (n*3), a e := by
    rw [← (linkOrder n).sum_comp a,Fintype.sum_sum_type]
    simp only [free_order,solved_order]
    apply le_trans _ (le_add_of_nonneg_right (sum_nonneg fun _ _ => (Real.exp_pos _).le))
    rw [← Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ forest n)]
    apply le_trans _ (le_add_of_nonneg_left (sum_nonneg fun _ _ => (Real.exp_pos _).le))
    apply le_of_eq
    refine sum_congr ?_ fun _ _ => rfl
    ext l
    simp
  apply h.trans
  unfold a
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  exact mul_le_mul_of_nonneg_left (sites_sum x hu) (by norm_num)

def shellCost (s : ℝ) := logCost s 0 * (4 * siteCost (2*s))

theorem shellCost_pos (s : ℝ) (hs : 0 < s) : 0 < shellCost s := by
  have ha := fee_pos (show 0 < 2*s by positivity)
  unfold shellCost siteCost
  exact mul_pos (logCost_pos _ _) (by positivity)

theorem layer_bound (h : Extension β m V s f) (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (e : Index n) (z y : Remaining n → SU2)
    (hy : ∀ l, gap e.1 l = e.2.val → ‖adMatrix (y l) - adMatrix (z l)‖ ≤ r) :
    |layerLog f z e.1 e.2.val y| ≤
      shellCost s * r * Real.exp (-(2*s) * e.2.val) := by
  apply (ring_oscillation h z y e.1 e.2.val).trans
  rw [shellCost,mul_assoc,mul_assoc]
  apply mul_le_mul (logCost_mono s hm hm') _ (sum_nonneg fun _ _ => by positivity)
    (logCost_pos _ _).le
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (remaining_sum e.1.1 (show 0 < 2*s by positivity)) hr)
    (Real.exp_pos _).le)
  rw [sum_mul,sum_mul]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=univ.filter (fun l => gap e.1 l = e.2.val))
    (fun _ => by positivity))
  refine sum_le_sum fun l hl => ?_
  have he := (mem_filter.mp hl).2
  apply (mul_le_mul_of_nonneg_left (hy l he) (Real.exp_pos _).le).trans_eq
  rw [mul_right_comm _ r,← Real.exp_add,← he]
  unfold gap
  ring_nf

theorem layer_global (h : Extension β m V s f) (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (e : Index n) (z y : Remaining n → SU2) :
    |layerLog f z e.1 e.2.val y| ≤
      shellCost s * 2 * Real.exp (-(2*s) * e.2.val) :=
  layer_bound h hs hm hm' (by norm_num) e z y fun l _ =>
    (norm_sub_le _ _).trans (by rw [color_unit,color_unit]; norm_num)

end XuGap.Su2Construction.Exchange
end
