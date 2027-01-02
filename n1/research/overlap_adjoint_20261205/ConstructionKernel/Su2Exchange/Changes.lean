import Su2Exchange.Relate

/-! Two weighted spatial rows pay for the distance between their anchors on the fine torus. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

variable [NeZero n]
open Network

def separation (x y : Site (n*3)) : ℝ := Network.length x y

theorem separation_zero (x : Site (n*3)) : separation (n:=n) x x = 0 := by
  simp [separation]

omit [NeZero n] in
theorem separation_flip (x y : Site (n*3)) :
    separation (n:=n) x y = separation (n:=n) y x := by
  unfold separation
  rw [Network.flip]

theorem separation_triangle (x y z : Site (n*3)) :
    separation (n:=n) x z ≤ separation (n:=n) x y + separation (n:=n) y z := by
  unfold separation
  exact_mod_cast Network.triangle x y z

theorem free_shell {s : ℝ} (hs : 0 < s) (i : Slot n) :
    (∑ e : Free n, Real.exp (-s * linkDistance i e.val)) ≤ 4 * siteCost s := by
  let f := fun e : Link (n*3) => Real.exp (-s * linkDistance i e)
  have h : ∑ e : Free n, f e.val ≤ ∑ e : Link (n*3), f e := by
    rw [← (linkOrder n).sum_comp f,Fintype.sum_sum_type]
    simp only [free_order,solved_order]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  apply h.trans
  unfold f linkDistance
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  exact mul_le_mul_of_nonneg_left (sites_sum (Network.root i) hs) (by norm_num)

variable {p : I → Site (n*3)} {s : ℝ}

def chargeRow (p : I → Site (n*3)) (s : ℝ) (i : Slot n) (d : I → ℝ) :=
  ∑ k, d k * Real.exp (s * separation (n:=n) (Network.root i) (p k))

omit [DecidableEq I] in
theorem spatial_pair (p : I → Site (n*3)) (hs : 0 ≤ s)
    (i k : Slot n) {d c : I → ℝ} (hd : ∀ j, 0 ≤ d j) (hc : ∀ j, 0 ≤ c j) :
    (∑ j, ∑ l, d j * c l * Real.exp (-s * separation (n:=n) (p j) (p l))) ≤
      chargeRow p s i d * chargeRow p s k c * Real.exp (-s * distance i k) := by
  unfold chargeRow
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro l _
  have ht : distance i k ≤ separation (n:=n) (Network.root i) (p j) +
      separation (n:=n) (p j) (p l) + separation (n:=n) (Network.root k) (p l) := by
    change separation (n:=n) (Network.root i) (Network.root k) ≤ _
    rw [separation_flip (n:=n) (Network.root k) (p l)]
    exact (separation_triangle (n:=n) _ (p l) _).trans
      (add_le_add (separation_triangle (n:=n) _ (p j) _) le_rfl)
  rw [mul_mul_mul_comm (d j),mul_assoc (d j * c l),← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left ht hs])) (mul_nonneg (hd j) (hc l))

end XuGap.Su2Construction.Exchange
end

/-! A weighted bound on the coordinate change suffices to control the full Schur site influence. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

open Network
variable [NeZero n] {p : I → Site (n*3)} {s a g m K : ℝ} {D : Free n → I → ℝ}

def Budget (p : I → Site (n*3)) (s K : ℝ) (D : Free n → I → ℝ) : Prop :=
  (∀ e l, 0 ≤ D e l) ∧
  ∀ e, ∑ l, D e l * Real.exp (s * separation (n:=n) e.val.1 (p l)) ≤ K

def propagate (a : ℝ) (D : Free n → I → ℝ) (i : Slot n) (l : I) :=
  ∑ e, Real.exp (-a * linkDistance i e.val) * D e l

omit [NeZero n] [DecidableEq I] in
theorem propagate_pos (hD : Budget p s K D) (a : ℝ) (i : Slot n) (l : I) :
    0 ≤ propagate a D i l :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hD.1 _ _)

omit [DecidableEq I] in
theorem propagate_row (hD : Budget p s K D) (hs : 0 ≤ s) (ha : s < a) (hk : 0 ≤ K) (i : Slot n) :
    chargeRow p s i (propagate a D i) ≤ 4 * siteCost (a-s) * K := by
  unfold chargeRow propagate
  simp_rw [sum_mul]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (free_shell (sub_pos.mpr ha) i) hk)
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  apply le_trans _ (mul_le_mul_of_nonneg_left (hD.2 e) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [mul_comm _ (D e l),mul_assoc,mul_left_comm _ (D e l),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (hD.1 _ _)
  apply Real.exp_le_exp.mpr
  have ht : separation (n:=n) (Network.root i) (p l) ≤
      linkDistance i e.val + separation (n:=n) e.val.1 (p l) :=
    separation_triangle (n:=n) _ _ _
  linarith [mul_le_mul_of_nonneg_left ht hs]

def entryCost (a s m K : ℝ) :=
  2 * fiberCost a m * (4 * siteCost (a-s) * K)

def influence (a m g : ℝ) (D : Free n → I → ℝ) (i j : Slot n) (l : I) :=
  2 * (fiberCost a m * Real.exp (-a * distance i j)) * g * propagate a D i l

omit [NeZero n] [DecidableEq I] in
theorem influence_pos (hD : Budget p s K D) (hg : 0 ≤ g) (a m : ℝ) (i j : Slot n) (l : I) :
    0 ≤ influence a m g D i j l :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (fiberCost_nonneg _ _) (Real.exp_pos _).le)) hg) (propagate_pos hD _ _ _)

omit [DecidableEq I] in
theorem influence_row (hD : Budget p s K D) (hg : 0 ≤ g)
    (hs : 0 ≤ s) (ha : s < a) (hk : 0 ≤ K) (i j : Slot n) :
    chargeRow p s i (influence a m g D i j) ≤
      entryCost a s m K * g * Real.exp (-a * distance i j) := by
  unfold chargeRow influence
  simp only [mul_assoc,← mul_sum]
  have h := mul_le_mul_of_nonneg_left (propagate_row hD hs ha hk i)
    (show 0 ≤ 2 * (fiberCost a m * Real.exp (-a * distance i j)) * g from
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (fiberCost_nonneg _ _) (Real.exp_pos _).le)) hg)
  unfold entryCost
  unfold chargeRow at h
  convert h using 1 <;> ring

end XuGap.Su2Construction.Exchange
end

/-! Build the observables and their oscillation estimates from the actual lifted response. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

open Network
variable [NeZero n] {p : I → Site (n*3)} {s a g m K : ℝ} {D : Free n → I → ℝ}

variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ}
    {β M : ℝ} {V : Config n} {d : Window}

/-- Only the fundamental link map is tested here. The inverse is never
evaluated at a hybrid field. -/
def Changes (P : (I → Y) → Remaining n → SU2) (u : Y → ℝ) (g : ℝ)
    (D : Free n → I → ℝ) : Prop :=
  ∀ w v : I → Y, ∀ l : I, (∀ k, k ≠ l → w k = v k) → ∀ e : Free n,
    ‖adMatrix (attach (P w) e) - adMatrix (attach (P v) e)‖ ≤
      g * D e l * (u (w l) + u (v l))

omit [Fintype I] [NeZero n] in
theorem hybrid_change (h : Changes P u g D)
    (z : Pair I Y) (l : I) (a : Mask I) (e : Free n) :
    ‖adMatrix (attach (P (select z a)) e) - adMatrix (attach (P (select z (toggle {l} a))) e)‖ ≤
      g * D e l * variation u z l := by
  have hi : ∀ k, k ≠ l → select z a k = select z (toggle {l} a) k :=
    fun k hk => by simp [select,toggle,hk]
  apply (h _ _ l hi e).trans_eq
  cases ha : a l <;> simp [select,toggle,variation,ha,add_comm]

omit [Fintype I] [NeZero n] in
theorem hybrid_sum (h : Changes P u g D)
    (z : Pair I Y) (l : I) (w : Mask I) (a : ℝ) (i : Slot n) :
    (∑ e, chord a i (attach (P (select z w))) (attach (P (select z (toggle {l} w)))) e) ≤
      g * propagate a D i l * variation u z l := by
  unfold propagate
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro e _
  rw [chord]
  exact (mul_le_mul_of_nonneg_left (hybrid_change h z l w e) (Real.exp_pos _).le).trans_eq
    (by ring)

omit [Fintype I] in
theorem hybrid_reading (he : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (hp : 0 < partition β m V) (h : Changes P u g D) (i j : Slot n) :
    ∃ f : (Remaining n → SU2) → ℂ, Represents β m V (fun A => A i j) f ∧
      ∀ z l w, ‖observe (fun v => f (P v)) z w -
        observe (fun v => f (P v)) z (toggle {l} w)‖ ≤
          influence d.rate m g D i j l * variation u z l := by
  obtain ⟨f,hf,hf',hf''⟩ := any_hybrid he hm hM hd hp i j
  refine ⟨fun y => f (attach y),⟨hf.comp (attach_continuous n),fun y hy => hf' (attach y) hy⟩,?_⟩
  intro z l w
  apply (hf'' (attach (P (select z w))) (attach (P (select z (toggle {l} w))))).trans
  unfold displacement influence
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (hybrid_sum h z l w d.rate i)
    (mul_nonneg (by norm_num) (mul_nonneg (fiberCost_nonneg _ _) (Real.exp_pos _).le))).trans_eq
  ring

end XuGap.Su2Construction.Exchange
end
