import CurvatureRows

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open XuGap.ActualNativeTorusWeight (Site torusShift torusShift_onto torusShift_add torusShift_zero)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947

/-!
## Rectangular blocking before the final gauge and spin average
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

structure BlockRows (m n k : ℕ) (Q : Type*) where
  shift : Index
  Ep : Matrix (FullIndex m) (FullIndex n) ℂ
  Eh : Matrix (FullIndex m) (FullIndex n) ℂ
  Ψ : LoopSlot m → Q → ℂ
  output : FullIndex n → LoopSlot m → Q → LoopSlot n
  localize : ∀ i p q, p.long = false → Ψ p q ≠ 0 → (output i p q).long = false
  restore : FullIndex n → FullIndex n → FullIndex m → FullIndex m →
    OrderedRow m k → (Fin k → Q) → List (ColorEntry n)

variable (d : BlockRows m n k Q)

def BlockRows.move (i j : FullIndex n) (x y : FullIndex m) (t : OrderedRow m k)
    (q : Fin k → Q) : OrderedRow n k where
  coeff := star (d.Ep x i) * t.periodic * (∏ r, d.Ψ (t.mark r) (q r)) * d.Eh y j
  transport := d.restore i j x y t q
  mark r := d.output i (t.mark r) (q r)

def BlockRows.transfer (T : FullIndex m → FullIndex m → Λ → OrderedRow m k)
    (i j : FullIndex n) (z : (FullIndex m × FullIndex m) × Λ × (Fin k → Q)) :=
  d.move i j z.1.1 z.1.2 (T z.1.1 z.1.2 z.2.1) z.2.2

def BlockRows.disp (L : ℕ) (x : Site m) (u : Site n) :=
  (boxDist u (blockParent L n d.shift x) : ℝ)

def BlockRows.endCost (L : ℕ) (a : ℝ) (E : Matrix (FullIndex m) (FullIndex n) ℂ)
    (x : FullIndex m) (u : FullIndex n) :=
  ‖E x u‖ * rootedWeight a (3*d.disp L x.1 u.1)

def BlockRows.slotCost (L : ℕ) (a : ℝ) (u : FullIndex n) (t : LoopSlot m) (q : Q) :=
  ‖d.Ψ t q‖ * rootedWeight a (d.disp L t.site (d.output u t q).site)

omit [NeZero m] [Fintype Q] in
theorem BlockRows.disp_nonneg (L : ℕ) (x : Site m) (u : Site n) : 0 ≤ d.disp L x u := by
  unfold disp
  positivity

omit [Fintype Q] in
theorem BlockRows.slot_nonneg (L : ℕ) (a : ℝ) (u : FullIndex n) (t : LoopSlot m) (q : Q) :
    0 ≤ d.slotCost L a u t q :=
  mul_nonneg (norm_nonneg _) (rootedWeight_nonneg _ _ (d.disp_nonneg _ _ _))

omit [NeZero m] [Fintype Q] in
theorem BlockRows.end_nonneg (L : ℕ) (a : ℝ) (E : Matrix (FullIndex m) (FullIndex n) ℂ)
    (x : FullIndex m) (u : FullIndex n) : 0 ≤ d.endCost L a E x u :=
  mul_nonneg (norm_nonneg _) (rootedWeight_nonneg _ _ (mul_nonneg (by norm_num) (d.disp_nonneg _ _ _)))
end

/-!
## From the actual parent displacement to an ordered elementary curl product
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

theorem history_factor {z : ℝ} (a0 : 0 ≤ a) (b : 0 ≤ z) :
    1 ≤ rootedWeight a z := by
  unfold rootedWeight
  exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))

omit [NeZero m] [Fintype Q] in
theorem BlockRows.end_ge (L : ℕ) (a0 : 0 ≤ a)
    (E : Matrix (FullIndex m) (FullIndex n) ℂ) (x : FullIndex m) (u : FullIndex n) :
    ‖E x u‖ ≤ d.endCost L a E x u :=
  le_mul_of_one_le_right (norm_nonneg _)
    (history_factor a0 (mul_nonneg (by norm_num) (d.disp_nonneg _ _ _)))

omit [Fintype Q] in
theorem BlockRows.ordinary_weight (l : 0 < L) (h : m = L*n) (v : k ≤ 2) (a0 : 0 ≤ a)
    (p : ∀ r, (t.mark r).long = false)
    (s : ∀ r, d.Ψ (t.mark r) (q r) ≠ 0) (i j : FullIndex n) (x y : FullIndex m) :
    rootedWeight a (chainRadius i.1 j.1 (d.move i j x y t q).mark) ≤
      rootedWeight a 3 * rootedWeight a (chainRadius x.1 y.1 t.mark) *
      rootedWeight a (3*d.disp L x.1 i.1) * rootedWeight a (3*d.disp L y.1 j.1) *
      ∏ r, rootedWeight a (d.disp L (t.mark r).site (d.output i (t.mark r) (q r)).site) := by
  have e (r) : ((d.move i j x y t q).mark r).long = false :=
    d.localize _ _ _ (p r) (s r)
  let u := fun r => d.disp L (t.mark r).site (d.output i (t.mark r) (q r)).site
  have f := d.disp_nonneg L x.1 i.1
  have g := d.disp_nonneg L y.1 j.1
  have b : ((k+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show k+1 ≤ 3 by omega)
  apply (inherited_weight_bound k L a (chainRadius x.1 y.1 t.mark)
    (d.disp L x.1 i.1) (d.disp L y.1 j.1) _ u v (by exact_mod_cast l)
    a0 (by positivity) f g (fun _ => d.disp_nonneg _ _ _) (by positivity)
    (chain_parent l h d.shift x.1 y.1 i.1 j.1 t.mark _ p e)).trans
  have wb := rootedWeight_mono a _ _ a0 (by positivity) b
  have wc := rootedWeight_mono a _ _ a0 (by positivity) (mul_le_mul_of_nonneg_right b f)
  have wd := rootedWeight_mono a _ (3*d.disp L y.1 j.1) a0 g (by linarith)
  have wu := Finset.prod_nonneg (s:=Finset.univ) (f:=fun r => rootedWeight a (u r))
    (fun _ _ => rootedWeight_nonneg _ _ (d.disp_nonneg _ _ _))
  have pos := rootedWeight_nonneg a (chainRadius x.1 y.1 t.mark) (by positivity)
  have e0 := rootedWeight_nonneg a 3 (by norm_num)
  have e1 := rootedWeight_nonneg a (3*d.disp L x.1 i.1) (by positivity)
  have e2 := rootedWeight_nonneg a (d.disp L y.1 j.1) g
  have e3 := rootedWeight_nonneg a (((k+1:ℕ):ℝ)*d.disp L x.1 i.1) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_right wb pos) wc e3 (mul_nonneg e0 pos)) wd e2
    (mul_nonneg (mul_nonneg e0 pos) e1)) wu
end

/-!
## Absolute cost for every coarse curl, counting even zero substitutions
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

omit [NeZero m] [NeZero n] [Fintype Q] in
theorem BlockRows.abs_coeff (i j : FullIndex n) (x y : FullIndex m)
    (t : OrderedRow m k) (q : Fin k → Q) :
    ‖(d.move i j x y t q).coeff‖ ≤
      ‖d.Ep x i‖ * ‖t.coeff‖ * (∏ r, ‖d.Ψ (t.mark r) (q r)‖) * ‖d.Eh y j‖ := by
  simp only [move,norm_mul,norm_prod,norm_star]
  have e := t.frozen
  gcongr

omit [Fintype Q] in
theorem BlockRows.curl_cost (l : 0 < L) (h : m = L*n) (v : k ≤ 2) (a0 : 0 ≤ a)
    (p : ∀ r, (t.mark r).long = false)
    (i j : FullIndex n) (x y : FullIndex m) (q : Fin k → Q) :
    (d.move i j x y t q).size a i j ≤
      d.endCost L a d.Ep x i * t.size a x y * d.endCost L a d.Eh y j *
        rootedWeight a 3 * ∏ r, d.slotCost L a i (t.mark r) (q r) := by
  have nc := d.abs_coeff i j x y t q
  unfold OrderedRow.size
  have hp := d.end_nonneg L a d.Ep x i
  have hh := d.end_nonneg L a d.Eh y j
  have ht := t.nonneg a x y
  have hw := rootedWeight_nonneg a 3 (by norm_num)
  have hu := Finset.prod_nonneg (s:=Finset.univ)
    (f:=fun r => d.slotCost L a i (t.mark r) (q r)) (fun _ _ => d.slot_nonneg _ _ _ _ _)
  by_cases r : ∀ r, d.Ψ (t.mark r) (q r) ≠ 0
  · apply (mul_le_mul nc (d.ordinary_weight l h v a0 p r i j x y)
      (rootedWeight_nonneg _ _ (by positivity)) (by positivity)).trans_eq
    unfold endCost slotCost
    rw [Finset.prod_mul_distrib]
    ring
  push_neg at r
  obtain ⟨u,e⟩ := r
  have z := Finset.prod_eq_zero (f:=fun r => d.Ψ (t.mark r) (q r)) (Finset.mem_univ u) e
  rw [show (d.move i j x y t q).coeff = 0 by simp [move,z],norm_zero,zero_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp ht) hh) hw) hu

theorem order_sum (ψ : Fin k → Q → ℝ) (c : 0 ≤ C) (e : ∀ r q, 0 ≤ ψ r q)
    (f : ∀ r, ∑ q, ψ r q ≤ C) :
    (∑ q : Fin k → Q, ∏ r, ψ r (q r)) ≤ C^k :=
  curl_slot_sum k ψ id C c e f
end

/-!
## Period windings use the unused radius of the input, without shrinking the decay rate
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

theorem chain_reserve (h : m = L*n) (l : 3 < L) (a0 : 0 ≤ a) (v : k ≤ 2)
    (w : ∃ r, (t.mark r).long = true)
    (x y : FullIndex m) (i j : FullIndex n) (T : OrderedRow n k) :
    rootedWeight a (chainRadius i.1 j.1 T.mark) ≤
      rootedWeight a (chainRadius x.1 y.1 t.mark) * Real.exp (-a*(L-3)*(n:ℝ)) := by
  have e : (L:ℝ)*n ≤ (chainRadius x.1 y.1 t.mark:ℝ) := by
    exact_mod_cast (show L*n ≤ chainRadius x.1 y.1 t.mark from h ▸ chain_wind _ _ _ w)
  have b : (chainRadius i.1 j.1 T.mark:ℝ) ≤ 3*(n:ℝ) := by
    exact_mod_cast chain_side _ _ _ v
  have p : (chainRadius i.1 j.1 T.mark:ℝ) ≤ (chainRadius x.1 y.1 t.mark:ℝ) :=
    b.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast l.le) (Nat.cast_nonneg n)).trans e)
  have s := (div_le_iff₀ (Real.exp_pos _)).mp (winding_ratio a L n _ _ a0 e b)
  unfold rootedWeight
  rw [mul_assoc, mul_comm (Real.exp (a*_)) (Real.exp (-a*(L-3)*(n:ℝ)))]
  exact mul_le_mul (by linarith) s (by positivity) (by positivity)

omit [Fintype Q] in
theorem BlockRows.period_cost (h : m = L*n) (l : 3 < L) (a0 : 0 ≤ a) (v : k ≤ 2)
    (w : ∃ r, (t.mark r).long = true)
    (i j : FullIndex n) (x y : FullIndex m) (q : Fin k → Q) :
    (d.move i j x y t q).size a i j ≤
      d.endCost L a d.Ep x i * t.size a x y * d.endCost L a d.Eh y j *
      Real.exp (-a*(L-3)*(n:ℝ)) * ∏ r, ‖d.Ψ (t.mark r) (q r)‖ := by
  have ec : ‖(d.move i j x y t q).coeff‖ ≤
      d.endCost L a d.Ep x i * ‖t.coeff‖ * (∏ r, ‖d.Ψ (t.mark r) (q r)‖) *
        d.endCost L a d.Eh y j := by
    apply (d.abs_coeff i j x y t q).trans
    have e := d.end_nonneg L a d.Ep x i
    gcongr <;> exact d.end_ge L a0 _ _ _
  have z := chain_reserve h l a0 v w x y i j (d.move i j x y t q)
  apply (mul_le_mul ec z (rootedWeight_nonneg _ _ (by positivity))
    ((norm_nonneg _).trans ec)).trans_eq
  unfold OrderedRow.size
  ring
end

/-!
## One coefficient convolution bound covers ordinary, mixed and twice winding inputs
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

def BlockRows.curlBounds (L : ℕ) (a C D : ℝ) : Prop :=
  (∀ i p, p.long = false → ∑ q, d.slotCost L a i p q ≤ C) ∧
  (∀ p, ∑ q, ‖d.Ψ p q‖ ≤ D)

def totalCurl (L n k : ℕ) (a C D : ℝ) :=
  max (rootedWeight a 3 * C^k) (Real.exp (-a*((L:ℝ)-3)*n) * D^k)

theorem totalCurl_nonneg (L n k : ℕ) (a : ℝ) (c : 0 ≤ C) (D : ℝ) :
    0 ≤ totalCurl L n k a C D :=
  le_max_of_le_left (mul_nonneg (rootedWeight_nonneg _ _ (by norm_num)) (pow_nonneg c _))

theorem BlockRows.move_sum (h : m = L*n) (l : 3 < L) (a0 : 0 ≤ a) (v : k ≤ 2)
    (c : 0 ≤ C) (b : 0 ≤ D) (s : d.curlBounds L a C D)
    (i j : FullIndex n) (x y : FullIndex m) (t : OrderedRow m k) :
    ∑ q, (d.move i j x y t q).size a i j ≤
      d.endCost L a d.Ep x i * t.size a x y * d.endCost L a d.Eh y j *
      totalCurl L n k a C D := by
  have hp := d.end_nonneg L a d.Ep x i
  have hh := d.end_nonneg L a d.Eh y j
  have ht := t.nonneg a x y
  by_cases w : ∃ r, (t.mark r).long = true
  · apply (Finset.sum_le_sum (fun q _ => d.period_cost h l a0 v w i j x y q)).trans
    rw [←Finset.mul_sum,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (order_sum (fun r q => ‖d.Ψ (t.mark r) q‖) b (fun _ _ => norm_nonneg _)
        (fun r => s.2 _)) (Real.exp_pos _).le)
  have g : ∀ r, (t.mark r).long = false := fun r =>
    Bool.eq_false_iff.mpr (fun e => w ⟨r,e⟩)
  apply (Finset.sum_le_sum (fun q _ => d.curl_cost (by omega) h v a0 g i j x y q)).trans
  rw [←Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_max_of_le_left (mul_le_mul_of_nonneg_left
    (order_sum (fun r q => d.slotCost L a i (t.mark r) q) c
      (fun _ _ => d.slot_nonneg _ _ _ _ _) (fun r => s.1 i _ (g r)))
    (rootedWeight_nonneg _ _ (by norm_num)))
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.BlockRows.disp_nonneg
#print axioms XuGap.MagneticGrid.BlockRows.slot_nonneg
#print axioms XuGap.MagneticGrid.BlockRows.end_nonneg
#print axioms XuGap.MagneticGrid.history_factor
#print axioms XuGap.MagneticGrid.BlockRows.end_ge
#print axioms XuGap.MagneticGrid.BlockRows.ordinary_weight
#print axioms XuGap.MagneticGrid.BlockRows.abs_coeff
#print axioms XuGap.MagneticGrid.BlockRows.curl_cost
#print axioms XuGap.MagneticGrid.order_sum
#print axioms XuGap.MagneticGrid.chain_reserve
#print axioms XuGap.MagneticGrid.BlockRows.period_cost
#print axioms XuGap.MagneticGrid.totalCurl_nonneg
#print axioms XuGap.MagneticGrid.BlockRows.move_sum
