import DirectedConvolution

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

/-!
## Cell offsets and injectivity for both endpoint orders on a twisted torus
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

theorem sum_injective {I J : Type*} [Fintype I] [Fintype J] (e : I → J)
    (q : Function.Injective e) (f : I → ℝ) (g : J → ℝ) (p : 0 ≤ g)
    (h : ∀ i, f i ≤ g (e i)) : ∑ i, f i ≤ ∑ j, g j := by
  classical
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [←Finset.sum_image (f:=g) (s:=Finset.univ) (g:=e) q.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => p i)

theorem box_sub (x y : Site n) : boxDist x y = boxDist (x-y) 0 := by
  apply le_antisymm
  · obtain ⟨z,h,b⟩ := box_rep (x-y) 0
    apply box_upper z _ b
    funext i
    have en := congrFun h i
    simp only [torusShift,Pi.sub_apply,Pi.zero_apply] at en ⊢
    exact sub_eq_zero.mp (by rw [add_sub_right_comm];exact en)
  obtain ⟨z,h,b⟩ := box_rep x y
  apply box_upper z _ b
  funext i
  have en := congrFun h i
  simp only [torusShift,Pi.sub_apply,Pi.zero_apply] at en ⊢
  rw [←add_sub_right_comm,en,sub_self]

def blockRest (l : 0 < L) (s : Index) (x : Site m) (i : Fin 4) : Fin L :=
  let z := ((x i).val:ℤ) + s i
  ⟨(z%L).toNat,by have := Int.emod_lt_of_pos z (by positivity : (0:ℤ)<L); omega⟩

omit [NeZero n] in
theorem parent_full (l : 0 < L) (h : m = L*n) (s : Index) (x y : Site m)
    (e : blockRest l s x = blockRest l s y)
    (b : blockParent L n s x = blockParent L n s y) : x = y := by
  funext i
  let u := ((x i).val:ℤ) + s i
  let v := ((y i).val:ℤ) + s i
  have p : u%L = v%L := by
    have z : (u%L).toNat = (v%L).toNat := congrArg Fin.val (congrFun e i)
    have := Int.emod_nonneg u (by positivity : (L:ℤ) ≠ 0)
    have := Int.emod_nonneg v (by positivity : (L:ℤ) ≠ 0)
    omega
  obtain ⟨t,z⟩ := ((ZMod.intCast_eq_intCast_iff (u/L) (v/L) n).mp (congrFun b i)).dvd
  have eq : (u : ZMod m) = (v : ZMod m) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    rw [h,Nat.cast_mul]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨t,?_⟩
    rw [mul_assoc,←z,mul_sub]
    linarith only [p,Int.ediv_add_emod u L,Int.ediv_add_emod v L]
  simpa only [u,v,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,add_left_inj] using eq
end

/-!
## Summing the same finite offset envelope in both directions including spin and color
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947
variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

variable {l : 0 < L} {E : Matrix (FullIndex m) (FullIndex n) ℂ}
variable {c : ℝ}

theorem spin_color (f : Site n → ℝ) :
    (∑ i : FullIndex n, f i.1) = 12 * ∑ x, f x := by
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum]
  norm_num [XuGap.ActualNativeColorMatrix.CIndex,Fintype.card_prod]

omit [NeZero m] in
theorem cell_direct (s : Index) (x : Site m) (f : Site n → ℝ) (p : 0 ≤ f) :
    (∑ i : FullIndex n, f (i.1-blockParent L n s x)) ≤ 12 * ∑ y, f y := by
  rw [spin_color (fun y => f (y-blockParent L n s x))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_injective (fun y => y-blockParent L n s x) (fun _ _ => sub_left_inj.mp)
    _ _ p (fun _ => le_rfl)

theorem cell_reverse (l : 0 < L) (h : m = L*n) (s : Index) (u : Site n)
    (f : (Fin 4 → Fin L) → Site n → ℝ) (p : ∀ r, 0 ≤ f r) (b : ∀ r, ∑ x, f r x ≤ C) :
    (∑ x : FullIndex m, f (blockRest l s x.1) (u-blockParent L n s x.1)) ≤
      12 * ((L:ℝ)^4*C) := by
  rw [spin_color (fun x => f (blockRest l s x) (u-blockParent L n s x))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let e := fun x : Site m => (blockRest l s x,u-blockParent L n s x)
  have i : Function.Injective e := by
    intro x y g
    exact parent_full l h s x y (congrArg Prod.fst g) (sub_right_inj.mp (congrArg Prod.snd g))
  apply (sum_injective e i _ (fun z => f z.1 z.2) (fun _ => p _ _) (fun _ => le_rfl)).trans
  rw [Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun r _ => b r)).trans_eq
  simp [Fintype.card_fun]
end

/-!
## Reserve half the endpoint and curvature exponents for the polynomial weight
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947
variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

variable {l : 0 < L} {E : Matrix (FullIndex m) (FullIndex n) ℂ}
variable {c : ℝ}

theorem history_moment (hc : 0 < c) (ha : a ≤ c) {u : ℝ} (h : 0 ≤ u) :
    rootedWeight a u ≤ (1+c⁻¹)*Real.exp (2*c*u) := by
  have b : 1 + u ≤ (1+c⁻¹)*Real.exp (c*u) := by
    have z := Real.add_one_le_exp (c*u)
    have q : c⁻¹*(c*u) = u := inv_mul_cancel_left₀ hc.ne' _
    have t := mul_le_mul_of_nonneg_left (show c*u ≤ Real.exp (c*u) by linarith)
      (by positivity : 0 ≤ c⁻¹)
    have r := Real.one_le_exp (show 0 ≤ c*u by positivity)
    linarith only [r,t,q]
  unfold rootedWeight
  rw [show 2*c*u=c*u+c*u by ring,Real.exp_add,←mul_assoc]
  exact mul_le_mul b (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha h))
    (by positivity) (by positivity)

def EndEnvelope (l : 0 < L) (s : Index) (E : Matrix (FullIndex m) (FullIndex n) ℂ)
    (c B : ℝ) : Prop :=
  ∃ f : (Fin 4 → Fin L) → Site n → ℝ, (∀ r, 0 ≤ f r) ∧
    (∀ r, ∑ u, f r u * Real.exp (6*c*boxDist u 0) ≤ B*(L:ℝ)^(-3/2:ℝ)) ∧
    ∀ x i, ‖E x i‖ ≤ f (blockRest l s x.1) (i.1-blockParent L n s x.1)

def endPrice (c B : ℝ) := 12*((1+c⁻¹)*B)

omit [Fintype Q] [NeZero m] in
theorem BlockRows.envelope (hc : 0 < c) (ha : a ≤ c)
    (e : EndEnvelope l d.shift E c B) :
    ∃ f : (Fin 4 → Fin L) → Site n → ℝ, (∀ r, 0 ≤ f r) ∧
      (∀ r, ∑ u, f r u ≤ (1+c⁻¹)*B*(L:ℝ)^(-3/2:ℝ)) ∧
      ∀ x i, d.endCost L a E x i ≤ f (blockRest l d.shift x.1)
        (i.1-blockParent L n d.shift x.1) := by
  obtain ⟨f,p,q,r⟩ := e
  refine ⟨fun y u => (1+c⁻¹)*(f y u*Real.exp (6*c*boxDist u 0)),
    fun y u => mul_nonneg (by positivity) (mul_nonneg (p y u) (by positivity)),?_,?_⟩
  · intro y
    rw [←Finset.mul_sum,mul_assoc (1+c⁻¹) B]
    exact mul_le_mul_of_nonneg_left (q y) (by positivity)
  intro x i
  have j := d.disp_nonneg L x.1 i.1
  have u := history_moment hc ha (show 0 ≤ 3*d.disp L x.1 i.1 by positivity)
  apply (mul_le_mul (r x i) u (rootedWeight_nonneg _ _ (by positivity)) (p _ _)).trans_eq
  rw [disp,box_sub i.1 (blockParent L n d.shift x.1),show ∀ r : ℝ, 2*c*(3*r)=6*c*r from by
    intro r;ring]
  ring
end

/-!
## Use only the fixed-offset estimate for the two free ends of the original column
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947
variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

variable {l : 0 < L} {E : Matrix (FullIndex m) (FullIndex n) ℂ}
variable {c : ℝ}

omit [Fintype Q] in
theorem BlockRows.both_ends (h : m = L*n) (hc : 0 < c) (ha : a ≤ c)
    (e : EndEnvelope l d.shift E c B) :
    (∀ i, ∑ x, d.endCost L a E x i ≤ endPrice c B*(L:ℝ)^(5/2:ℝ)) ∧
    (∀ x, ∑ i, d.endCost L a E x i ≤ endPrice c B*(L:ℝ)^(-3/2:ℝ)) := by
  obtain ⟨f,p,q,r⟩ := d.envelope hc ha e
  constructor
  · intro i
    apply (Finset.sum_le_sum (fun x _ => r x i)).trans
    apply (cell_reverse l h d.shift i.1 f p q).trans_eq
    have l₀ : (0:ℝ) < L := by positivity
    have y : (L:ℝ)^4 * (L:ℝ)^(-3/2:ℝ) = (L:ℝ)^(5/2:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_add l₀]
      norm_num
    rw [endPrice,←y]
    ring
  intro x
  apply (Finset.sum_le_sum (fun i _ => r x i)).trans
  apply (cell_direct (L:=L) d.shift x.1 _ (p _)).trans
  exact (mul_le_mul_of_nonneg_left (q _) (by norm_num : (0:ℝ) ≤ 12)).trans_eq
    (by unfold endPrice; ring)

omit [Fintype Q] in
theorem BlockRows.from_ends (h : m = L*n) (hc : 0 < c) (ha : a ≤ c)
    (ep : EndEnvelope l d.shift d.Ep c B) (eh : EndEnvelope l d.shift d.Eh c B) :
    d.endBounds L a (endPrice c B*(L:ℝ)^(5/2:ℝ)) (endPrice c B*(L:ℝ)^(-3/2:ℝ)) :=
  let p := d.both_ends h hc ha ep
  let g := d.both_ends h hc ha eh
  ⟨p.1,g.1,p.2,g.2⟩
end

/-!
## From the local curl estimate to the primitive transfer assumptions
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947
variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

variable {l : 0 < L} {E : Matrix (FullIndex m) (FullIndex n) ℂ}
variable {c : ℝ}

def curlPrice (c C : ℝ) := (1+c⁻¹)*C

def BlockRows.expCurls (L : ℕ) (c C : ℝ) : Prop :=
  ∀ i p, p.long = false →
    (∑ q, ‖d.Ψ p q‖*Real.exp (2*c*d.disp L p.site (d.output i p q).site)) ≤
      C*(L:ℝ)^(-2:ℝ)

theorem BlockRows.from_curls (hc : 0 < c) (ha : a ≤ c)
    (f : d.expCurls L c C) (g : ∀ p, ∑ q, ‖d.Ψ p q‖ ≤ D) :
    d.curlBounds L a (curlPrice c C*(L:ℝ)^(-2:ℝ)) D := by
  refine ⟨?_,g⟩
  intro i p h
  rw [curlPrice,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (f i p h) (by positivity : 0 ≤ 1+c⁻¹))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  exact (mul_le_mul_of_nonneg_left (history_moment hc ha
    (d.disp_nonneg L p.site (d.output i p q).site)) (norm_nonneg (d.Ψ p q))).trans_eq (by ring)

structure BlockInputs (l : 0 < L) (d : BlockRows m n k Q) (c B C D : ℝ) : Prop where
  side : m = L*n
  particle : EndEnvelope l d.shift d.Ep c B
  hole : EndEnvelope l d.shift d.Eh c B
  curl : d.expCurls L c C
  winding : ∀ p, p.long = true → ∑ q, ‖d.Ψ p q‖ ≤ D*(1+(n:ℝ))^7

theorem BlockInputs.total (e : BlockInputs l d c B C D) (hc : 0 < c) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (p : LoopSlot m) :
    ∑ q, ‖d.Ψ p q‖ ≤ (D+C)*(1+(n:ℝ))^7 := by
  by_cases h : p.long = true
  · exact (e.winding p h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
      (by positivity))
  let i : FullIndex n := (0,0,0)
  apply le_trans _ (show C*(L:ℝ)^(-2:ℝ) ≤ (D+C)*(1+(n:ℝ))^7 from by
    have y : (1:ℝ) ≤ L := by exact_mod_cast l
    apply mul_le_mul (le_add_of_nonneg_left hD) _ (by positivity) (by positivity)
    exact (Real.rpow_le_one_of_one_le_of_nonpos y (by norm_num)).trans
      (one_le_pow₀ (by simp)))
  apply le_trans _ (e.curl i p (Bool.eq_false_iff.mpr h))
  refine Finset.sum_le_sum fun q _ => le_mul_of_one_le_right (norm_nonneg _) ?_
  exact Real.one_le_exp (mul_nonneg (by positivity) (d.disp_nonneg _ _ _))
end

/-!
## Same-series half-contraction at every sufficiently large coarse side
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947
variable {Q : Type*} [Fintype Q]

variable (d : BlockRows m n k Q)
variable {i j : FullIndex n} {x y : FullIndex m}
variable {t : OrderedRow m k} {q : Fin k → Q}
variable {C D B : ℝ}

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

variable {l : 0 < L} {E : Matrix (FullIndex m) (FullIndex n) ℂ}
variable {c : ℝ}

def readyBlock (L n k : ℕ) (a c B C D : ℝ) :=
  (endPrice c B*(L:ℝ)^(5/2:ℝ)) * (endPrice c B*(L:ℝ)^(-3/2:ℝ)) *
    totalCurl L n k a (curlPrice c C*(L:ℝ)^(-2:ℝ)) ((D+C)*(1+(n:ℝ))^7) ≤ 1/2

theorem BlockInputs.contract (p : BlockInputs l d c B C D)
    (hL : 3 < L) (v : k ≤ 2) (hc : 0 < c) (ha : 0 < a) (r : a ≤ c)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (e : readyBlock L n k a c B C D) (t : 0 ≤ M) (u : rowBudget T a M) :
    rowBudget (d.transfer T) a ((1/2:ℝ)*M) := by
  have g := d.from_ends p.side hc r p.particle p.hole
  have s := d.from_curls hc r p.curl (p.total d hc hC hD)
  have z := d.transfer_budget p.side hL ha.le v (by unfold curlPrice; positivity)
    (by positivity) (by unfold endPrice; positivity) t s g u
  exact z.enlarge (mul_le_mul_of_nonneg_right e t)

theorem choose_width (c B C : ℝ) (b : ℕ) (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ j : ℕ, b ≤ j ∧ 3 < (3:ℕ)^j ∧
    ∀ D : ℝ, 0 ≤ D → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, ∀ n ≥ N, readyBlock (3^j) n k a c B C D := by
  obtain ⟨j,q,v,f⟩ := history_width (endPrice c B) (endPrice c B) (curlPrice c C) b
  refine ⟨j,q,v,?_⟩
  intro D g k l h a x e
  have t : BlockCeiling (3^j) k a (endPrice c B) (endPrice c B) (curlPrice c C) (D+C) :=
    ⟨l,h,v,x,e,by unfold endPrice; positivity,by unfold endPrice; positivity,
      by unfold curlPrice; positivity,by positivity,f k l h⟩
  exact t.half
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sum_injective
#print axioms XuGap.MagneticGrid.box_sub
#print axioms XuGap.MagneticGrid.parent_full
#print axioms XuGap.MagneticGrid.spin_color
#print axioms XuGap.MagneticGrid.cell_direct
#print axioms XuGap.MagneticGrid.cell_reverse
#print axioms XuGap.MagneticGrid.history_moment
#print axioms XuGap.MagneticGrid.BlockRows.envelope
#print axioms XuGap.MagneticGrid.BlockRows.both_ends
#print axioms XuGap.MagneticGrid.BlockRows.from_ends
#print axioms XuGap.MagneticGrid.BlockRows.from_curls
#print axioms XuGap.MagneticGrid.BlockInputs.total
#print axioms XuGap.MagneticGrid.BlockInputs.contract
#print axioms XuGap.MagneticGrid.choose_width
