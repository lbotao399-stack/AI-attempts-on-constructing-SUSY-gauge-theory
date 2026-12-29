import InheritedCoefficients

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
## Sum over the actual fine endpoints and all countable history labels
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

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem sum_transfer (f : (X × X) × Λ × Q → ℝ)
    (p : X → ℝ) (t : X → X → Λ → ℝ) (u : X → ℝ)
    (s : ∀ x y, Summable (t x y)) (v : 0 ≤ f)
    (e : ∀ x y l, ∑ q, f ((x,y),l,q) ≤ p x * t x y l * u y * C) :
    Summable f ∧ ∑' z, f z ≤
      ∑ x, ∑ y, p x * (∑' l, t x y l) * u y * C := by
  have r (x y l) : ∑' q, f ((x,y),l,q) ≤ p x * t x y l * u y * C :=
    (tsum_fintype _).le.trans (e x y l)
  have b (x y) := (((s x y).mul_left (p x)).mul_right (u y)).mul_right C
  have a (x y) : Summable (fun l => ∑' q, f ((x,y),l,q)) :=
    (b x y).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => v _) (r x y)
  have h (i : X × X) : Summable (fun z : Λ × Q => f (i,z)) :=
    (summable_prod_of_nonneg (f:=fun z : Λ × Q => f (i,z)) (fun _ => v _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, a i.1 i.2⟩
  have g : Summable f := (summable_prod_of_nonneg v).mpr ⟨h,(hasSum_fintype _).summable⟩
  refine ⟨g,?_⟩
  rw [g.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [(h (x,y)).tsum_prod]
  exact ((a x y).tsum_le_tsum (r x y) (b x y)).trans_eq
    (by rw [tsum_mul_right,tsum_mul_right,tsum_mul_left])

theorem end_sum (p : X → ℝ) (t : X → X → ℝ) (u : X → Y → ℝ)
    (b : 0 ≤ B) (m : 0 ≤ M) (c : 0 ≤ C)
    (ep : 0 ≤ p) (et : ∀ x, 0 ≤ t x) (hp : ∑ x, p x ≤ D)
    (ht : ∀ x, ∑ y, t x y ≤ M) (hu : ∀ y, ∑ j, u y j ≤ B) :
    (∑ j, ∑ x, ∑ y, p x * t x y * u y j * C) ≤ D*B*C*M := by
  rw [Finset.sum_comm]
  apply le_trans _ (show (∑ x, p x) * (M*B*C) ≤ D*B*C*M from
    (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  apply le_trans _ (show p x * ((∑ y, t x y)*B*C) ≤ p x*(M*B*C) from
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ht x) b) c) (ep x))
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hu y) (mul_nonneg (ep x) (et x y))) c).trans_eq (by ring)
end

/-!
## The two endpoint orders for the same countable sum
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

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

def BlockRows.endBounds (L : ℕ) (a P H : ℝ) : Prop :=
  (∀ i, ∑ x, d.endCost L a d.Ep x i ≤ P) ∧
  (∀ j, ∑ y, d.endCost L a d.Eh y j ≤ P) ∧
  (∀ x, ∑ i, d.endCost L a d.Ep x i ≤ H) ∧
  (∀ y, ∑ j, d.endCost L a d.Eh y j ≤ H)

theorem BlockRows.transfer_budget (h : m = L*n) (l : 3 < L) (a0 : 0 ≤ a) (v : k ≤ 2)
    (c : 0 ≤ C) (b : 0 ≤ D) (dH : 0 ≤ H) (m0 : 0 ≤ M)
    (s : d.curlBounds L a C D) (g : d.endBounds L a P H) (r : rowBudget T a M) :
    rowBudget (d.transfer T) a (P*H*totalCurl L n k a C D*M) := by
  let e := d.endCost L a d.Ep
  let f := d.endCost L a d.Eh
  let R := fun x y => ∑' l, (T x y l).size a x y
  let c₀ := totalCurl L n k a C D
  have s₀ : 0 ≤ c₀ := totalCurl_nonneg L n k a c D
  have e₀ (x i) : 0 ≤ e x i := d.end_nonneg _ _ _ _ _
  have f₀ (y j) : 0 ≤ f y j := d.end_nonneg _ _ _ _ _
  have R₀ (x y) : 0 ≤ R x y := tsum_nonneg fun _ => OrderedRow.nonneg _ _ _ _
  have w (i j) := sum_transfer
    (fun z => (d.transfer T i j z).size a i j)
    (fun x => e x i) (fun x y t => (T x y t).size a x y)
    (fun y => f y j) r.1 (fun z => OrderedRow.nonneg _ _ _ _)
    (C:=c₀) (fun x y t => d.move_sum h l a0 v c b s i j x y (T x y t))
  refine ⟨fun i j => (w i j).1,?_,?_⟩
  · intro i
    apply (Finset.sum_le_sum (fun j _ => (w i j).2)).trans
    exact end_sum (fun x => e x i) R f dH m0 s₀ (fun x => e₀ x i)
      R₀ (g.1 i) r.2.1 g.2.2.2
  intro j
  apply (Finset.sum_le_sum (fun i _ => (w i j).2)).trans
  apply le_trans _ (end_sum (fun y => f y j) (fun y x => R x y) e dH m0 s₀
    (fun y => f₀ y j) (fun y x => R₀ x y) (g.2.1 j) r.2.2 g.2.2.1)
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  change e x i * R x y * f y j * c₀ = f y j * R x y * e x i * c₀
  ring
end

/-!
## One power of three selected before the two positive rates or the minimum period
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

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

theorem history_width (P H C : ℝ) (b : ℕ) :
    ∃ j : ℕ, b ≤ j ∧ 3 < (3:ℕ)^j ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      2*rootedWeight 1 3 * P*H*C^k ≤ ((3^j:ℕ):ℝ) := by
  let D := fun k : ℕ => 2*rootedWeight 1 3 * P*H*C^k
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (max (D 1) (D 2)) (by norm_num : (1:ℝ) < 3)
  let u := max (max b 2) j
  have q : (2:ℕ) ≤ u := by unfold u;omega
  refine ⟨u, by unfold u;omega,lt_of_lt_of_le (by norm_num : 3 < (3:ℕ)^2)
    (Nat.pow_le_pow_right (by decide) q),?_⟩
  intro k hk he
  have p : D k ≤ max (D 1) (D 2) := by
    interval_cases k
    · exact le_max_left _ _
    exact le_max_right _ _
  push_cast
  exact p.trans (h.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)))

theorem ordinary_half (p : 0 ≤ P) (g : 0 ≤ H) (c : 0 ≤ C)
    (a1 : a ≤ 1) (l : 3 < L) (d : 1 ≤ k)
    (b : 2*rootedWeight 1 3 * P*H*C^k ≤ L) :
    (P*(L:ℝ)^(5/2:ℝ))*(H*(L:ℝ)^(-3/2:ℝ))*
        (rootedWeight a 3*(C*(L:ℝ)^(-2:ℝ))^k) ≤ 1/2 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have h0 : (0:ℝ) < L := by linarith
  have hk : (1:ℝ) ≤ k := by exact_mod_cast d
  have wr : rootedWeight a 3 ≤ rootedWeight 1 3 := by
    unfold rootedWeight
    gcongr
  have e : (L:ℝ)^(1-2*(k:ℝ)) ≤ (L:ℝ)⁻¹ := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  rw [mul_left_comm _ (rootedWeight a 3)]
  have sc := inheritance_scale L P H C 1 k h0
  rw [mul_one,mul_one] at sc
  rw [sc]
  have r := rootedWeight_nonneg 1 3 (by norm_num)
  apply le_trans (show _ ≤ rootedWeight 1 3 * (P*H*C^k*(L:ℝ)⁻¹) from by gcongr)
  rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ h0]
  linarith
end

/-!
## Choose a minimum period after fixing the winding polynomial and each decay rate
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

variable {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
variable {P H : ℝ}

theorem period_half (p : 0 ≤ P) (g : 0 ≤ H) (b : 0 ≤ D)
    (a0 : 0 < a) (l : 3 < L) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
    (P*(L:ℝ)^(5/2:ℝ))*(H*(L:ℝ)^(-3/2:ℝ))*
      (Real.exp (-a*((L:ℝ)-3)*n) * (D*(1+(n:ℝ))^7)^k) ≤ 1/2 := by
  let e := (P*(L:ℝ)^(5/2:ℝ))*(H*(L:ℝ)^(-3/2:ℝ))
  have y : 0 ≤ e*D^k := by unfold e; positivity
  obtain ⟨N,f⟩ := winding_polynomial_tail a L _ _ (7*k)
    a0 (by exact_mod_cast l) y (by norm_num : (0:ℝ)<1/2)
  refine ⟨N,fun n h => ?_⟩
  apply le_trans _ (f n h)
  rw [mul_pow D,←pow_mul]
  unfold e
  exact le_of_eq (by ring)

structure BlockCeiling (L k : ℕ) (a P H C D : ℝ) : Prop where
  low : 1 ≤ k
  high : k ≤ 2
  width : 3 < L
  pos : 0 < a
  rate : a ≤ 1
  p : 0 ≤ P
  h : 0 ≤ H
  c : 0 ≤ C
  w : 0 ≤ D
  small : 2*rootedWeight 1 3 * P*H*C^k ≤ L

theorem BlockCeiling.half (e : BlockCeiling L k a P H C D) :
    ∃ N : ℕ, ∀ n ≥ N,
      (P*(L:ℝ)^(5/2:ℝ))*(H*(L:ℝ)^(-3/2:ℝ))*
        totalCurl L n k a (C*(L:ℝ)^(-2:ℝ)) (D*(1+(n:ℝ))^7) ≤ 1/2 := by
  obtain ⟨N,f⟩ := period_half e.p e.h e.w e.pos e.width k
  have p := e.p
  have g := e.h
  refine ⟨N,fun n h => ?_⟩
  rw [totalCurl,mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (ordinary_half p g e.c e.rate e.width e.low e.small) (f n h)
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sum_transfer
#print axioms XuGap.MagneticGrid.end_sum
#print axioms XuGap.MagneticGrid.BlockRows.transfer_budget
#print axioms XuGap.MagneticGrid.history_width
#print axioms XuGap.MagneticGrid.ordinary_half
#print axioms XuGap.MagneticGrid.period_half
#print axioms XuGap.MagneticGrid.BlockCeiling.half
