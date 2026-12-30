import StationarySpinCurvature

/-!
# Lifts for each endpoint and each summand, with ties kept separate
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

theorem box_length (x y : Site n) : (torusNatDist n x y:ℝ) ≤ 4*(boxDist x y:ℝ) := by
  obtain ⟨z,e,b⟩ := box_rep x y
  have h : indexNatLength z ≤ 4 * boxDist x y := by
    rw [indexNatLength,Fin.sum_univ_four]
    have := b 0
    have := b 1
    have := b 2
    have := b 3
    omega
  exact_mod_cast (torusNatDist_le n x y z e).trans h

structure RowLifts (n : ℕ) [NeZero n] (Λ : Type*) where
  shift : FullIndex n → FullIndex n → Λ → Index
  join : ∀ i j l, torusShift n i.1 (shift i j l) = j.1
  length : ∀ i j l, indexLength (shift i j l) ≤ 4*(boxDist i.1 j.1:ℝ)

def shortestLifts (n : ℕ) [NeZero n] (Λ : Type*) : RowLifts n Λ where
  shift i j _ := rootLift i.1 j.1
  join _ _ _ := rootLift_end _ _
  length i j _ := by rw [rootLift_length]; exact box_length i.1 j.1

theorem lift_price (ha : 0 ≤ a) (hr : a ≤ α/8) (t : Fin k → LoopSlot n)
    (x y : Site n) {d : ℝ} (hd : d ≤ 4*(boxDist x y:ℝ)) :
    a*d ≤ α/2*chainRadius x y t := by
  have h : d ≤ 4*(chainRadius x y t:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left h ha).trans (by
    linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (chainRadius x y t))])

theorem endpoint_return (r : RowLifts n Λ) (i j : FullIndex n) (l : Λ)
    (hχ : ∀ i, ‖χ i‖ = 1) (hχ' : ∀ i, ‖χ' i‖ = 1)
    (ha : 0 ≤ a) (hr : a ≤ α/8) (c : Site n) (t : Fin k → LoopSlot n)
    (he : (rootFrame χ χ' c i.1 * star (rootFrame χ χ' c j.1)) * phase χ i.1 (r.shift i j l) ≠
      phase χ' i.1 (r.shift i j l)) :
    ballHeight a (n/2) c i.1 + ballHeight a (n/2) c j.1 ≤ α/2*chainRadius i.1 j.1 t := by
  apply le_trans _ (lift_price ha hr t i.1 j.1 (r.length i j l))
  apply le_of_not_gt
  intro h
  have e := rootFrame_step hχ hχ' ha c i.1 (r.shift i j l) (by rw [r.join]; exact h)
  rw [r.join] at e
  exact he e

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.box_length
#print axioms XuGap.MagneticGrid.SignedCell.RowLifts
#print axioms XuGap.MagneticGrid.SignedCell.shortestLifts
#print axioms XuGap.MagneticGrid.SignedCell.lift_price
#print axioms XuGap.MagneticGrid.SignedCell.endpoint_return

/-!
# The original ordered sums with their endpoint characters
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

def signedTerm (r : RowLifts n Λ) (χ : Fin 4 → ℂ)
    (T : FullIndex n → FullIndex n → Λ → OrderedRow n k)
    (A : Config n) (i j : FullIndex n) (l : Λ) :=
  phase χ i.1 (r.shift i j l) * (T i j l).value A

def signedRows (r : RowLifts n Λ) (χ : Fin 4 → ℂ)
    (T : FullIndex n → FullIndex n → Λ → OrderedRow n k)
    (A : Config n) : Matrix (FullIndex n) (FullIndex n) ℂ :=
  fun i j => ∑' l, signedTerm r χ T A i j l

theorem signedTerm_norm (r : RowLifts n Λ) (hχ : ∀ i, ‖χ i‖ = 1) (A : Config n)
    (i j : FullIndex n) (l : Λ) : ‖signedTerm r χ T A i j l‖ = ‖(T i j l).value A‖ := by
  rw [signedTerm,norm_mul,ActualStationaryDeckCharacter948.phase_norm χ hχ,one_mul]

theorem signedRows_one (r : RowLifts n Λ)
    (T : FullIndex n → FullIndex n → Λ → OrderedRow n k) (A : Config n) :
    signedRows r 1 T A = periodicGraph T A := by
  ext i j
  simp [signedRows,signedTerm,periodicGraph,phase]

theorem signedRows_sum (r : RowLifts n Λ) (hχ : ∀ i, ‖χ i‖ = 1) (A : Config n)
    (h : rowBudget T α M) (ha : 0 ≤ α) (i j : FullIndex n) :
    HasSum (signedTerm r χ T A i j) (signedRows r χ T A i j) := by
  apply Summable.hasSum
  exact Summable.of_norm_bounded _ (h.converges ha A i j).norm
    (fun l => (signedTerm_norm r hχ A i j l).le)

theorem ordered_both (h : rowBudget T α M)
    {w : FullIndex n → FullIndex n → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {X : Matrix (FullIndex n) (FullIndex n) ℂ}
    {u : FullIndex n → FullIndex n → Λ → ℂ} (hu : ∀ i j, HasSum (u i j) (X i j))
    (he : 0 ≤ ε)
    (hp : ∀ i j l, w i j * ‖u i j l‖ ≤ (T i j l).size α i j * ε) :
    Both w X (M*ε) := by
  have p (i j) : w i j * ‖X i j‖ ≤ (∑' l, (T i j l).size α i j) * ε := by
    have g := (hu i j).summable.norm
    rw [←(hu i j).tsum_eq]
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm g) (hw i j)).trans ?_
    rw [←tsum_mul_left,←tsum_mul_right]
    exact (g.mul_left _).tsum_le_tsum (hp i j) ((h.1 i j).mul_right ε)
  constructor
  · intro i
    refine (Finset.sum_le_sum fun j _ => p i j).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.2.1 i) he
  · intro j
    refine (Finset.sum_le_sum fun i _ => p i j).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.2.2 j) he

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.signedTerm
#print axioms XuGap.MagneticGrid.SignedCell.signedRows
#print axioms XuGap.MagneticGrid.SignedCell.signedTerm_norm
#print axioms XuGap.MagneticGrid.SignedCell.signedRows_one
#print axioms XuGap.MagneticGrid.SignedCell.signedRows_sum
#print axioms XuGap.MagneticGrid.SignedCell.ordered_both

/-!
# Uniform change of both directed costs at every chosen center
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

theorem signedRows_bound (r : RowLifts n Λ) (hk : 0 < k) (h : rowBudget T α M)
    (hχ : ∀ i, ‖χ i‖ = 1) (hA : loops A ε) (hp : 0 ≤ α)
    (hn : Real.exp (-(α/2)*n) ≤ ε) (ha : 0 ≤ a) (hr : a ≤ α/8) :
    Both (stationaryWeight n a) (signedRows r χ T A) (M*ε) := by
  refine ordered_both h (fun _ _ => (Real.exp_pos _).le)
    (signedRows_sum r hχ A h hp) ((Real.exp_pos _).le.trans hn) ?_
  intro i j l
  rw [signedTerm_norm r hχ]
  exact ordered_value_price _ hk i j hA hp hn
    (Real.exp_le_exp.mpr (lift_price ha hr _ i.1 j.1 (box_length i.1 j.1)))

theorem signedRows_change (r : RowLifts n Λ) (hk : 0 < k) (h : rowBudget T α M)
    (hχ : ∀ i, ‖χ i‖ = 1) (hχ' : ∀ i, ‖χ' i‖ = 1) (hA : loops A ε) (hp : 0 ≤ α)
    (hn : Real.exp (-(α/2)*n) ≤ ε) (ha : 0 ≤ a) (hr : a ≤ α/8) (c : Site n) :
    let f := ballHeight a (n/2) c
    let u := turnSite (rootFrame χ χ' c)
    Both (legWeight (legSite f) (legSite f))
      (turn u u (signedRows r χ T A)-signedRows r χ' T A) (2*(M*ε)) := by
  intro f u
  let d (i j : FullIndex n) (l : Λ) :=
    (u i * star (u j)) * signedTerm r χ T A i j l - signedTerm r χ' T A i j l
  have hu (i j : FullIndex n) : HasSum (d i j)
      ((turn u u (signedRows r χ T A)-signedRows r χ' T A) i j) :=
    ((signedRows_sum r hχ A h hp i j).mul_left _).sub (signedRows_sum r hχ' A h hp i j)
  have hε : 0 ≤ ε := (Real.exp_pos _).le.trans hn
  have h0 : ∀ i, 0 ≤ legSite f i := fun i => (Real.exp_pos _).le
  have h1 : ∀ i, ‖u i‖ = 1 := fun i => rootFrame_norm hχ hχ' c i.1
  rw [show 2*(M*ε)=M*(2*ε) by ring]
  refine ordered_both h (legWeight_nonneg h0 h0) hu (by positivity) ?_
  intro i j l
  by_cases e : (u i * star (u j)) * phase χ i.1 (r.shift i j l) = phase χ' i.1 (r.shift i j l)
  · have hd : d i j l = 0 := by unfold d; rw [signedTerm,←mul_assoc,e,signedTerm,sub_self]
    rw [hd,norm_zero,mul_zero]
    exact mul_nonneg (OrderedRow.nonneg _ _ _ _) (by positivity)
  have hw : legWeight (legSite f) (legSite f) i j ≤
      Real.exp (α/2*chainRadius i.1 j.1 (T i j l).mark) := by
    rw [legWeight,legSite,legSite,←Real.exp_add]
    exact Real.exp_le_exp.mpr (endpoint_return r i j l hχ hχ' ha hr c _ e)
  have hd : ‖d i j l‖ ≤ 2*‖(T i j l).value A‖ := by
    unfold d
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,norm_star,h1,h1,signedTerm_norm r hχ,signedTerm_norm r hχ',
      one_mul,one_mul,two_mul]
  apply (mul_le_mul_of_nonneg_left hd (legWeight_nonneg h0 h0 i j)).trans
  linarith only [ordered_value_price (T i j l) hk i j hA hp hn hw]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.signedRows_bound
#print axioms XuGap.MagneticGrid.SignedCell.signedRows_change
