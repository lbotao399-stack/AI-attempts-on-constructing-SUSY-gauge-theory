import SeedReserves.Absorption

/-! The native selector and the omitted transported component see only the original nearby strong inputs. The pre-L bounds are the literal fine and noise carry hypotheses. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualOwnerFineAbsorption851
  ActualCompleteFineReserve851 ActualFailedSelectorWitnessPrice851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d : ℝ}
open ActualNativeReserveFromCarry851 ActualNativeOwnerFineCount851 ActualOwnerFineFromCarry851
  ActualOwnerRawFromNative851 ActualNativeFaceSelectorBall851
variable {r : ℝ}

structure Native (f W δ r : ℝ) where
  Lcap : ℝ
  Bfine : ℝ
  Bnoise : ℝ
  Cpath : ℝ
  selector : 0 < X.rsel
  fit : X.tc ≤ 2*X.t
  coarse : δ ≤ 1
  bc : X.bc ≤ X.cdc/8
  path : 0 ≤ Lcap
  fine : 0 ≤ Bfine
  noise : 0 ≤ Bnoise
  finePath : 0 ≤ Cpath
  rows : ∀ p : C, ∀ i : Fin 3, ∑ q : C × Fin 3,
    |X.ellc (p,i) q| * Real.exp (X.dc p q.1/X.rsel) ≤ Lcap
  fineRows : ∀ p : F, ∀ i : Fin 2, ∀ j : Fin 3, ∑ q : CC C, |X.M (.inl (p,i,j)) q| ≤ Bfine
  noiseRows : ∀ p : B, ∀ i : Fin 3, ∑ q : CC C, |X.M (.inr (p,i)) q| ≤ Bnoise
  quadratic : 24*Bfine*carryCap X Lcap ≤ Real.sqrt X.cd*f
  linear : 12*Bfine*carryCap X Lcap*Real.sqrt X.cd ≤ X.bf
  omitted : 24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1) ≤ X.bf
  bond : 24*Bnoise*carryCap X Lcap ≤ Real.sqrt X.κ*W
  row : ∀ p : F, ∀ i : Fin 3, ∑ q : F × Fin 3, |X.ell (p,i) q| ≤ Cpath
  col : ∀ q : F × Fin 3, ∑ p : F × Fin 3, |X.ell p q| ≤ Cpath
  stored : Function.Injective (fun p : F => (X.fx p,X.fμ p,X.fν p))
  distance : ∀ p q, X.df p q = faceDist (fineAnchor X) p q
  cut : ∀ p i q, X.ell (p,i) q ≠ 0 → X.df p q.1 ≤ r

def Closed (Af : Finset F) (r : ℝ) : Prop :=
  ∀ p ∈ Af, ∀ q, X.df p q ≤ r → X.t < rf X q → q ∈ Af

variable (N : Native X f W δ r) (Af : Finset F)

omit [Fintype B] [Fintype K] [NeZero m] in
include N in
theorem owned (ht : 0 < X.t) (hr : X.rsel*Real.log (2/X.t) ≤ r)
    (stay : Closed X Af r) (p : F) (hp : p ∈ D X) (ha : p ∈ Af) :
    ∃ q ∈ S X, q ∈ Af ∧ p ∈ ball X.df q (X.rsel*Real.log (rf X q/X.t)) := by
  obtain ⟨q,hq,hb⟩ := failed_has_strong_witness X.t X.rsel ht N.selector X.df
    (fun i j => by rw [N.distance]; exact Nat.cast_nonneg _) (rf X) p hp
  have strong : X.t < rf X q := (Finset.mem_filter.mp hq).2
  have hl := Real.log_le_log (div_pos (ht.trans strong) ht)
    (div_le_div_of_nonneg_right (TreeSlice.diameter (X.fineGroup q)) ht.le)
  have hq' := mul_le_mul_of_nonneg_left hl N.selector.le
  exact ⟨q,hq,stay p ha q ((Finset.mem_filter.mp hb).2.trans (hq'.trans hr)) strong,hb⟩

include N in
theorem gross [DecidableEq F] [DecidableEq C] (Ab : Finset B) (Ac : Finset C) (Ak : Finset K)
    (h : Floor X f W c a b d) (hr : X.rsel*Real.log (2/X.t) ≤ r) (stay : Closed X Af r) :
    positiveOwner X Af Ab Ac f W δ - lossOwner X Ac δ ≤ rawOwner X Af Ab Ac Ak := by
  refine nativeRawOwner X Af Ab Ac Ak f W δ N.Lcap N.Bfine N.Bnoise N.Cpath
    h.direct h.strength h.coarse h.time N.selector (le_trans (half_pos h.time).le h.compare)
    N.fit N.path N.fine N.noise N.finePath N.coarse N.bc N.rows N.fineRows N.noiseRows
    N.quadratic N.linear N.omitted N.bond N.row N.col N.stored N.distance
    (owned X N Af h.time hr stay) ?_
  intro p hp i q hq he
  by_contra hn
  exact hq (stay p (Finset.mem_inter.mp hp).2 q.1 (N.cut p i q hn) he)

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.Native
#print axioms XuGap.SeedReserves.Closed
#print axioms XuGap.SeedReserves.owned
#print axioms XuGap.SeedReserves.gross
