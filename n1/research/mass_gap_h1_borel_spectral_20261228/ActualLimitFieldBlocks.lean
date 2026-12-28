import XuGap.FourGenerators

/-! Compatible bounded two-sided blocks on an increasing actual band
family. Original gap_curl_locality (13) supplies the uniform Cauchy tails.
The output on a common finite-band core is constructed, not assumed. -/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℕ → H →L[ℂ] H}

/-- The algebraic union of fixed vectors of the nested bands. -/
def actualFixedBandCore (P : ℕ → H →L[ℂ] H) (hn : ∀ {m k}, m ≤ k → P k * P m = P m) :
    Submodule ℂ H where
  carrier := {x | ∃ m : ℕ, P m x = x}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨k,hy⟩
    refine ⟨max m k,?_⟩
    have hx' : P (max m k) x = x := by
      rw [← hx,← ContinuousLinearMap.mul_apply, hn (le_max_left _ _),hx]
    have hy' : P (max m k) y = y := by
      rw [← hy,← ContinuousLinearMap.mul_apply, hn (le_max_right _ _),hy]
    simp [hx',hy']
  smul_mem' := by rintro z x ⟨m,hx⟩; exact ⟨m,by simp [hx]⟩

structure ActualLimitBlocks (P : ℕ → H →L[ℂ] H) where
  op : ℕ → ℕ → H →L[ℂ] H
  right : ∀ n {m k}, m ≤ k → op n k * P m = op n m
  tail : ∀ m, CauchySeq (fun n => op n m)

variable (B : ActualLimitBlocks P)

def ActualLimitBlocks.out (m : ℕ) : H →L[ℂ] H :=
  limUnder atTop (fun n => B.op n m)

theorem ActualLimitBlocks.out_tendsto (m : ℕ) :
    Tendsto (fun n => B.op n m) atTop (𝓝 (B.out m)) := by
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete (B.tail m)
  rw [ActualLimitBlocks.out,hA.limUnder_eq]
  exact hA

theorem ActualLimitBlocks.out_right {m k : ℕ} (h : m ≤ k) :
    B.out k * P m = B.out m := by
  have ht := (B.out_tendsto k).mul_const (P m)
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun n => B.right n h)) (B.out_tendsto m)

variable (hn : ∀ {m k}, m ≤ k → P k * P m = P m)

def ActualLimitBlocks.coreValue (x : actualFixedBandCore P hn) : H :=
  B.out (Classical.choose x.property) x

theorem ActualLimitBlocks.coreValue_eq (x : actualFixedBandCore P hn) (m : ℕ) (hm : P m x = x) :
    B.coreValue hn x = B.out m x := by
  let k := Classical.choose x.property
  have hk : P k x = (x:H) := Classical.choose_spec x.property
  change B.out k x = B.out m x
  calc
    B.out k x = B.out (max k m) x := by
      rw [← B.out_right (le_max_left k m),ContinuousLinearMap.mul_apply,hk]
    _ = B.out m x := by
      rw [← B.out_right (le_max_right k m),ContinuousLinearMap.mul_apply,hm]

def ActualLimitBlocks.coreMap : actualFixedBandCore P hn →ₗ[ℂ] H where
  toFun := B.coreValue hn
  map_add' x y := by
    obtain ⟨m,hx⟩ := x.property
    obtain ⟨k,hy⟩ := y.property
    have hx' : P (max m k) (x:H) = (x:H) := by
      rw [← hx,← ContinuousLinearMap.mul_apply,hn (le_max_left _ _),hx]
    have hy' : P (max m k) (y:H) = (y:H) := by
      rw [← hy,← ContinuousLinearMap.mul_apply,hn (le_max_right _ _),hy]
    have hxy : P (max m k) ((x+y : actualFixedBandCore P hn):H) = (x+y : actualFixedBandCore P hn) := by
      change P (max m k) ((x:H)+(y:H)) = (x:H)+(y:H)
      simp [hx',hy']
    rw [B.coreValue_eq hn _ _ hxy,B.coreValue_eq hn _ _ hx',B.coreValue_eq hn _ _ hy']
    exact map_add _ _ _
  map_smul' c x := by
    obtain ⟨m,hx⟩ := x.property
    have hcx : P m ((c • x : actualFixedBandCore P hn):H) = (c • x : actualFixedBandCore P hn) := by
      change P m (c • (x:H)) = c • (x:H)
      rw [map_smul,hx]
    rw [B.coreValue_eq hn _ _ hcx,B.coreValue_eq hn _ _ hx]
    exact map_smul _ _ _

theorem ActualLimitBlocks.core_tendsto (x : actualFixedBandCore P hn) (m : ℕ) (hm : P m x = x) :
    Tendsto (fun n => B.op n m x) atTop (𝓝 (B.coreMap hn x)) := by
  change Tendsto (fun n => B.op n m x) atTop (𝓝 (B.coreValue hn x))
  rw [B.coreValue_eq hn _ _ hm]
  exact ((ContinuousLinearMap.apply ℂ H (x:H)).continuous.tendsto _).comp (B.out_tendsto m)

#print axioms XuGap.ActualLimitBlocks.out_tendsto
#print axioms XuGap.ActualLimitBlocks.out_right
#print axioms XuGap.ActualLimitBlocks.coreValue_eq
#print axioms XuGap.ActualLimitBlocks.core_tendsto
end XuGap
