import TurnRaw

/-!
# Noise factors in native integration order and exact separated input sets
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}
variable {z : Schedule t σ} {first : t.side 0 = b.side} {δ : ℕ → ℝ} {B : ℝ}
variable {W : ℝ}
def Schedule.raw (z : Schedule t σ) :=
  ∀ l hl, (z.draw l hl).raw

def Schedule.noiseFactor (z : Schedule t σ) (l : ℕ) :=
  if g : 0 < l ∧ l+1 < t.depth then
    nativeFactor σ.L (z.draw (l-1) (lt_trans (lt_of_le_of_lt (Nat.sub_le l 1) (Nat.lt_succ_self l)) g.2)).y
  else 1

theorem Schedule.noiseFactor_pos (z : Schedule t σ) (l : ℕ) : 0 < z.noiseFactor l := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  unfold noiseFactor
  split_ifs
  · exact nativeFactor.pos _ _
  exact one_pos

theorem Schedule.noiseFactor_lt (z : Schedule t σ) (l : ℕ) (g : 0 < l ∧ l+1 < t.depth) :
    z.noiseFactor l < 1 := by
  rw [noiseFactor,dif_pos g]
  exact nativeFactor.lt (lt_trans (by decide : 1 < 3) σ.hL) _

def Schedule.noiseRate (z : Schedule t σ) (l : ℕ) :=
  z.ratioPrice l * z.noiseFactor l

theorem Schedule.noiseRate_pos (z : Schedule t σ) (l : ℕ) :
    0 < z.noiseRate l := mul_pos (z.ratio_pos l) (z.noiseFactor_pos l)

def meshApart (i j : FlatSite m) :=
  tsupport (meshCell m (meshPoint i)) ×ˢ tsupport (meshCell m (meshPoint j)) ⊆ offPeriods

theorem meshApart.regions (S : MagneticScales) (a : meshApart i j)
    {r : ℝ} (w : interiorSafe m r) (n : ℕ) [NeZero n] :
    Disjoint (descendants S i r n) (descendants S j r n) := by
  refine Set.disjoint_left.mpr ?_
  intro x u v
  have h (l : FlatSite m) (p : x ∈ descendants S l r n) :
      unitSite x ∈ tsupport (meshCell m (meshPoint l)) :=
    subset_closure ((half_pos (inside_pos m)).trans_le (descendants.price l w n x p)).ne'
  have hn : unitSite x - unitSite x ∉ periods := a (show (unitSite x,unitSite x) ∈ _ from
    ⟨h i u,h j v⟩)
  apply hn
  exact ⟨0,by funext k; simp⟩

theorem Schedule.fromNoise (z : Schedule t σ) (h : TaylorHistory t σ)
    (raw : z.raw) (odd : Odd σ.L) (first : t.side 0 = b.side)
    (l : ℕ) (hl : l+1 ≤ t.depth) :
    Centered.fromNoise (z.flow h first (vacuum b) (l+1) hl) (z.draw l hl).y := by
  refine ⟨t.side l,inferInstance,z.layer h l hl,z.draw l hl,
    z.flow h first (vacuum b) l (Nat.le_of_succ_le hl),nativeRadius t l,raw l hl,rfl,
    z.spin h l hl,fun U => (z.local_layer h odd l hl U).reach,
    z.cone h odd first l (Nat.le_of_succ_le hl),?_⟩
  rw [Schedule.flow]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.noiseFactor_pos
#print axioms XuGap.MagneticGrid.Centered.Schedule.noiseFactor_lt
#print axioms XuGap.MagneticGrid.Centered.Schedule.noiseRate_pos
#print axioms XuGap.MagneticGrid.Centered.meshApart.regions
#print axioms XuGap.MagneticGrid.Centered.Schedule.fromNoise

/-!
# An explicit depth product with no unproved loss estimates
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}
variable {z : Schedule t σ} {first : t.side 0 = b.side} {δ : ℕ → ℝ} {B : ℝ}
variable {W : ℝ}

def noiseInputs (z : Schedule t σ) (i j : FlatSite m) (S : MagneticScales) (W : ℝ) :=
  0 ≤ W ∧ z.raw ∧ meshApart i j ∧ interiorSafe m ((2+3*W)/(S.n:ℝ)) ∧ t.side t.depth = S.n

theorem noiseInputs.step (w : noiseInputs z i j S W) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (odd : Odd σ.L) (l : ℕ) (hl : l < t.depth) :
    areaStage S i j (reachLeft t W (l+1)) (z.flow h first (vacuum b) (l+1) hl) ≤
      z.noiseRate l ^ 2 * areaStage S i j (reachLeft t W l)
        (z.flow h first (vacuum b) l (Nat.le_of_succ_le hl)) := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  have u := descendants.native S i h w.1 l hl
  have v := descendants.native S j h w.1 l hl
  have p := z.spin h l hl
  have a := z.local_layer h odd l hl
  rw [Schedule.flow,Schedule.noiseRate,Schedule.noiseFactor]
  split_ifs with g
  · have k := (h.estimates l hl).side.trans (mul_comm _ _)
    have bound : 1 < t.side l := by
      rw [k]
      exact lt_of_lt_of_le (lt_trans (by decide : 1 < 3) σ.hL)
        (Nat.le_mul_of_pos_left _ (t.pos _))
    have sep := w.2.2.1.regions S (w.2.2.2.1.mono (reachLeft.bound t W w.1 l w.2.2.2.2)) (t.side l)
    cases l with
    | zero => exact (lt_irrefl _ g.1).elim
    | succ l =>
      have prev := z.fromNoise h w.2.1 odd first l (Nat.le_of_succ_le hl)
      obtain ⟨_,le,cap⟩ := turnCos.bounds (z.draw l (Nat.le_of_succ_le hl)).y
      exact Draw.strict (w.2.1 _ hl) p (fun U => (a U).reach) u v prev bound sep
        (turnCos.circle _) le.le cap k (z.wave _) (z.cap _ hl) rfl
  · have x := z.cone h odd first l (Nat.le_of_succ_le hl)
    have e := Draw.improve p a u v x (le_refl (0:ℝ)) ((z.draw l hl).covers_zero _ _ _ _ _ _ _)
    simpa only [areaStage,Schedule.ratioPrice,mul_one,afterLoss,add_zero,Real.log_one,neg_zero,
      zero_div,Real.exp_zero] using e

theorem noiseInputs.bound (w : noiseInputs z i j S W) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (odd : Odd σ.L) (l : ℕ) (hl : l ≤ t.depth) :
    areaStage S i j (reachLeft t W l) (z.flow h first (vacuum b) l hl) ≤
      (∏ k ∈ range l, z.noiseRate k)^2 * areaStage S i j (reachLeft t W 0) (vacuum b) := by
  induction l with
  | zero => rw [Schedule.flow,areaStage.start first,range_zero,prod_empty,one_pow,one_mul]
  | succ l ih =>
    rw [prod_range_succ,mul_comm _ (z.noiseRate l),mul_pow,mul_assoc]
    exact (w.step h first odd l hl).trans
      (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hl)) (sq_nonneg _))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.noiseInputs.step
#print axioms XuGap.MagneticGrid.Centered.noiseInputs.bound
