import RootedHistory
import XuGap.NativeStationaryInheritanceWeight947
import XuGap.NativeStationaryInheritanceSum947
import XuGap.NativeStationaryWindingReserve947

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
## Periodic maximum distance on the original site torus
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

theorem box_exists (x y : Site n) :
    ∃ d : ℕ, ∃ z : Index, torusShift n x z = y ∧ ∀ i, (z i).natAbs ≤ d := by
  obtain ⟨z,h⟩ := torusShift_onto n x y
  exact ⟨Finset.univ.sup (fun i => (z i).natAbs),z,h,
    fun i => Finset.le_sup (f:=fun j => (z j).natAbs) (Finset.mem_univ i)⟩

def boxDist (x y : Site n) : ℕ := by
  classical
  exact Nat.find (box_exists x y)

theorem box_rep (x y : Site n) :
    ∃ z : Index, torusShift n x z = y ∧ ∀ i, (z i).natAbs ≤ boxDist x y := by
  classical
  exact Nat.find_spec (box_exists x y)

theorem box_upper {x y : Site n} (z : Index) (h : torusShift n x z = y)
    (b : ∀ i, (z i).natAbs ≤ k) : boxDist x y ≤ k := by
  classical
  exact Nat.find_min' (box_exists x y) ⟨z,h,b⟩

theorem box_self (x : Site n) : boxDist x x = 0 :=
  Nat.eq_zero_of_le_zero (box_upper 0 (torusShift_zero n x) (by simp))

theorem box_side (x y : Site n) : boxDist x y ≤ n := by
  refine box_upper (fun i => ((y i-x i).val:ℤ)) ?_ (fun i => ?_)
  · funext i
    simp [torusShift,ZMod.natCast_zmod_val]
  simpa only [Int.natAbs_natCast] using (ZMod.val_lt (y i-x i)).le

theorem box_symm (x y : Site n) : boxDist x y = boxDist y x := by
  suffices ∀ u v : Site n, boxDist v u ≤ boxDist u v from le_antisymm (this y x) (this x y)
  intro u v
  obtain ⟨z,h,b⟩ := box_rep u v
  refine box_upper (-z) ?_ (by simpa using b)
  rw [←h,torusShift_add,add_neg_cancel,torusShift_zero]

theorem box_tri (x y z : Site n) : boxDist x z ≤ boxDist x y + boxDist y z := by
  obtain ⟨u,r,e⟩ := box_rep x y
  obtain ⟨v,s,f⟩ := box_rep y z
  apply box_upper (u+v) (by rw [←torusShift_add,r,s])
  exact fun i => (Int.natAbs_add_le (u i) (v i)).trans (Nat.add_le_add (e i) (f i))
end

/-!
## Exact block parents, representative shifts and centered offsets
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

omit [NeZero m] [NeZero n] in
theorem divide_period (l : 0 < L) (h : m = L*n) (x y : ℤ)
    (e : (x : ZMod m) = (y : ZMod m)) :
    ((x/(L:ℤ) : ℤ) : ZMod n) = ((y/(L:ℤ) : ℤ) : ZMod n) := by
  obtain ⟨q,r⟩ := ((ZMod.intCast_eq_intCast_iff x y m).mp e).dvd
  rw [h,Nat.cast_mul] at r
  rw [show y = x + (L:ℤ)*(n*q) by linarith only [r,mul_assoc (L:ℤ) n q],
    Int.add_mul_ediv_left _ _ (by positivity)]
  simp

theorem divide_step (l : 0 < L) (x z : ℤ) :
    L * ((x+z)/(L:ℤ)-x/L).natAbs ≤ z.natAbs + L := by
  have h : (0:ℤ) < L := by positivity
  have b := Int.ediv_add_emod (x+z) L
  have c := Int.ediv_add_emod x L
  have e : 0 ≤ (x+z) % (L:ℤ) := Int.emod_nonneg _ h.ne'
  have f : 0 ≤ x % (L:ℤ) := Int.emod_nonneg _ h.ne'
  have g := Int.emod_lt_of_pos (x+z) h
  have j := Int.emod_lt_of_pos x h
  zify
  conv_lhs =>
    lhs
    rw [←abs_of_pos h]
  rw [←abs_mul,abs_le]
  constructor <;> linarith only [b,c,e,f,g,j,le_abs_self z,neg_le_abs z,mul_sub (L:ℤ)
    ((x+z)/L) (x/L)]

omit [NeZero m] in
def blockParent (L n : ℕ) (s : Index) (x : Site m) : Site n :=
  fun i => (((((x i).val:ℤ) + s i)/(L:ℤ) : ℤ) : ZMod n)

omit [NeZero n] in
theorem blockParent_shift (l : 0 < L) (h : m = L*n) (s z : Index) (x : Site m) :
    torusShift n (blockParent L n s x)
        (fun i => (((x i).val:ℤ) + s i + z i)/(L:ℤ) - (((x i).val:ℤ) + s i)/L) =
      blockParent L n s (torusShift m x z) := by
  funext i
  simp only [torusShift,blockParent,Int.cast_sub,add_sub_cancel]
  apply divide_period l h
  simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
  ring
end

/-!
## One parent displacement per label including periodic ties
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

theorem box_parent_nat (l : 0 < L) (h : m = L*n) (s : Index) (x y : Site m) :
    L * boxDist (blockParent L n s x) (blockParent L n s y) ≤ boxDist x y + L := by
  obtain ⟨z,e,b⟩ := box_rep x y
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le l]
  refine box_upper _ ((blockParent_shift l h s z x).trans (congrArg (blockParent L n s) e)) ?_
  intro i
  rw [Nat.le_div_iff_mul_le l,Nat.mul_comm]
  exact (divide_step l _ (z i)).trans (Nat.add_le_add_right (b i) L)

theorem box_parent (l : 0 < L) (h : m = L*n) (s : Index)
    (x y : Site m) (u v : Site n) :
    (boxDist u v : ℝ) ≤ (boxDist x y : ℝ)/L + 1 +
        boxDist u (blockParent L n s x) + boxDist v (blockParent L n s y) := by
  have a : (boxDist (blockParent L n s x) (blockParent L n s y) : ℝ) ≤
      (boxDist x y : ℝ)/L + 1 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    have c : (L:ℝ)*boxDist (blockParent L n s x) (blockParent L n s y) ≤
        (boxDist x y : ℝ)+L := by exact_mod_cast box_parent_nat l h s x y
    linarith
  have b := box_tri u (blockParent L n s x) v
  have c := box_tri (blockParent L n s x) (blockParent L n s y) v
  rw [box_symm (blockParent L n s y) v] at c
  have e : boxDist u v ≤ boxDist u (blockParent L n s x) +
      (boxDist (blockParent L n s x) (blockParent L n s y) + boxDist v (blockParent L n s y)) :=
    b.trans (Nat.add_le_add_left c _)
  exact (show (boxDist u v : ℝ) ≤ _ from Nat.cast_le.mpr e).trans (by push_cast; linarith)

def LoopSlot.site : LoopSlot n → Site n
  | .localSquare x p _ _ _ _ => neutralSite n (endSite p x)
  | .winding x p _ _ => neutralSite n (endSite p x)

def LoopSlot.radius (u : Site n) (t : LoopSlot n) :=
  if t.long then n else boxDist u t.site

theorem loop_side (u : Site n) (t : LoopSlot n) : t.radius u ≤ n := by
  rw [LoopSlot.radius]
  split
  · exact le_rfl
  exact box_side _ _
end

/-!
## The length of ordered curvature marks from their actual rooted paths
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947
variable {Q : Type*} [Fintype Q]

def chainRadius (x y : Site n) (t : Fin k → LoopSlot n) : ℕ :=
  boxDist x y + ∑ i, (t i).radius x

theorem chain_side (x y : Site n) (t : Fin k → LoopSlot n) (d : k ≤ 2) :
    chainRadius x y t ≤ 3*n := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (f:=fun i => (t i).radius x) (g:=fun _ => n) (fun i _ => loop_side _ _)
  have e := Nat.mul_le_mul_right n d
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  unfold chainRadius
  have := box_side x y
  omega

theorem chain_wind (x y : Site n) (t : Fin k → LoopSlot n)
    (w : ∃ i, (t i).long = true) : n ≤ chainRadius x y t := by
  obtain ⟨i,e⟩ := w
  have h := Finset.single_le_sum (f:=fun j => (t j).radius x)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  dsimp only at h
  rw [show (t i).radius x = n by simp [LoopSlot.radius,e]] at h
  exact h.trans (Nat.le_add_left _ _)

theorem chain_short (x y : Site n) (t : Fin k → LoopSlot n)
    (h : ∀ i, (t i).long = false) :
    (chainRadius x y t:ℝ) = (boxDist x y : ℝ) + ∑ i, (boxDist x (t i).site:ℝ) := by
  simp only [chainRadius,LoopSlot.radius,h,Bool.false_eq_true,↓reduceIte,
    Nat.cast_add,Nat.cast_sum]

theorem chain_join (i j : FullIndex n) (t : Fin k → LoopSlot n) (v : RootedTerm n)
    (h : v.radius = chainRadius i.1 j.1 t) : joins i j v := by
  obtain ⟨z,e,b⟩ := box_rep i.1 j.1
  exact ⟨z,e,fun k => (b k).trans (by rw [h]; exact Nat.le_add_right _ _)⟩

theorem chain_parent (l : 0 < L) (h : m = L*n) (s : Index)
    (x y : Site m) (u v : Site n) (t : Fin k → LoopSlot m) (T : Fin k → LoopSlot n)
    (p : ∀ i, (t i).long = false) (q : ∀ i, (T i).long = false) :
    (chainRadius u v T : ℝ) ≤ (chainRadius x y t : ℝ)/L+(k+1:ℝ)+
      ((k+1:ℕ):ℝ)*boxDist u (blockParent L n s x) + boxDist v (blockParent L n s y) +
      ∑ i, (boxDist (T i).site (blockParent L n s (t i).site) : ℝ) := by
  rw [chain_short _ _ _ p,chain_short _ _ _ q]
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    box_parent l h s x (t i).site u (T i).site
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.sum_div] at b
  rw [add_div]
  push_cast
  linarith only [b,box_parent l h s x y u v]
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.box_exists
#print axioms XuGap.MagneticGrid.box_rep
#print axioms XuGap.MagneticGrid.box_upper
#print axioms XuGap.MagneticGrid.box_self
#print axioms XuGap.MagneticGrid.box_side
#print axioms XuGap.MagneticGrid.box_symm
#print axioms XuGap.MagneticGrid.box_tri
#print axioms XuGap.MagneticGrid.divide_period
#print axioms XuGap.MagneticGrid.divide_step
#print axioms XuGap.MagneticGrid.blockParent_shift
#print axioms XuGap.MagneticGrid.box_parent_nat
#print axioms XuGap.MagneticGrid.box_parent
#print axioms XuGap.MagneticGrid.loop_side
#print axioms XuGap.MagneticGrid.chain_side
#print axioms XuGap.MagneticGrid.chain_wind
#print axioms XuGap.MagneticGrid.chain_short
#print axioms XuGap.MagneticGrid.chain_join
#print axioms XuGap.MagneticGrid.chain_parent
