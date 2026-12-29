import LocalSwitch
import ApartHeld

/-!
# All suffixes of the actual history, allowing each sampled arm to vary independently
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

open Matrix MeasureTheory Filter Topology
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ} {A : ℝ}
variable {i j : ℕ}

def leftRadius (t : PrimaryHistory) (A : ℝ) (i : ℕ) :=
  2*(t.side i:ℝ)⁻¹ + reserve t A i

theorem leftRadius_end (t : PrimaryHistory) (A : ℝ) :
    leftRadius t A t.depth = (2+3*A)/t.side t.depth := by
  simp [leftRadius,reserve,add_div,div_eq_mul_inv,add_mul]

theorem leftRadius_nn (a : 0 ≤ A) (t : PrimaryHistory) (i : ℕ) :
    0 ≤ leftRadius t A i := by
  unfold leftRadius reserve
  positivity

theorem short_step (h : TaylorHistory t σ) (a : 0 ≤ A) (p : i < t.depth) :
    nativeRadius t i + reachExtra t A i ≤ leftRadius t A (i+1) - leftRadius t A i := by
  unfold nativeRadius leftRadius
  linarith only [extra_step h a p]

theorem short_original (z : Schedule t σ) (h : TaylorHistory t σ)
    (odd : Odd σ.L) (a : 0 ≤ A) (i : ℕ) (hi : i < t.depth)
    (U : Config (t.side i)) (j : (z.draw i hi).P.label) (V : Config (t.side (i+1))) :
    inRange (z.initial h i hi U j V) (nativeRadius t i + reachExtra t A i) := by
  refine (z.local_layer h odd i hi _).reach.increase (le_add_of_nonneg_right ?_)
  unfold reachExtra
  positivity

inductive downstream (t : PrimaryHistory) (A : ℝ) :
    (i : ℕ) → Matrix (Slot (t.side t.depth)) (Slot (t.side i)) ℂ → Prop
  | point : downstream t A t.depth 1
  | step {i : ℕ} (p : i < t.depth)
      {M : Matrix (Slot (t.side t.depth)) (Slot (t.side (i+1))) ℂ}
      {B : Matrix (Slot (t.side (i+1))) (Slot (t.side i)) ℂ}
      (f : downstream t A (i+1) M) (g : inRange B (nativeRadius t i + reachExtra t A i)) :
      downstream t A i (M*B)

theorem downstream.bound (h : TaylorHistory t σ) (a : 0 ≤ A)
    {M : Matrix (Slot (t.side t.depth)) (Slot (t.side i)) ℂ} (g : downstream t A i M) :
    inRange M (leftRadius t A t.depth - leftRadius t A i) := by
  induction g with
  | point =>
    rw [sub_self]
    exact (rowEstimate.id _).reach
  | step p _ _ ih =>
    refine (ih.mul ‹inRange _ _›).increase ?_
    linarith only [short_step h a p]

theorem downstream.support (h : TaylorHistory t σ) (a : 0 ≤ A)
    {M : Matrix (Slot (t.side t.depth)) (Slot (t.side i)) ℂ} (g : downstream t A i M) :
    supported ((2+3*A)/t.side t.depth) (fun l => actColumn Mᴴ (fieldUnit l 0)) := by
  refine ((g.bound h a).increase ?_).applied
  rw [leftRadius_end]
  exact sub_le_self _ (leftRadius_nn a _ _)

theorem side_from_end (h : TaylorHistory t σ) (p : i ≤ t.depth) :
    t.side i = σ.L^(t.depth-i)*t.side t.depth := by
  induction p using Nat.decreasingInduction with
  | self => simp
  | of_succ i p ih =>
    rw [(h.estimates i p).side,ih,←mul_assoc,←pow_succ']
    congr 2
    omega

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.leftRadius_end
#print axioms XuGap.MagneticGrid.Centered.leftRadius_nn
#print axioms XuGap.MagneticGrid.Centered.short_step
#print axioms XuGap.MagneticGrid.Centered.short_original
#print axioms XuGap.MagneticGrid.Centered.downstream.bound
#print axioms XuGap.MagneticGrid.Centered.downstream.support
#print axioms XuGap.MagneticGrid.Centered.side_from_end

/-!
# Lower bound for the full length of any joining chain on the torus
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

open Matrix MeasureTheory Filter Topology
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ} {A : ℝ}
variable {i j : ℕ}

variable {d L k s : ℕ} {l : Fin 4 → RootColor n}

def distributed (d : ℕ) (l : Fin 4 → RootColor n) :=
  ∀ u v, u ≠ v → ¬reaches ((d:ℝ)/n) (l u).1 (l v).1

theorem wellPlaced.distributed [NeZero m] [NeZero n] {a b : FlatSite m}
    (w : wellPlaced d a b l) : distributed d l := by
  obtain ⟨p,q,r,s,t,u⟩ := w.2.2.2.2
  intro x y h v
  fin_cases x <;> fin_cases y <;> first
  | exact h rfl
  | exact p v
  | exact q v
  | exact r v
  | exact s v
  | exact t v
  | exact u v
  | exact p v.symm
  | exact q v.symm
  | exact r v.symm
  | exact s v.symm
  | exact t v.symm
  | exact u v.symm

inductive chainCost {m : ℕ} : Site m → Site m → ℕ → Prop
  | single {x y : Site m} {r : ℕ} (p : reaches ((r:ℝ)/m) x y) : chainCost x y r
  | glue {x y z : Site m} {r s : ℕ} (p : chainCost x y r) (q : chainCost y z s) :
      chainCost x z (r+s)

theorem chainCost.le {x y : Site m} (p : chainCost x y s) :
    reaches ((s:ℝ)/m) x y := by
  induction p with
  | single h => exact h
  | glue _ _ g h => rw [Nat.cast_add,add_div]; exact g.trans h

def meeting (l : Fin 4 → RootColor n) (A : ℝ) (L k s : ℕ) :=
  ∃ m : ℕ, m = L^k*n ∧ ∃ u v, u ≠ v ∧ ∃ x y : Site m,
    reaches ((2+3*A)/n) (l u).1 x ∧ reaches ((2+3*A)/n) (l v).1 y ∧ chainCost x y s

theorem meeting.long [NeZero n] (p : distributed d l) (window : 2*(2+3*A)+1 ≤ (d:ℝ))
    (b : 0 < L) (h : meeting l A L k s) : L^k < s := by
  obtain ⟨m,rfl,u,v,r,x,y,j,g,w⟩ := h
  by_contra! h
  apply p u v r
  refine ((j.trans w.le).trans g.symm).mono ?_
  have t : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have e : (s:ℝ)/(↑(L^k*n):ℝ) ≤ 1/(n:ℝ) := by
    rw [Nat.cast_mul,div_le_div_iff₀ (by positivity) t,one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) t.le
  refine (add_le_add (add_le_add le_rfl e) le_rfl).trans ?_
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [window]) t.le

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.wellPlaced.distributed
#print axioms XuGap.MagneticGrid.Centered.chainCost.le
#print axioms XuGap.MagneticGrid.Centered.meeting.long
