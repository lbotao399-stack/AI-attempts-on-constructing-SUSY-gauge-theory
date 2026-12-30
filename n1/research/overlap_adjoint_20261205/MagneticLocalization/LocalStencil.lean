import LocalTurn
import LocalBound

/-!
# Common transported spin and color frame on two nested placements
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
variable {x y f g u v w : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
variable [NeZero n] [NeZero m] [NeZero k]

def parentSite (n : ℕ) [NeZero n] (q : Placement m) (x : Site (n*m)) : Site n :=
  ((placed n m q).symm x).1

theorem parent_reach (a : Odd m) (q : Placement m) (x : Site (n*m)) :
    reaches (2*((n:ℝ)⁻¹-((n*m:ℕ):ℝ)⁻¹)) (parentSite n q x) x := by
  let E := placed n m q
  have p := four_radius a (E.symm x).1 q (E.symm x).2
  change reaches _ _ (E (E.symm x)) at p
  rwa [Equiv.apply_symm_apply] at p

omit [NeZero n] [NeZero m] in
theorem reaches.symm {d : ℝ} {x : Site n} {y : Site m} (h : reaches d x y) : reaches d y x := by
  obtain ⟨z,p⟩ := h
  have q := dist_nonneg.trans p
  refine ⟨-z,?_⟩
  rw [dist_pi_le_iff q] at p ⊢
  intro i
  rw [Real.dist_eq,shiftedPoint,Pi.neg_apply,Int.cast_neg,show
    unitSite x i + -(z i:ℝ) - unitSite y i = -(unitSite y i + (z i:ℝ) - unitSite x i) by ring,
    abs_neg,←Real.dist_eq]
  exact p i

def family (n : ℕ) [NeZero n] (q : Placement m) (r : Placement k) :=
  fun x : Site (n*m*k) => parentSite n q (parentSite (n*m) r x)

theorem family_reach (a : Odd m) (b : Odd k) (q : Placement m) (r : Placement k)
    (x : Site (n*m*k)) :
    reaches (2*((n:ℝ)⁻¹-((n*m*k:ℕ):ℝ)⁻¹)) (family n q r x) x := by
  refine ((parent_reach a q _).trans (parent_reach b r x)).mono ?_
  exact le_of_eq (by ring)

def gradeBy {α : Type} (f : Site n → α) (i : Slot n) :=
  (f i.1,decide (i.2.1 < 2))

def gather (q : Placement m) (P : Site n → Site m → SU2) :=
  tiles (placed n m q) P ((m:ℝ)^2)⁻¹

theorem gather_cost (q : Placement m) (P : Site n → Site m → SU2) : scaledRows (gather q P) 1 := by
  have h := tiles_gram (placed n m q) P ((m:ℝ)^2)⁻¹
  have p : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rwa [inv_pow,←pow_mul,show 2*2=4 by rfl,mul_inv_cancel₀ (by positivity)] at h

theorem gather_block {α : Type} (f : Site n → α) (q : Placement m) (P : Site n → Site m → SU2) :
    onBlocks (gradeBy f) (gradeBy (fun x => f (parentSite n q x))) (gather q P) := by
  intro i j h
  have e : i.1 = parentSite n q j.1 ∧ i.2.1 = j.2.1 := by
    by_contra a
    exact h (if_neg a)
  rw [gradeBy,gradeBy,e.1,e.2]

def commonFrame (q : Placement m) (r : Placement k)
    (P : Site n → Site m → SU2) (Q : Site (n*m) → Site k → SU2) :=
  (gather q P * gather r Q)ᴴ

theorem common_unit (q : Placement m) (r : Placement k)
    (P : Site n → Site m → SU2) (Q : Site (n*m) → Site k → SU2) :
    (commonFrame q r P Q)ᴴ * commonFrame q r P Q = 1 := by
  have e := scaledRows.product _ _ (gather_cost r Q) (gather_cost q P)
  rw [scaledRows,one_mul,Complex.ofReal_one,one_smul] at e
  rw [commonFrame,conjTranspose_conjTranspose,e]

theorem common_block (q : Placement m) (r : Placement k)
    (P : Site n → Site m → SU2) (Q : Site (n*m) → Site k → SU2) :
    onBlocks (gradeBy (family n q r)) (gradeBy id) (commonFrame q r P Q) :=
  ((gather_block id q P).mul (gather_block (parentSite n q) r Q)).adjoint

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.parent_reach
#print axioms XuGap.MagneticGrid.Centered.reaches.symm
#print axioms XuGap.MagneticGrid.Centered.family_reach
#print axioms XuGap.MagneticGrid.Centered.gather_cost
#print axioms XuGap.MagneticGrid.Centered.gather_block
#print axioms XuGap.MagneticGrid.Centered.common_unit
#print axioms XuGap.MagneticGrid.Centered.common_block

/-!
# Local exact isometry for the sampled guard, with actual intervening frames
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
variable {x y f g u v w : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (SU2)

theorem onBlocks.enclosed {α : Type} {f : Site n → α} {A : Op n} {d : ℝ}
    (p : onBlocks (gradeBy f) (gradeBy f) A)
    (q : ∀ x y, f x = f y → reaches d x y) : inRange A d := by
  intro i j e
  have a := p i j e
  simp only [gradeBy,Prod.mk.injEq,decide_eq_decide] at a
  exact ⟨q _ _ a.1,a.2.mp⟩

theorem onBlocks.local_matrix {A : Op n} (p : onBlocks (gradeBy id) (gradeBy id) A) :
    inRange A 0 := p.enclosed fun x y e => by
  change x=y at e
  subst y
  exact reaches.self x

variable [NeZero n] [NeZero m] [NeZero k]

theorem same_cube (a : Odd m) (b : Odd k) (q : Placement m) (r : Placement k)
    (x y : Site (n*m*k)) (e : family n q r x = family n q r y) :
    reaches (4*(m:ℝ)/(↑(n*m):ℝ)) x y := by
  have t := (family_reach a b q r x).symm
  rw [e] at t
  refine (t.trans (family_reach a b q r y)).mono ?_
  have v : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Nat.cast_mul n m,mul_div_mul_right _ _ v,div_eq_mul_inv]
  linarith only [show 0 ≤ (↑(n*m*k):ℝ)⁻¹ by positivity]

structure stencil (n : ℕ) [NeZero n] (q : Placement m) (r : Placement k) where
  P : Site n → Site m → SU2
  Q : Site (n*m) → Site k → SU2
  X : Matrix (Slot (n*m*k)) (Slot n) ℂ
  holds : onBlocks (gradeBy (family n q r)) (gradeBy id) X

variable {q : Placement m} {r : Placement k}

def stencil.matrix (p : stencil n q r) :=
  correctFine (commonFrame q r p.P p.Q) p.X

theorem stencil.unitary (p : stencil n q r) : scaledRows p.matrix 1 :=
  correctFine.unit _ _

theorem stencil.near (p : stencil n q r) (a : Odd m) (b : Odd k) :
    inRange p.matrix (4*(m:ℝ)/(↑(n*m):ℝ)) :=
  ((common_block q r p.P p.Q).correctFine p.holds).enclosed (same_cube a b q r)

theorem stencil.constant (p : stencil n q r)
    (h : ∃ Y : Op n, p.X = commonFrame q r p.P p.Q * Y) : p.matrix = 1 := by
  obtain ⟨Y,e⟩ := h
  rw [matrix,e,constant_fixed (common_unit _ _ _ _)]

theorem stencil.correction (p : stencil n q r) :
    let J := commonFrame q r p.P p.Q
    let Δ := centerBlock J p.X
    (1-rotateBlock J Δ) * (p.matrixᴴ * J-J) = Δ :=
  correctFine.direction (common_unit _ _ _ _) _

theorem corrected_average {α : Type} [Fintype α] [Nonempty α]
    (a : Odd m) (b : Odd k) (z : ℝ) (U : Config (n*m*k))
    (D : Op (n*m)) (f : α → Placement m) (p : ∀ r : Placement k, ∀ i, stencil n (f i) r)
    {s : ℝ} (hs : 0 ≤ s) (norm : scaledRows D s) (diagonal : onBlocks (gradeBy id) (gradeBy id) D) :
    rowEstimate (revised z U D (fun r i => (p r i).matrix))
      (2*((↑(n*m):ℝ)⁻¹-(↑(n*m*k):ℝ)⁻¹)+4*(m:ℝ)/(↑(n*m):ℝ)) (s*Real.exp z/k) :=
  revised_bound b z U D _ hs norm diagonal.local_matrix
    (fun r i => (p r i).unitary) (fun r i => (p r i).near a b)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.onBlocks.enclosed
#print axioms XuGap.MagneticGrid.Centered.onBlocks.local_matrix
#print axioms XuGap.MagneticGrid.Centered.same_cube
#print axioms XuGap.MagneticGrid.Centered.stencil.unitary
#print axioms XuGap.MagneticGrid.Centered.stencil.near
#print axioms XuGap.MagneticGrid.Centered.stencil.constant
#print axioms XuGap.MagneticGrid.Centered.stencil.correction
#print axioms XuGap.MagneticGrid.Centered.corrected_average

/-!
# The fitted and rotated choices, including an arbitrary chiral matching matrix at a site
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
variable {x y f g u v w : Fields n}

open Matrix
variable {t : PrimaryHistory} {σ : HistoryScale}

inductive sampled : {n m : ℕ} → Matrix (Slot m) (Slot n) ℂ → ℝ → ℝ → Prop
  | original {n m : ℕ} [NeZero n] [NeZero m] (a : Odd m)
      (z : ℝ) (U : Config (n*m)) :
      sampled (smoothRows n m z U) 0 (Real.exp z/m)
  | turned {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
      {α : Type} [Fintype α] [Nonempty α] (a : Odd m) (b : Odd k)
      (z : ℝ) (U : Config (n*m*k)) (D : Op (n*m))
      (f : α → Placement m) (w : ∀ r : Placement k, ∀ i, stencil n (f i) r)
      {s : ℝ} (hs : 0 ≤ s) (q : scaledRows D s) (g : onBlocks (gradeBy id) (gradeBy id) D) :
      sampled (revised z U D fun r i => (w r i).matrix) (4*(m:ℝ)) (s*Real.exp z/k)
  | matched {n m : ℕ} {x r s : ℝ} {A : Matrix (Slot m) (Slot n) ℂ}
      (base : sampled A x r) (D : Op m)
      (p : 0 ≤ s) (q : onBlocks (gradeBy id) (gradeBy id) D)
      (norm : ∀ u : Fields m, ‖actColumn Dᴴ u‖^2 ≤ s*‖u‖^2) : sampled (D*A) x (s*r)

theorem sampled.bound {A : Matrix (Slot m) (Slot n) ℂ} {x r : ℝ} (a : sampled A x r) :
    rowEstimate A (2*((m:ℝ)⁻¹-(n:ℝ)⁻¹)+x/m) r := by
  induction a with
  | original a z U => rw [zero_div,add_zero]; exact smooth_estimate a z U
  | turned a b z U D f w hs q g => exact corrected_average a b z U D f w hs q g
  | matched _ D p q norm ih =>
    have l := rowEstimate.mk q.local_matrix p norm
    simpa only [zero_add] using l.mul ih

theorem Schedule.sampled_layer (z : Schedule t σ) (h : TaylorHistory t σ)
    (a : Odd σ.L) (i : ℕ) (hi : i < t.depth) (U : Config (t.side i)) :
    sampled ((z.layer h i hi).S U) 0 (Real.exp (z.wave i) / σ.L) := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  suffices ∀ n m : ℕ, ∀ [NeZero n] [NeZero m], ∀ e : n=m*σ.L, ∀ W : Config n,
    sampled ((Layer.smooth n m σ.L e (z.wave i) (z.cap i hi)).S W)
      0 (Real.exp (z.wave i)/σ.L) by
    exact this _ _ _ U
  intro n m _ _ e W
  subst n
  exact sampled.original a _ _

variable {z : Schedule t σ} {A : ℝ} {s : ℕ → ℝ} {R : factors z}

def placements (R : factors z) (A : ℝ) (s : ℕ → ℝ) :=
  ∀ i hi U a V, ∃ x : ℝ, x ≤ A * (↑(t.depth-i):ℝ) ∧ sampled (R i hi U a V) x (s i)

theorem placements.local_steps (p : placements R A s) : localFactors R A s := by
  intro i hi U a V
  obtain ⟨x,e,b⟩ := p i hi U a V
  exact b.bound.adjust (add_le_add le_rfl (div_le_div_of_nonneg_right e (by positivity))) le_rfl

theorem Schedule.unmodified (z : Schedule t σ) (h : TaylorHistory t σ) (a : Odd σ.L) :
    placements (z.initial h) 0 (fun i => Real.exp (z.wave i)/σ.L) :=
  fun i hi _ _ _ => ⟨0,by simp,z.sampled_layer h a i hi _⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.sampled.bound
#print axioms XuGap.MagneticGrid.Centered.Schedule.sampled_layer
#print axioms XuGap.MagneticGrid.Centered.placements.local_steps
#print axioms XuGap.MagneticGrid.Centered.Schedule.unmodified
