import LocalFour

/-!
# Exact identification of the original real pulled row with the adjoint action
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
variable {A : Matrix (Slot m) (Slot n) ℂ}

theorem spinRows.column (a : spinRows A) (p : RootColor m → ℝ) (s : Fin 4) :
    actColumn Aᴴ (waveField p s) = waveField (carry A p) s := by
  apply (flatten n).injective
  funext j
  obtain ⟨x,t,k⟩ := j
  rw [actColumn,LinearEquiv.apply_symm_apply,mulVec,dotProduct]
  change _ = waveField (carry A p) s x k t
  rw [wave_slot,Fintype.sum_prod_type]
  have b (y : Site m) (r : Fin 4) (l : Fin 3) :
      Aᴴ (x,t,k) (y,r,l) * flatten m (waveField p s) (y,r,l) =
        if r=s then if t=s then ((p (y,l) * colorRow A (y,l) (x,k) : ℝ):ℂ) else 0 else 0 := by
    change _ * waveField p s y l r = _
    rw [conjTranspose_apply,wave_slot,a (y,l) (x,k)]
    by_cases e : r = s
    · subst r
      by_cases g : t=s
      · subst t
        simp [mul_comm]
      simp [g,Ne.symm g]
    simp [e]
  simp_rw [Fintype.sum_prod_type,b]
  by_cases q : t=s
  · simp [q,carry,Fintype.sum_prod_type]
  simp [q]

theorem field_plus (i : RootColor m) : fieldUnit i 0 ∈ physicalPlus m := by
  rw [←point_field]
  exact wave_plus _

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.spinRows.column
#print axioms XuGap.MagneticGrid.Centered.field_plus

/-!
# Ordered rectangular products on each draw of the original history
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
abbrev record (H : Paths n m) :=
  Config m → H.past → Matrix (Slot m) (Slot n) ℂ

def record.start (e : m = n) : record (Paths.start e) := by
  subst m
  exact fun _ _ => 1

def record.next {H : Paths n m} (P : record H) (d : Draw m k) (D : Layer m k)
    (R : Config m → d.P.label → Config k → Matrix (Slot k) (Slot m) ℂ) :
    record (H.join d D) :=
  fun V a => R a.1 a.2.1 V * P a.1 a.2.2

def record.move {H : Paths n m} (P : record H) (e : m = k) : record (H.move e) := by
  subst k
  exact P

def correct {H : Paths n m} (P : record H) :=
  ∀ V a p s, actColumn (P V a)ᴴ (waveField p s) = waveField (H.back V a p) s

def paidRows {H : Paths n m} (P : record H) (d r : ℝ) :=
  ∀ V a, rowEstimate (P V a) d r

theorem correct.start (e : m = n) : correct (record.start e) := by
  subst m
  intro V a p s
  change actColumn (1:Op n)ᴴ (waveField p s) = waveField p s
  rw [conjTranspose_one,column_self]

theorem correct.next {H : Paths n m} {P : record H} (p : correct P)
    (d : Draw m k) (D : Layer m k) (e : ∀ U, spinRows (D.S U)) :
    correct (record.next P d D (fun U t V => D.S (d.input t (U,V)))) := by
  intro V a x s
  change actColumn (D.S (d.input a.2.1 (a.1,V)) * P a.1 a.2.2)ᴴ (waveField x s) =
    waveField (H.back a.1 a.2.2 (carry (D.S (d.input a.2.1 (a.1,V))) x)) s
  rw [conjTranspose_mul,column_comp,(e _).column,p]

theorem correct.move {H : Paths n m} {P : record H} (p : correct P) (e : m = k) :
    correct (record.move P e) := by
  subst k
  exact p

theorem correct.rows {H : Paths n m} {P : record H} (p : correct P) (V : Config m)
    (a : H.past) (i : RootColor m) :
    H.rows V a i = actColumn (P V a)ᴴ (fieldUnit i 0) := by
  rw [Paths.rows,←p,point_field]

theorem paidRows.start (e : m = n) : paidRows (record.start e) 0 1 := by
  subst m
  exact fun _ _ => rowEstimate.id n

theorem paidRows.next {H : Paths n m} {P : record H} {x y r s : ℝ} (p : paidRows P x r)
    (d : Draw m k) (D : Layer m k)
    (R : Config m → d.P.label → Config k → Matrix (Slot k) (Slot m) ℂ)
    (q : ∀ U a V, rowEstimate (R U a V) y s) :
    paidRows (record.next P d D R) (x+y) (r*s) := by
  rw [add_comm,mul_comm]
  exact fun V a => (q a.1 a.2.1 V).mul (p a.1 a.2.2)

theorem paidRows.move {H : Paths n m} {P : record H} {x r : ℝ} (p : paidRows P x r)
    (e : m = k) : paidRows (record.move P e) x r := by
  subst k
  exact p

theorem paidRows.adjust {H : Paths n m} {P : record H} {x y r s : ℝ}
    (p : paidRows P x r) (a : x ≤ y) (b : r ≤ s) : paidRows P y s :=
  fun V z => (p V z).adjust a b

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.correct.start
#print axioms XuGap.MagneticGrid.Centered.correct.next
#print axioms XuGap.MagneticGrid.Centered.correct.move
#print axioms XuGap.MagneticGrid.Centered.correct.rows
#print axioms XuGap.MagneticGrid.Centered.paidRows.start
#print axioms XuGap.MagneticGrid.Centered.paidRows.next
#print axioms XuGap.MagneticGrid.Centered.paidRows.move
#print axioms XuGap.MagneticGrid.Centered.paidRows.adjust

/-!
# Full history matrix product and original spin identification at every level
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

abbrev factors (z : Schedule t σ) :=
  ∀ i, ∀ hi : i < t.depth, Config (t.side i) → (z.draw i hi).P.label →
    Config (t.side (i+1)) → Matrix (Slot (t.side (i+1))) (Slot (t.side i)) ℂ

def Schedule.initial (z : Schedule t σ) (h : TaylorHistory t σ) : factors z :=
  fun i hi U a V => (z.layer h i hi).S ((z.draw i hi).input a (U,V))

def Schedule.prodAt (z : Schedule t σ) (h : TaylorHistory t σ) (first : t.side 0 = n)
    (R : factors z) : (i : ℕ) → (hi : i ≤ t.depth) → record (z.pathsAt h first i hi)
  | 0,_ => record.start first
  | i+1,hl => record.next (z.prodAt h first R i (Nat.le_of_succ_le hl))
      (z.draw i hl) (z.layer h i hl) (R i hl)

def Schedule.product (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m) (R : factors z) :
    record (z.paths h first side) :=
  record.move (z.prodAt h first R t.depth le_rfl) side

variable (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m)

theorem Schedule.initial_prod (l : ℕ) (hl : l ≤ t.depth) :
    correct (z.prodAt h first (z.initial h) l hl) := by
  induction l with
  | zero => rw [prodAt]; exact correct.start first
  | succ i ih =>
    rw [prodAt]
    exact (ih _).next _ _ (z.spin h i hl)

theorem Schedule.initial_rows (V : Config m) (a : (z.paths h first side).past) (i : RootColor m) :
    (z.paths h first side).rows V a i =
    actColumn (z.product h first side (z.initial h) V a)ᴴ (fieldUnit i 0) :=
  ((z.initial_prod h first t.depth le_rfl).move side).rows V a i

theorem Schedule.partial_cost (R : factors z) (d r : ℕ → ℝ)
    (q : ∀ i hi U a V, rowEstimate (R i hi U a V) (d i) (r i))
    (l : ℕ) (hl : l ≤ t.depth) :
    paidRows (z.prodAt h first R l hl) (∑ i ∈ range l, d i) (∏ i ∈ range l, r i) := by
  induction l with
  | zero =>
    rw [prodAt,range_zero,sum_empty,prod_empty]
    exact paidRows.start _
  | succ i ih =>
    rw [prodAt,sum_range_succ,prod_range_succ]
    exact (ih _).next _ _ _ (q i hl)

theorem Schedule.product_cost (R : factors z) (d r : ℕ → ℝ)
    (q : ∀ i hi U a V, rowEstimate (R i hi U a V) (d i) (r i)) :
    paidRows (z.product h first side R) (∑ i ∈ range t.depth, d i)
      (∏ i ∈ range t.depth, r i) :=
  (z.partial_cost h first R d r q t.depth le_rfl).move side

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.initial_prod
#print axioms XuGap.MagneticGrid.Centered.Schedule.initial_rows
#print axioms XuGap.MagneticGrid.Centered.Schedule.partial_cost
#print axioms XuGap.MagneticGrid.Centered.Schedule.product_cost
