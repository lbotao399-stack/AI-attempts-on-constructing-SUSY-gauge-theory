import LocalBounds.TimeSites

/-!
Time-line polynomials on the original smooth domain, with the common
localization region and the parity tracked through sums and products.
Both the grading sign and reversal of the order are kept explicit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}


inductive Compose.LinePoly (F : PointFamily m Λ) (g : Generators m)
    (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re) (O : Set Spacetime) : Bool → Ops D → Prop where
  | read (a : Λ) (x : Spacetime) (f : TimeTest)
      (inside : ∀ t, f t ≠ 0 → x + t • basis 0 ∈ O) :
      LinePoly F g pos O (F.parity a) (lineOperator g pos (F.point a) f x)
  | zero (p : Bool) : LinePoly F g pos O p 0
  | add {p : Bool} {A B : Ops D} :
      LinePoly F g pos O p A → LinePoly F g pos O p B → LinePoly F g pos O p (A+B)
  | scale (c : ℂ) {p : Bool} {A : Ops D} :
      LinePoly F g pos O p A → LinePoly F g pos O p (c • A)
  | prod {p q : Bool} {A B : Ops D} :
      LinePoly F g pos O p A → LinePoly F g pos O q B → LinePoly F g pos O (xor p q) (A*B)

theorem Compose.line_sum {ι : Type*} (I : Finset ι) {X : ι → Ops D}
    (h : ∀ i ∈ I, LinePoly F g pos O p (X i)) :
    LinePoly F g pos O p (∑ i ∈ I, X i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using LinePoly.zero (O:=O) (F:=F) (g:=g) (pos:=pos) p
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self i I)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace H] in
theorem Compose.ops_dagger_smul (c : ℂ) (A : Ops D) :
    (c • A).dagger = conj c • A.dagger := by
  apply Subtype.ext
  apply (c • A).pair.unique
  intro x y
  change ⟪c • A.act x,y⟫_ℂ = ⟪x,conj c • A.dagger.act y⟫_ℂ
  rw [inner_smul_left,inner_smul_right,A.pair]

theorem Compose.line_dagger (F : PointFamily m Λ) (a : Λ) (x : Spacetime) (f : TimeTest) :
    (lineOperator g pos (F.point a) f x).dagger =
      lineOperator g pos (F.point (F.dual a)) (Chart.conjugateTest f) x := by
  apply Subtype.ext
  exact (lineOperator g pos (F.point a) f x).pair.unique
    (Chart.pair (Chart.line x) g pos (F.conjugate a) f)

theorem Compose.poly_dagger (h : LinePoly F g pos O p A) :
    LinePoly F g pos O p A.dagger := by
  induction h with
  | read a x f hi =>
    rw [line_dagger]
    have h := LinePoly.read (F:=F) (g:=g) (pos:=pos) (O:=O) (F.dual a) x (Chart.conjugateTest f)
      (by
        intro t ht
        apply hi t
        intro hz
        exact ht (by rw [Chart.conjugate_value,hz,map_zero]))
    rwa [F.parity_dual] at h
  | zero p =>
    rw [show (0 : Ops D).dagger = 0 from map_zero Ops.starRead]
    exact .zero _
  | @add p A B _ _ ha hb =>
    rw [show (A+B).dagger = A.dagger+B.dagger from map_add Ops.starRead A B]
    exact .add ha hb
  | scale c _ h =>
    rw [ops_dagger_smul]
    exact .scale _ h
  | @prod p q A B _ _ ha hb =>
    rw [Ops.reverse,show xor p q = xor q p by cases p <;> cases q <;> rfl]
    exact .prod hb ha

#print axioms XuGap.Compose.line_sum
#print axioms XuGap.Compose.ops_dagger_smul
#print axioms XuGap.Compose.line_dagger
#print axioms XuGap.Compose.poly_dagger
end XuGap
