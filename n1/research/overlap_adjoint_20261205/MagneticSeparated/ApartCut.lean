import ApartLength

/-!
# Replacing the four isolated coefficients one at a time, with order and signs fixed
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

variable {X : Type} [SeminormedAddCommGroup X]
variable {r C M ε : ℝ}

abbrev fourMap (X : Type) [SeminormedAddCommGroup X] := X →+ X →+ X →+ X →+ ℂ

def evalFour (f : fourMap X) (x : Fin 4 → X) := f (x 0) (x 1) (x 2) (x 3)

theorem changeFour (f : fourMap X) (x y : Fin 4 → X) :
    evalFour f x - evalFour f y =
    f (x 0-y 0) (x 1) (x 2) (x 3) + f (y 0) (x 1-y 1) (x 2) (x 3) +
    f (y 0) (y 1) (x 2-y 2) (x 3) + f (y 0) (y 1) (y 2) (x 3-y 3) := by
  simp only [evalFour,map_sub,AddMonoidHom.sub_apply]
  abel

theorem four_bound (f : fourMap X) (x y : Fin 4 → X)
    (m : 0 ≤ M) (c : 0 ≤ C) (p : 0 ≤ ε)
    (b : ∀ i, ‖x i‖ ≤ C ∧ ‖y i‖ ≤ C ∧ ‖x i-y i‖ ≤ ε)
    (cap : ∀ x y z w, ‖f x y z w‖ ≤ M * ‖x‖ * ‖y‖ * ‖z‖ * ‖w‖) :
    ‖evalFour f x - evalFour f y‖ ≤ 4*M*C^3*ε := by
  have l (i) := (b i).1
  have a (i) := (b i).2.1
  have e (i) := (b i).2.2
  rw [changeFour]
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (cap _ _ _ _) (cap _ _ _ _))) (cap _ _ _ _))) (cap _ _ _ _)) ?_)
  have h : 4*M*C^3*ε = M*ε*C*C*C+M*C*ε*C*C+M*C*C*ε*C+M*C*C*C*ε := by ring
  rw [h]
  gcongr <;> first | exact l _ | exact a _ | exact e _

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.changeFour
#print axioms XuGap.MagneticGrid.Centered.four_bound

/-!
# A fixed intermediate scale needs only bounded four-linear evaluation and single-row convergence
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

variable {M Z C ε : ℝ} {h N d L : ℕ} {l : Fin 4 → RootColor n} {a b : ℂ}

structure separateAt (l : Fin 4 → RootColor n) (A : ℝ) (L N h : ℕ)
    (Z M C ε : ℝ) (a b : ℂ) where
  available : h ≤ N
  X : Type
  [nx : SeminormedAddCommGroup X]
  read : fourMap X
  first : Fin 4 → X
  second : Fin 4 → X
  bound : ∀ i, ‖first i‖ ≤ C ∧ ‖second i‖ ≤ C ∧ ‖first i-second i‖ ≤ ε
  eval : ∀ x y z w, ‖read x y z w‖ ≤ Z*C*‖x‖*‖y‖*‖z‖*‖w‖
  original : ℕ → ℂ
  changed : ℕ → ℂ
  start : original N = a ∧ changed N = b
  stop : original h = evalFour read first ∧ changed h = evalFour read second
  sum : ∀ k, h ≤ k → k < N →
    byLength l A L k (Z*M) (original (k+1)-original k) ∧
    byLength l A L k (Z*M) (changed (k+1)-changed k)

attribute [local instance] separateAt.nx

def highMargin (L h : ℕ) (M : ℝ) := M / (1-(L:ℝ)⁻¹) * ((L:ℝ)⁻¹)^h

theorem separateAt.estimate [NeZero n] (p : distributed d l) (window : 2*(2+3*A)+1 ≤ (d:ℝ))
    (u : 1 < L) (r : 0 ≤ Z) (m : 0 ≤ M) (c : 0 ≤ C) (e : 0 ≤ ε)
    (f : separateAt l A L N h Z M C ε a b) :
    ‖a-b‖ ≤ Z * (2 * highMargin L h M + 4*C^4*ε) := by
  have t := tail_bound p window u (mul_nonneg r m) f.original
    (fun k hk hN => (f.sum k hk hN).1) f.available
  have v := tail_bound p window u (mul_nonneg r m) f.changed
    (fun k hk hN => (f.sum k hk hN).2) f.available
  have g := four_bound f.read f.first f.second (mul_nonneg r c) c e f.bound f.eval
  rw [f.start.1,f.stop.1] at t
  rw [f.start.2,f.stop.2,norm_sub_rev] at v
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add t ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add g v))).trans_eq ?_)
  unfold highMargin
  ring

theorem choose_high (u : 1 < L) (M : ℝ) :
    ∀ᶠ h : ℕ in atTop, highMargin L h M ≤ 1/4 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (L:ℝ)⁻¹)
    (inverse_lt u)).const_mul (M/(1-(L:ℝ)⁻¹))
  rw [mul_zero] at t
  exact t.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))

theorem choose_low (c : 0 < C) : ∃ ε : ℝ, 0 < ε ∧ 4*C^4*ε ≤ 1/2 :=
  ⟨1/2/(4*C^4),by positivity,le_of_eq (by field_simp; ring)⟩

theorem separateAt.close [NeZero n] (p : distributed d l) (window : 2*(2+3*A)+1 ≤ (d:ℝ))
    (u : 1 < L) (r : 0 ≤ Z) (m : 0 ≤ M) (c : 0 ≤ C) (e : 0 ≤ ε)
    (hi : highMargin L h M ≤ 1/4) (lo : 4*C^4*ε ≤ 1/2)
    (f : separateAt l A L N h Z M C ε a b) : ‖a-b‖ ≤ Z := by
  exact (f.estimate p window u r m c e).trans (mul_le_of_le_one_right r (by linarith only [hi,lo]))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.separateAt.estimate
#print axioms XuGap.MagneticGrid.Centered.choose_high
#print axioms XuGap.MagneticGrid.Centered.choose_low
#print axioms XuGap.MagneticGrid.Centered.separateAt.close
