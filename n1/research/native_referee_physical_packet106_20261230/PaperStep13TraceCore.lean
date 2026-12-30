import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Step 13: exact all-level scalar shooting algebra for a single
prepared physical map, including the actual author's doubled raw
lattice integral. This file does NOT prove the analytic majorants
of the prepared return; those are explicit premises. -/

noncomputable section
open Set
open scoped BigOperators

namespace Paper.Step13TraceCore

/-- Literal original Trajectory (4) scalar vector, specialized to
author's source calculator below. -/
abbrev Trial (k : ℕ) := Fin (k+1) → ℂ
def centers (x:ℂ) (m:ℕ→ℂ) (s:ℕ):ℂ := x-∑ j∈Finset.range s,m j
def phi {k:ℕ} (c:Trial k) (δ:ℂ) (Δ:Trial k→ℕ→ℂ) (b:Trial k):Trial k :=
  fun s=>c s+δ+∑ j∈Finset.range s.val,Δ b j

theorem scalar_adjacent {k:ℕ} (x:ℂ) (m:ℕ→ℂ) (δ:ℂ)
    (Δ:Trial k→ℕ→ℂ) (b:Trial k)
    (h:phi (fun s=>centers x m s.val) δ Δ b=b) (j:Fin k) :
    b j.castSucc=b j.succ+m j.val-Δ b j.val := by
  have e:=congrFun h j.castSucc
  have f:=congrFun h j.succ
  simp only [phi,centers,Fin.val_succ,Finset.sum_range_succ] at e f
  change x-(∑ l∈Finset.range j.val,m l)+δ+∑ l∈Finset.range j.val,Δ b l=b j.castSucc at e
  rw [←e,←f]
  abel

/-- A deterministic trial calculator on the true actual physical
prepared arrays. Each returned beta is the output of this very step,
not a separate independently selectable correction. -/
structure PreparedReturn (k : ℕ) where
  State : Fin (k+1) → Type
  startup : ℂ → State (Fin.last k)
  startupScalar : ℂ → ℂ
  step : (j : Fin k) → ℂ → State j.succ → ℂ × ℂ × State j.castSucc

def arrays {k : ℕ} (R : PreparedReturn k) (b : Trial k) :
    (s : Fin (k+1)) → R.State s :=
  Fin.reverseInduction (R.startup (b (Fin.last k)))
    (fun j a => (R.step j (b j.succ) a).2.2)

@[simp] theorem arrays_last {k : ℕ} (R : PreparedReturn k) (b : Trial k) :
    arrays R b (Fin.last k)=R.startup (b (Fin.last k)) := by
  simp [arrays]

@[simp] theorem arrays_step {k : ℕ} (R : PreparedReturn k) (b : Trial k)
    (j : Fin k) :
    arrays R b j.castSucc=(R.step j (b j.succ) (arrays R b j.succ)).2.2 := by
  simp [arrays]

/-- Actual correction of the original trial: the mismatch is computed
using the returned coupling of the prepared physical map. -/
def discrepancy {k : ℕ} (R : PreparedReturn k) (m : ℕ → ℂ)
    (b : Trial k) (j : ℕ) : ℂ :=
  if h : j<k then
    b (Fin.succ ⟨j,h⟩)+m j-(R.step ⟨j,h⟩ (b (Fin.succ ⟨j,h⟩))
      (arrays R b (Fin.succ ⟨j,h⟩))).1
  else 0

theorem actual_output_matches {k : ℕ} (R : PreparedReturn k)
    (x : ℂ) (m : ℕ → ℂ) (δ : ℂ) (b : Trial k)
    (hfit : phi (fun s => centers x m s.val) δ (discrepancy R m) b=b)
    (j : Fin k) :
    (R.step j (b j.succ) (arrays R b j.succ)).1=b j.castSucc := by
  have h:=scalar_adjacent x m δ (discrepancy R m) b hfit j
  simp only [discrepancy,dif_pos j.isLt] at h
  change b j.castSucc=b j.succ+m j.val-(b j.succ+m j.val-(R.step j (b j.succ) (arrays R b j.succ)).1) at h
  linear_combination -h

def extracted {k : ℕ} (R : PreparedReturn k) (b : Trial k) :
    Fin (k+1) → ℂ :=
  Fin.reverseInduction (R.startupScalar (b (Fin.last k)))
    (fun j u => u+(R.step j (b j.succ) (arrays R b j.succ)).2.1)

@[simp] theorem extracted_last {k : ℕ} (R : PreparedReturn k) (b : Trial k) :
    extracted R b (Fin.last k)=R.startupScalar (b (Fin.last k)) := by
  simp [extracted]

@[simp] theorem extracted_step {k : ℕ} (R : PreparedReturn k) (b : Trial k)
    (j : Fin k) :
    extracted R b j.castSucc=extracted R b j.succ+
      (R.step j (b j.succ) (arrays R b j.succ)).2.1 := by
  simp [extracted]

/-- One actual raw functional on the literal word type W; the
author adapter takes W=GaugeField (2*n)→Grassmann n and raw its
original latticeIntegral with physical top inverse. -/
structure ActualRead {k : ℕ} (R : PreparedReturn k) (W : Type) where
  read : (s : Fin (k+1)) → ℂ → R.State s → W → ℂ
  raw : ℂ → W → ℂ
  admitted : Trial k → Prop
  startup_identity : ∀ b : Trial k, admitted b → (b (Fin.last k)).im=0 →
    ∀ F : W, raw (b (Fin.last k)) F =
      Complex.exp (R.startupScalar (b (Fin.last k))) *
        read (Fin.last k) (b (Fin.last k)) (R.startup (b (Fin.last k))) F
  step_identity : ∀ b : Trial k, admitted b → (∀ s,(b s).im=0) →
    ∀ (j : Fin k) (F : W),
    read j.succ (b j.succ) (arrays R b j.succ) F =
      Complex.exp ((R.step j (b j.succ) (arrays R b j.succ)).2.1) *
      read j.castSucc (R.step j (b j.succ) (arrays R b j.succ)).1
        (R.step j (b j.succ) (arrays R b j.succ)).2.2 F

/-- By actual adjacent output equality the trial becomes a
consecutive physical integration; extracted scalar is accumulated
ONCE and every original marked functional is preserved. -/
theorem actual_read_history {k : ℕ} (R : PreparedReturn k)
    {W : Type} (A : ActualRead R W)
    (x : ℂ) (m : ℕ → ℂ) (δ : ℂ) (b : Trial k)
    (hfit : phi (fun s => centers x m s.val) δ (discrepancy R m) b=b)
    (hreal : ∀ s, (b s).im=0) (hadmit : A.admitted b) (F : W) (s : Fin (k+1)) :
    A.raw (b (Fin.last k)) F =
      Complex.exp (extracted R b s) * A.read s (b s) (arrays R b s) F := by
  induction s using Fin.reverseInduction with
  | last =>
    rw [arrays_last,extracted_last]
    exact A.startup_identity b hadmit (hreal _) F
  | cast j ih =>
    rw [extracted_step,arrays_step,Complex.exp_add]
    rw [ih,A.step_identity b hadmit hreal j F]
    rw [actual_output_matches R x m δ b hfit j]
    ring


/-- The actual compensation cancels for ALL words with the same
raw vacuum word, not a source-dependent normalization. -/
theorem actual_normalized_history {k : ℕ} (R : PreparedReturn k)
    {W : Type} (A : ActualRead R W)
    (x : ℂ) (m : ℕ → ℂ) (δ : ℂ) (b : Trial k)
    (hfit : phi (fun s => centers x m s.val) δ (discrepancy R m) b=b)
    (hreal : ∀ s, (b s).im=0) (hadmit : A.admitted b)
    (F vacuum : W) (s : Fin (k+1)) :
    A.raw (b (Fin.last k)) F / A.raw (b (Fin.last k)) vacuum =
      A.read s (b s) (arrays R b s) F / A.read s (b s) (arrays R b s) vacuum := by
  rw [actual_read_history R A x m δ b hfit hreal hadmit F s,
    actual_read_history R A x m δ b hfit hreal hadmit vacuum s]
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

end Paper.Step13TraceCore
#print axioms Paper.Step13TraceCore.actual_output_matches
#print axioms Paper.Step13TraceCore.actual_read_history
#print axioms Paper.Step13TraceCore.actual_normalized_history
