import ChargeLimit.NoRatioZero
import Mathlib.Tactic.Ring

/-! Extrapolation to zero from positive time samples. The signs
in the difference are chosen to be positive on reflected kernels. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}

def Δ : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, f, t => f t
  | n+1, h, f, t => Δ n h f t - Δ n h f (t+h)

def predict (n : ℕ) (h : ℝ) (f : ℝ → ℝ) := f 0 - Δ n h f 0

@[simp] lemma diff_zero (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : Δ 0 h f t = f t := rfl

lemma diff_succ (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Δ (n+1) h f t = Δ n h f t - Δ n h f (t+h) := rfl

@[simp] lemma predict_zero (h : ℝ) (f : ℝ → ℝ) : predict 0 h f = 0 := by
  simp [predict]

lemma predict_succ (n : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    predict (n+1) h f = predict n h f + Δ n h f h := by
  simp only [predict,diff_succ,zero_add]
  ring

lemma diff_first (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Δ (n+1) h f t = Δ n h (Δ 1 h f) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [diff_succ,ih,ih,diff_succ n]

lemma diff_sub (n : ℕ) (h : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    Δ n h (f-g) t = Δ n h f t - Δ n h g t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [diff_succ,ih,ih,diff_succ,diff_succ]
    ring

lemma predict_sub (n : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    predict n h (f-g) = predict n h f - predict n h g := by
  simp only [predict,Pi.sub_apply,diff_sub]
  ring

lemma diff_bound (hh : 0 ≤ h)
    (hb : ∀ u ∈ Icc t (t+n*h), |f u| ≤ M) : |Δ n h f t| ≤ 2^n * M := by
  induction n generalizing t with
  | zero => simpa using hb t (by simp)
  | succ n ih =>
    rw [diff_succ]
    rw [Nat.cast_succ,add_mul,one_mul] at hb
    have ha := ih (t:=t) (fun u hu => hb u ⟨hu.1,by linarith [hu.2]⟩)
    have hc := ih (t:=t+h) (fun u hu => hb u ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    refine (abs_sub _ _).trans ((add_le_add ha hc).trans_eq ?_)
    rw [pow_succ]
    ring

theorem predict_bound (hh : 0 ≤ h) (hb : ∀ u ∈ Icc h (n*h), |f u| ≤ M) :
    |predict n h f| ≤ (2^n-1) * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hb
    have ha := ih (fun u hu => hb u ⟨hu.1,by linarith [hu.2]⟩)
    have hd := diff_bound (n:=n) (t:=h) (f:=f) (M:=M) hh (fun u hu =>
      hb u ⟨hu.1,by linarith [hu.2]⟩)
    rw [predict_succ,pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add ha hd).trans_eq ?_)
    ring

end ChargeLimit.VacuumSign
