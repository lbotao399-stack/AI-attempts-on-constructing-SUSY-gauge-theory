import XuGap.Sprint170Quadratic
import Mathlib.Analysis.Normed.Module.Basic

/-! An array-level supplier of PairPass. The operators act on whole
rooted arrays in the chosen frames. Linear scalar extraction is separate
from nonscalar transport. The birth arrays carry all exterior signs. -/
noncomputable section
namespace XuGap.Sprint170
open XuGap.Sprint103

variable {U V S : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedAddCommGroup S]

structure PairData (U V S : Type*) [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedAddCommGroup S] where
  T : ℕ → U →+ U
  read : ℕ → U →+ V
  col : ℕ → V →+ U
  lift : ℕ → V →+ V
  extract : ℕ → U →+ S
  birth : ℕ → U
  cash : ℕ → S
  Q : ℕ → U
  z : ℕ → V
  v : ℕ → V
  H : ℕ → U
  J : ℕ → ℝ
  loss : ℕ → ℝ

variable (f : PairData U V S)

def PairData.incoming (s : ℕ) := f.T s (f.Q (s+1)) + f.birth s
def PairData.scalar (s : ℕ) := f.extract s (f.H (s+1)) + f.cash s

/-- D bounds the diagonal column, R the numerical reading. -/
def overhead (D R : ℝ) := 1 + D * R + R

def PairData.cost (D R : ℝ) : Costs where
  J := f.J
  Q := fun s => ‖f.Q s‖
  Z := fun s => ‖f.z s‖
  V := fun s => ‖f.v s‖
  H := fun s => ‖f.H s‖
  R := 0
  W := fun s => ‖f.scalar s‖
  p := fun s => overhead D R * f.loss s

/-- The chronological step is imposed on H itself, starting with the
raw diagonal at N. Its decomposition is a conclusion. -/
structure Signed (N : ℕ) : Prop where
  sectionLaw : ∀ s ≤ N, ∀ y, f.read s (f.col s y) = y
  transport : ∀ s < N, ∀ y, f.T s (f.col (s+1) (f.lift s y)) = f.col s y
  fine : f.Q N = 0 ∧ f.z N = 0
  projection : ∀ s < N, f.z s = f.read s (f.incoming s)
  remove : ∀ s < N, f.Q s = f.incoming s - f.col s (f.z s)
  start : f.v 0 = 0
  returnStep : ∀ s < N, f.v (s+1) = f.lift s (f.v s - f.z s)
  bare : f.H N = f.col N (f.v N)
  physical : ∀ s < N, f.H s = f.T s (f.H (s+1)) + f.birth s

variable {f} {N : ℕ} {L j P D R a b : ℝ} {x : ℕ → ℝ}

theorem Signed.complement (h : Signed f N) {s : ℕ} (hs : s ≤ N) :
    f.read s (f.Q s) = 0 := by
  rcases hs.eq_or_lt with he|he
  · subst s
    rw [h.fine.1, map_zero]
  rw [h.remove s he, map_sub, h.sectionLaw s hs, ← h.projection s he, sub_self]

theorem Signed.decomposition (h : Signed f N) {s : ℕ} (hs : s ≤ N) :
    f.H s = f.Q s + f.col s (f.v s) := by
  induction hs using Nat.decreasingInduction with
  | self => rw [h.bare, h.fine.1, zero_add]
  | of_succ s hs ih =>
    rw [h.physical s hs, ih, map_add, h.returnStep s hs, h.transport s hs,
      map_sub, h.remove s hs]
    unfold PairData.incoming
    abel

theorem Signed.extraction (h : Signed f N) {s : ℕ} (hs : s < N) :
    f.scalar s = f.extract s (f.Q (s+1)) +
      f.extract s (f.col (s+1) (f.v (s+1))) + f.cash s := by
  unfold PairData.scalar
  rw [h.decomposition hs, map_add]

/-- Local analytic estimates. The linear map has the better bound only
on the kernel. The unprojected scalar map can cost order L. -/
structure Bounds (f : PairData U V S) (x : ℕ → ℝ) (N : ℕ) (L j P D R a b : ℝ) : Prop where
  large : 2 < L
  pos : 0 ≤ P ∧ 0 ≤ D ∧ 0 ≤ R ∧ 0 ≤ a ∧ 0 ≤ b
  small : overhead D R * a * rate L ≤ 1 / 2
  start : x 0 ≤ j^2
  advance : ∀ s < N, x (s+1) ≤ 16 / 9 / L * x s
  linear : ∀ s ≤ N, f.J s ^ 2 ≤ x s
  growth : ∀ s < N, 0 ≤ f.loss s ∧ overhead D R * f.loss s * (16 / 17)^s ≤ P
  col : ∀ s ≤ N, ∀ y, ‖f.col s y‖ ≤ D * ‖y‖
  read : ∀ s < N, ∀ y, ‖f.read s y‖ ≤ R * ‖y‖
  transfer : ∀ s < N, ∀ y, f.read (s+1) y = 0 → ‖f.T s y‖ ≤ a * ‖y‖
  lift : ∀ s < N, ∀ y, ‖f.lift s y‖ ≤ 4 / 3 / L * ‖y‖
  extract : ∀ s < N, ∀ y, ‖f.extract s y‖ ≤ b * L * ‖y‖
  birth : ∀ s < N, ‖f.birth s‖ ≤ f.loss s * f.J (s+1)^2
  cash : ∀ s < N, ‖f.cash s‖ ≤ f.loss s * f.J (s+1)^2

theorem Signed.chain (h : Signed f N) (g : Bounds f x N L j P D R a b) :
    PairPass (f.cost D R) x N L j P D (overhead D R * a) b := by
  obtain ⟨hp,hd,hr,ha,hb⟩ := g.pos
  have hl : 0 < L := by linarith only [g.large]
  have hk : 1 ≤ overhead D R := by unfold overhead; nlinarith [mul_nonneg hd hr]
  have ho : 0 ≤ overhead D R := zero_le_one.trans hk
  refine ⟨g.large, hp, hd, mul_nonneg ho ha, hb, g.small,
    fun _ _ => ⟨norm_nonneg _, norm_nonneg _⟩, g.start, g.advance, g.linear,
    fun s hs => ⟨mul_nonneg ho (g.growth s hs).1, (g.growth s hs).2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PairData.cost, h.fine]
  · intro s hs
    have hz : ‖f.z s‖ ≤ R * ‖f.incoming s‖ := by
      rw [h.projection s hs]
      exact g.read s hs _
    have hq : ‖f.Q s‖ ≤ ‖f.incoming s‖ + D * (R * ‖f.incoming s‖) := by
      rw [h.remove s hs]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl
        ((g.col s (Nat.le_of_succ_le hs) _).trans (mul_le_mul_of_nonneg_left hz hd)))
    have hi := (norm_add_le _ _).trans
      (add_le_add (g.transfer s hs _ (h.complement hs)) (g.birth s hs))
    have ht : ‖f.Q s‖ + ‖f.z s‖ ≤ overhead D R * ‖f.incoming s‖ :=
      (add_le_add hq hz).trans_eq (by unfold overhead; ring)
    refine ht.trans ((mul_le_mul_of_nonneg_left hi ho).trans_eq ?_)
    simp only [PairData.cost]
    ring
  · simp [PairData.cost, h.start]
  · intro s hs
    simp only [PairData.cost, h.returnStep s hs]
    exact (g.lift s hs _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))
  · intro s hs
    simp only [PairData.cost, h.decomposition hs]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (g.col s hs _))
  · intro s hs
    have hi := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (g.growth s hs).1 hk) (sq_nonneg (f.J (s+1)))
    exact (norm_add_le _ _).trans (add_le_add (g.extract s hs _) ((g.cash s hs).trans hi))

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.Signed.complement
#print axioms XuGap.Sprint170.Signed.decomposition
#print axioms XuGap.Sprint170.Signed.extraction
#print axioms XuGap.Sprint170.Signed.chain
