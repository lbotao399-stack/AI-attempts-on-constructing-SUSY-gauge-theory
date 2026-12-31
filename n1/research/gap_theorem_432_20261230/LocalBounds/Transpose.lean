import LocalBounds.Hook

/-!
The transpose of the Lorentzian hook projection. The pairing is bilinear.
Both metric contractions are displayed before the skew projection.
This prevents a signature change on the axial current from being hidden
inside the trace subtraction.
-/

noncomputable section

namespace XuGap.Transpose

set_option maxHeartbeats 1600000

set_option synthInstance.maxHeartbeats 90000

open Hook (I)

abbrev Array3 (Y : Type*) := I → I → I → Y

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

def left (b : Array3 Y) (j : I) : Y := ∑ i, Hook.sg i • b i j i

def right (b : Array3 Y) (i : I) : Y := ∑ j, Hook.sg j • b i j j

def insL (a : I → Y) : Array3 Y := fun i j k => Hook.g i k • a j

def insR (a : I → Y) : Array3 Y := fun i j k => Hook.g j k • a i

def alt (X : Array3 Y) : Array3 Y := fun i j k => (1/2:ℝ) • (X i j k - X j i k)

def cyc (X : Array3 Y) : Array3 Y := fun i j k => X i j k + X j k i + X k i j

def clean (X : Array3 Y) : Array3 Y :=
  X - (1/3:ℝ) • cyc X - (1/3:ℝ) • (insL (left X) + insR (right X))

def proj (X : Array3 Y) := clean (alt X)

private theorem left_alt (X : Array3 Y) (j : I) :
    left (alt X) j = (1/2:ℝ) • (left X j - right X j) := by
  simp only [left, right, alt, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    smul_comm (Hook.sg _) (1/2:ℝ)]

private theorem right_alt (X : Array3 Y) (i : I) :
    right (alt X) i = -left (alt X) i := by
  simp only [left, right, alt, ← Finset.sum_neg_distrib, ← smul_neg, neg_sub]

theorem proj_at (X : Array3 Y) (i j k : I) :
    proj X i j k = alt X i j k -
    (1/3:ℝ) • (alt X i j k + alt X j k i + alt X k i j) -
    (1/3:ℝ) • (Hook.g i k • left (alt X) j - Hook.g j k • left (alt X) i) := by
  simp only [proj, clean, cyc, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, insL, insR,
    right_alt, smul_neg, sub_eq_add_neg]

private theorem commute (X : Array3 Y) : alt (clean X) = proj X := by
  funext i j k
  rw [proj_at, left_alt, left_alt]
  simp only [alt, clean, cyc, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, insL, insR]
  module

private theorem tests (f : Hook.Tensor) : Hook.project f = proj f := by
  funext i j k
  rw [proj_at]
  rfl

def dot (A : Array3 (Hook.Read Y)) (f : Hook.Tensor) : Y :=
  ∑ i, ∑ j, ∑ k, A i j k (f i j k)

omit [Module ℝ Y] in
private theorem flip (B : Array3 Y) :
    ∑ i, ∑ j, ∑ k, B i j k = ∑ j, ∑ i, ∑ k, B i j k := Finset.sum_comm

omit [Module ℝ Y] in
private theorem rot (B : Array3 Y) :
    ∑ i, ∑ j, ∑ k, B i j k = ∑ j, ∑ k, ∑ i, B i j k := by
  rw [flip B]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem alt_dot (A : Array3 (Hook.Read Y)) (f : Hook.Tensor) :
    dot A (alt f) = dot (alt A) f := by
  simp only [dot, alt, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [flip (fun i j k => A i j k (f j i k))]

private theorem cyc_dot (A : Array3 (Hook.Read Y)) (f : Hook.Tensor) :
    dot A (cyc f) = dot (cyc A) f := by
  simp only [dot, cyc, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  rw [rot (fun i j k => A i j k (f j k i)), rot (fun i j k => A j k i (f i j k))]
  abel

private theorem eval_ite (p : Prop) [Decidable p] (A : Hook.Read Y) (v : Hook.S) :
    A (if p then v else 0) = if p then A v else 0 := by
  split <;> simp

private theorem ite_eval (p : Prop) [Decidable p] (A : Hook.Read Y) (v : Hook.S) :
    (if p then A else 0) v = if p then A v else 0 := by
  split <;> simp

private theorem insL_dot (A : Array3 (Hook.Read Y)) (u : I → Hook.S) :
    dot A (insL u) = ∑ j, left A j (u j) := by
  unfold dot
  rw [Finset.sum_comm]
  simp [insL, left, Hook.g, eval_ite, LinearMap.sum_apply]

private theorem insR_dot (A : Array3 (Hook.Read Y)) (u : I → Hook.S) :
    dot A (insR u) = ∑ i, right A i (u i) := by
  simp [dot, insR, right, Hook.g, eval_ite, LinearMap.sum_apply]

private theorem dot_insL (a : I → Hook.Read Y) (f : Hook.Tensor) :
    dot (insL a) f = ∑ j, a j (left f j) := by
  unfold dot
  rw [Finset.sum_comm]
  simp [insL, left, Hook.g, ite_eval, map_sum]

private theorem dot_insR (a : I → Hook.Read Y) (f : Hook.Tensor) :
    dot (insR a) f = ∑ i, a i (right f i) := by
  simp [dot, insR, right, Hook.g, ite_eval, map_sum]

private theorem clean_dot (A : Array3 (Hook.Read Y)) (f : Hook.Tensor) :
    dot A (clean f) = dot (clean A) f := by
  have c := cyc_dot A f
  have l := (insL_dot A (left f)).trans (dot_insL (left A) f).symm
  have r := (insR_dot A (right f)).trans (dot_insR (right A) f).symm
  unfold dot at c l r
  simp only [clean, dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    c, l, r]

theorem transpose (A : Array3 (Hook.Read Y)) (f : Hook.Tensor) :
    dot A (Hook.project f) = dot (proj A) f := by
  rw [tests, proj, clean_dot, alt_dot, commute]

end XuGap.Transpose
