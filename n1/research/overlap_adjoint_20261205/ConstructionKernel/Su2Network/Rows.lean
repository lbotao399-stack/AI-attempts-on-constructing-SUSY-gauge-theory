import Su2Network.Product

/-! Rectangular row sums in the absolute word expansion. Matrix composition uses the physical intermediate sites and never costs their total number. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J K : Type} [Fintype J] [Fintype K]

/-- Endpoint positions are in fine lattice units, including for a coarse slot. -/
def Rows (d : Window) (x : I → Site n) (y : J → Site n)
    (F : Chart n → Matrix I J ℂ) (b : ℝ) : Prop :=
  ∃ p : I → J → ℝ,
    (∀ i j, Expands d (x i) (y j) (fun u => F u i j) (p i j)) ∧ ∀ i, ∑ j, p i j ≤ b

variable {d : Window} {x : I → Site n} {y : J → Site n} {z : K → Site n}
    {b c : ℝ} {F G : Chart n → Matrix I J ℂ} {H : Chart n → Matrix J K ℂ}

theorem Rows.mono (h : Rows d x y F b) (h' : b ≤ c) : Rows d x y F c := by
  obtain ⟨p,hp,hl⟩ := h
  exact ⟨p,hp,fun i => (hl i).trans h'⟩

theorem Rows.congr (h : Rows d x y F b)
    (h' : ∀ u, Inside d.radius u → F u = G u) : Rows d x y G b := by
  obtain ⟨p,hp,hl⟩ := h
  exact ⟨p,fun i j => (hp i j).congr (fun u hu => by rw [h' u hu]),hl⟩

theorem Rows.entry (h : Rows d x y F b) (i : I) (j : J) :
    Expands d (x i) (y j) (fun u => F u i j) b := by
  obtain ⟨p,hp,hl⟩ := h
  exact (hp i j).mono ((Finset.single_le_sum (f:=p i) (fun a _ => (hp i a).nonneg)
    (Finset.mem_univ j)).trans (hl i))

theorem Rows.add (h : Rows d x y F b) (h' : Rows d x y G c) :
    Rows d x y (fun u => F u + G u) (b+c) := by
  obtain ⟨p,hp,hl⟩ := h
  obtain ⟨q,hq,hm⟩ := h'
  refine ⟨fun i j => p i j + q i j,fun i j => (hp i j).add (hq i j),?_⟩
  intro i
  rw [Finset.sum_add_distrib]
  exact add_le_add (hl i) (hm i)

theorem Rows.scale (h : Rows d x y F b) (s : ℂ) :
    Rows d x y (fun u => s • F u) (‖s‖*b) := by
  obtain ⟨p,hp,hl⟩ := h
  refine ⟨fun i j => ‖s‖*p i j,fun i j => (hp i j).scale s,?_⟩
  intro i
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hl i) (norm_nonneg _)

theorem Rows.sub (h : Rows d x y F b) (h' : Rows d x y G c) :
    Rows d x y (fun u => F u - G u) (b+c) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Rows.mul [NeZero n] [Nonempty J] (h : Rows d x y F b) (h' : Rows d y z H c) :
    Rows d x z (fun u => F u * H u) (b*c) := by
  obtain ⟨p,hp,hl⟩ := h
  obtain ⟨q,hq,hm⟩ := h'
  have hc : 0 ≤ c :=
    (Finset.sum_nonneg (fun _ _ => (hq (Classical.arbitrary J) _).nonneg)).trans (hm _)
  refine ⟨fun i k => ∑ j, p i j * q j k,?_,?_⟩
  · intro i k
    simp only [Matrix.mul_apply]
    exact Expands.finite (F:=fun j u => F u i j * H u j k) (fun j => (hp i j).mul (hq j k))
  intro i
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hl i) hc)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hm j) (hp i j).nonneg

theorem Rows.zero (d : Window) (x : I → Site n) (y : J → Site n) :
    Rows d x y (fun _ => 0) 0 :=
  ⟨fun _ _ => 0,fun _ _ => vanish _ _ _,fun _ => by simp⟩

theorem Rows.one [NeZero n] [DecidableEq J] (d : Window) (y : J → Site n) :
    Rows d y y (fun _ => 1) 1 := by
  refine ⟨fun i j => if i=j then 1 else 0,?_,fun i => by simp⟩
  intro i j
  by_cases h : i = j
  · subst j
    simpa using located d (y i) 1
  simpa [Matrix.one_apply,h] using vanish d (y i) (y j)

theorem Rows.pow [NeZero n] [DecidableEq J] [Nonempty J] {F : Chart n → Matrix J J ℂ}
    (h : Rows d y y F b) (k : ℕ) :
    Rows d y y (fun u => F u ^ k) (b^k) := by
  induction k with
  | zero => simpa using Rows.one d y
  | succ k ih => simpa only [pow_succ] using ih.mul h

end XuGap.Su2Construction.Network
end
