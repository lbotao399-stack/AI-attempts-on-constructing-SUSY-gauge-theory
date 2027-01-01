import TargetStressTransfer.Action

/-! One eventual real-space radius works at every smaller energy. The four fixed profiles fix all constants independently of the energy and dilation parameters. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
variable {ι : Type*} [Fintype ι]
omit [CompleteSpace H] in
theorem enlarge {P : ℝ → Op} {B : ℝ → ℝ} {T : Op} {a b a' b' E L : ℝ} {N : ℕ}
    (p : 0 < E) (q : 0 < L) (s : a ≤ a') (t : b ≤ b') (h : ∀ x, 0 ≤ B x)
    (z : LocalAction P B T a b E L N) : LocalAction P B T a' b' E L N := by
  obtain ⟨K,D,Y,c,u,v,w,m,n,r⟩ := z
  have d (j : ℕ) : tail B b E L N j ≤ tail B b' E L N j := by
    unfold tail
    have hn := h (level E (j+1))
    gcongr
  have hn := h E
  refine ⟨K,D,Y,c,⟨u.window,u.start.trans ?_,
    fun j => (u.forward j).trans (d j),fun j => (u.reverse j).trans (d j)⟩,v,w,m,n,r⟩
  gcongr

def Acts (φ : ι → GoT.Test → Field) (f : Fin 4 → ι → GoT.Test) (g : GoT.Test) :=
  ∀ᶠ R : ℝ in atTop, ∀ p : 0 < R, ∀ i μ, Plateau U φ i μ (f μ) g p

def budget (f : Fin 4 → ι → GoT.Test) (n : ℕ) := ∑ μ, derivatives (f μ) n

theorem budget_nonneg (f : Fin 4 → ι → GoT.Test) (n : ℕ) : 0 ≤ budget f n :=
  Finset.sum_nonneg fun _ _ => derivatives_nonneg _ _

theorem budget_le (f : Fin 4 → ι → GoT.Test) (μ : Fin 4) (n : ℕ) :
    derivatives (f μ) n ≤ budget f n :=
  Finset.single_le_sum (f := fun j => derivatives (f j) n)
    (fun _ _ => derivatives_nonneg _ _) (Finset.mem_univ μ)

variable [Nonempty ι]

theorem simultaneous (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (c : ∀ i, Recon.PointForm U κ (F i))
    {f : Fin 4 → ι → GoT.Test} {g : GoT.Test} (gm : mass g = 1) (gc : cost g = 1)
    (eq : Acts U φ f g) {e : ℝ} (p : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ e ∧ ∀ N, ∀ E, 0 < E → E ≤ d → ∀ L : ℝ, 4 ≤ L →
      ∀ j, LocalAction (band U) (spectral U F) (gradient U (fun i => slice U (F i)) j (E/2))
        (budget f 0) (2^N * budget f N) E L N := by
  obtain ⟨R,t⟩ := eventually_atTop.1 eq
  let r := max R 1
  have l : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨min e (4/r), lt_min p (by positivity), min_le_left _ _, ?_⟩
  rintro N E h w L k ⟨i,μ⟩
  have lp : 0 < L := by linarith
  have y : R ≤ L/E := by
    apply (le_max_left R 1).trans
    rw [le_div_iff₀ h,mul_comm]
    exact ((le_div_iff₀ l).mp (w.trans (min_le_right _ _))).trans k
  exact enlarge h lp (budget_le f μ 0)
    (mul_le_mul_of_nonneg_left (budget_le f μ N) (by positivity))
    (fun _ => height_nonneg _ _)
    (from_plateau U sp heat a b c (E := E) (L := L) h lp (f μ) g gm gc i μ
      (t _ y _ i μ) N)

end
end TargetStressTransfer

#print axioms TargetStressTransfer.enlarge
#print axioms TargetStressTransfer.Acts
#print axioms TargetStressTransfer.budget
#print axioms TargetStressTransfer.budget_nonneg
#print axioms TargetStressTransfer.budget_le
#print axioms TargetStressTransfer.simultaneous
