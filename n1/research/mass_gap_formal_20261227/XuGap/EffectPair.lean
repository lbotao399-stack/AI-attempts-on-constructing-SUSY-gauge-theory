import XuGap.EffectBand

/-!
# Separation for one vector using only local field smears and their adjoints
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}
variable {R W Γ : H →L[ℂ] H}
variable [CompleteSpace H] {M : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {V A : H →L[ℂ] H} {Ω z v : H} {c : ℝ}

def localValues (M : StarSubalgebra ℂ (H →L[ℂ] H)) (v Ω : H) : Set (H × H) :=
  {w | ∃ (D : Submodule ℂ H) (F G : Module.End ℂ D) (x o : D),
    Nonempty (LocalGraph F M) ∧ AdjointOnCore F G ∧ (x:H) = v ∧ (o:H) = Ω ∧
      (F x:H) = w.1 ∧ (G o:H) = w.2}

def LocalColumn (M : StarSubalgebra ℂ (H →L[ℂ] H)) (V : H →L[ℂ] H) (Ω : H)
    (A : H →L[ℂ] H) (z : H) : Prop :=
  ∀ x, (A x,z) ∈ closure (localValues M (V x) Ω)

def EvenEstimate (M : StarSubalgebra ℂ (H →L[ℂ] H)) (V : H →L[ℂ] H) (Ω : H) (c : ℝ) : Prop :=
  ∀ L ∈ M, ‖L‖ ≤ 1 → ‖V * (L - ⟪Ω,L Ω⟫_ℂ • (1 : H →L[ℂ] H)) * V‖ ≤ c

theorem EvenEstimate.split (e : EvenEstimate M V Ω c)
    (hv : IsSelfAdjoint V) (hn : ‖V‖ ≤ 1) (hi : V*V = V)
    (hc : 0 ≤ c) (ht : 0 < t) {w : H × H} (hw : w ∈ localValues M v Ω) :
    ‖V w.1‖ ≤ t * ‖v‖ + (√c + ‖w.2‖/t) * ‖w.1‖ := by
  obtain ⟨D,F,G,x,o,⟨a⟩,g,hx,ho,hy,hz⟩ := hw
  subst v Ω
  rw [← hy,← hz]
  have h := graphEffect_cut g ht hv hn hi hc (e _ (a.effect t) (graphEffect_norm F t))
  calc
    ‖V (F x)‖ ≤ ‖V (F x) - V (graphEffect F t (F x))‖ + ‖V (graphEffect F t (F x))‖ :=
      sub_le_iff_le_add.mp (norm_sub_norm_le _ _)
    _ ≤ _ := by
      rw [← map_sub]
      exact add_le_add (((V.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hn)).trans (graph_remainder F ht.le x))
        ((V * graphEffect F t).le_of_opNorm_le h _)

theorem LocalColumn.estimate (a : LocalColumn M V Ω A z)
    (e : EvenEstimate M V Ω c) (hv : IsSelfAdjoint V) (hn : ‖V‖ ≤ 1)
    (hi : V*V = V) (hc : 0 ≤ c) (ht : 0 < t) :
    ‖V*A‖ ≤ t + (√c + ‖z‖/t) * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let S := {w : H × H | ‖V w.1‖ ≤ t * ‖V x‖ + (√c + ‖w.2‖/t) * ‖w.1‖}
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have h : (A x,z) ∈ S :=
    closure_minimal (fun _ h => e.split hv hn hi hc ht h) hs (a x)
  change ‖V (A x)‖ ≤ t * ‖V x‖ + (√c + ‖z‖/t) * ‖A x‖ at h
  rw [ContinuousLinearMap.mul_apply,add_mul,mul_assoc (√c + ‖z‖/t)]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((V.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)) ht.le)
    (mul_le_mul_of_nonneg_left (A.le_opNorm x) (by positivity)))

#print axioms XuGap.EvenEstimate.split
#print axioms XuGap.LocalColumn.estimate

end XuGap
