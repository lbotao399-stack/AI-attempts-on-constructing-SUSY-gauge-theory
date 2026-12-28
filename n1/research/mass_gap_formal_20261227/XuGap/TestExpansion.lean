import XuGap.ProbeWard

/-!
# Wilson coefficients tested against the same separated probes

The tested word is specified before its expansion is supplied. Only
weak convergence of the discarded part is needed in this step.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {I A : Type} {P₀ : Separated I V} {G : A → I → ℝ → ℂ}

structure TestExpansion (P₀ : Separated I V) (G : A → I → ℝ → ℂ) where
  n : ℕ
  c : Fin n → ℝ → ℂ
  op : A → Fin n → V
  rem : ∀ a i, Tendsto (fun t => G a i t - ∑ j, c j t • P₀.eval i (op a j)) atTop (𝓝 0)

variable (W : TestExpansion P₀ G)

def TestExpansion.word : AngularWord P₀ A := ⟨W.n,W.c,W.op,G,W.rem⟩

theorem TestExpansion.word_test (a : A) (i : I) : W.word.test a i = G a i := rfl

def SphereLaw.meanTest (ρ : SphereLaw) (L : I → ℝ → SpherePair V) (s : V)
    (_ : Unit) (i : I) (t : ℝ) := ρ.pair 1 (L i t) s s

def SphereLaw.sumTest (ρ : SphereLaw) (L : I → ℝ → SpherePair V) (s a : V)
    (_ : Unit) (i : I) (t : ℝ) := pairSum (ρ.pair 1 (L i t)) s a

theorem SphereLaw.scalar_mean (ρ : SphereLaw) (L : I → ℝ → SpherePair V) (s : V)
    (i : I) (t : ℝ) : ρ.meanTest L s () i t = ∫ ω, L i t s s ω ∂ρ.μ :=
  ρ.average _

theorem SphereLaw.insertion_mean (ρ : SphereLaw) (L : I → ℝ → SpherePair V) (s a : V)
    (i : I) (t : ℝ) : ρ.sumTest L s a () i t =
      ∫ ω, L i t a s ω + L i t s a ω ∂ρ.μ := by
  simpa only [ContinuousMap.add_apply,map_add] using ρ.average (L i t a s + L i t s a)

#print axioms XuGap.TestExpansion.word_test
#print axioms XuGap.SphereLaw.scalar_mean
#print axioms XuGap.SphereLaw.insertion_mean

end XuGap
