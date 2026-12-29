import XuGap.OriginalU05ActualIteratedSelection851
import Mathlib.Analysis.InnerProductSpace.Completion
open Filter Topology
open scoped ComplexConjugate
namespace XuGap.NativeSchwartz
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def originalU05OSCore851 (B : V → V → ℂ)
    (hHerm : ∀ x y, conj (B y x) = B x y)
    (hPos : ∀ x, 0 ≤ (B x x).re)
    (hAdd : ∀ x y z, B (x+y) z = B x z+B y z)
    (hSmul : ∀ x y (c : ℂ), B (c • x) y = conj c * B x y) :
    PreInnerProductSpace.Core ℂ V where
  inner := B
  conj_inner_symm := hHerm
  re_inner_nonneg := hPos
  add_left := hAdd
  smul_left := hSmul
def originalU05OSCoreLimit851 (Bn : ℕ → V → V → ℂ) (B : V → V → ℂ)
    (hlim : ∀ x y, Tendsto (fun n => Bn n x y) atTop (𝓝 (B x y)))
    (hHerm : ∀ x y, ∀ᶠ n in atTop, conj (Bn n y x) = Bn n x y)
    (hPos : ∀ x, ∀ᶠ n in atTop, 0 ≤ (Bn n x x).re)
    (hAdd : ∀ x y z, ∀ᶠ n in atTop, Bn n (x+y) z = Bn n x z+Bn n y z)
    (hSmul : ∀ x y (c : ℂ), ∀ᶠ n in atTop, Bn n (c • x) y = conj c * Bn n x y) :
    PreInnerProductSpace.Core ℂ V :=
  originalU05OSCore851 B
    (fun x y => tendsto_nhds_unique_of_eventuallyEq
      (Complex.continuous_conj.continuousAt.tendsto.comp (hlim y x)) (hlim x y) (hHerm x y))
    (fun x => ge_of_tendsto (x := (atTop : Filter ℕ))
      (Complex.continuous_re.continuousAt.tendsto.comp (hlim x x)) (hPos x))
    (fun x y z => tendsto_nhds_unique_of_eventuallyEq (hlim (x+y) z)
      ((hlim x z).add (hlim y z)) (hAdd x y z))
    (fun x y c => tendsto_nhds_unique_of_eventuallyEq (hlim (c • x) y)
      ((hlim x y).const_mul (conj c)) (hSmul x y c))
#print axioms originalU05OSCore851
#print axioms originalU05OSCoreLimit851
end
end XuGap.NativeSchwartz
