import MayerSeries.Majorant

/-! Finite-torus label sum from endpoint charges, keeping the volume factor explicit. The Gaussian coordinate set can be empty. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Operator
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {β : ℂ} {g K : ℝ}
  {loc : I ↪ G}

def All (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ)
    (β : ℂ) (g : ℝ) (loc : I ↪ G) (K : ℝ) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (lab : Γ ↪ RatioLabel G I),
    RatioWords.Joint A O j β g loc lab K

theorem price (a : All A O j β g loc K) (q : RatioLabel G I) :
    ratioPrice A O j β g loc q ≤ 1 :=
  (a (⟨fun _ : Unit => q,fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ RatioLabel G I)).1.1 ()

theorem mass (a : All A O j β g loc K) (u : Finset (RatioLabel G I)) :
    (∑ q ∈ u, ratioPrice A O j β g loc q) ≤ Fintype.card I * (1/(2*K)/16) := by
  let lab : u ↪ RatioLabel G I := Function.Embedding.subtype (· ∈ u)
  let x := ratioPrice A O j β g loc
  have v (i : I) : selectedRatioRho A O j β g loc lab i ≤ 1/(2*K)/16 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm]
    exact (a lab).1.2 i
  have c (q : RatioLabel G I) : (1:ℝ) ≤ ∑ i, endpointMult (ratioEndpoints q) i := by
    rw [actualEndpointMass]
    cases q <;> norm_num [ratioEndpoints]
  calc
    _ = ∑ q : u, x (lab q) := (Finset.sum_coe_sort u x).symm
    _ ≤ ∑ q : u, (∑ i, endpointMult (ratioEndpoints (lab q)) i) * x (lab q) :=
      Finset.sum_le_sum fun q _ => le_mul_of_one_le_left (Real.sqrt_nonneg _) (c _)
    _ = ∑ i, selectedRatioRho A O j β g loc lab i := by
      simp only [Finset.sum_mul,selectedRatioRho,x]
      rw [Finset.sum_comm]
    _ ≤ _ := by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => v i)

theorem prices (a : All A O j β g loc K) :
    Summable (ratioPrice A O j β g loc) ∧ (∑' q, ratioPrice A O j β g loc q) ≤
      Fintype.card I * (1/(2*K)/16) := by
  have h := summable_of_sum_le (f := ratioPrice A O j β g loc) (fun _ => Real.sqrt_nonneg _) (mass a)
  exact ⟨h,h.tsum_le_of_sum_le (mass a)⟩

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.All
#print axioms XuGap.MayerSeries.price
#print axioms XuGap.MayerSeries.mass
#print axioms XuGap.MayerSeries.prices
