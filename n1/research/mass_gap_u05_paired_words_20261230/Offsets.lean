import PairedWords.Compatible

/-! Take cutoff-dependent coefficients to the common limit on every retained and deleted sublist. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {z : ScalarMap} {L : Mark → ℂ}

theorem Changes.right_cost (h : Changes D i μ δ z 𝒰 L) (hp : Strict tr i μ δ D.G p) :
    Tendsto (fun N => weight (changeOn D i N μ z) p) 𝒰 (𝓝 (weight L p)) := by
  induction p with
  | nil => simp [weight]
  | cons r p ih =>
    simp only [weight_cons]
    exact (h.right (strict_one hp (List.mem_cons_self ..))).neg.mul
      (ih (strict_sub hp ((List.Sublist.refl _).cons _)))

theorem Changes.left_cost (h : Changes D i μ δ z 𝒰 L) (hp : Strict tr i μ δ D.G p) :
    Tendsto (fun N => weight (changeOn D i N μ z ∘ reflM D.θ μ) p) 𝒰
      (𝓝 (conj (weight L p))) := by
  induction p with
  | nil => simp [weight]
  | cons r p ih =>
    simp only [weight_cons,map_mul,map_neg,Function.comp_apply]
    exact (h.left (strict_one hp (List.mem_cons_self ..))).neg.mul
      (ih (strict_sub hp ((List.Sublist.refl _).cons _)))

def projected (M : Word → Word → ℂ) (z : Mark → ℂ) (p q : Word) :=
  ∑ u, ∑ v, (conj (weight z ((cuts p).omitList u)) * weight z ((cuts q).omitList v)) *
    M ((cuts p).keep u) ((cuts q).keep v)

theorem Along.project (b : Along D i μ δ 𝒰) (h : Changes D i μ δ z 𝒰 L) (hp : Strict tr i μ δ D.G p)
    (hq : Strict tr i μ δ D.G q) :
    Tendsto (fun N => pairRead (resetScalar D z) i N μ p q) 𝒰
      (𝓝 (projected (value D i μ 𝒰) L p q)) := by
  simp_rw [fun N => adjusted_read D i N μ z (cuts p) (cuts q)]
  refine tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun r _ => ?_
  exact ((h.left_cost (strict_sub hp ((cuts p).dropped a))).mul
    (h.right_cost (strict_sub hq ((cuts q).dropped r)))).mul
    (b.converges (strict_sub hp ((cuts p).kept a)) (strict_sub hq ((cuts q).kept r)))

#print axioms PairedWords.Changes.right_cost
#print axioms PairedWords.Changes.left_cost
#print axioms PairedWords.projected
#print axioms PairedWords.Along.project

end PairedWords
end
