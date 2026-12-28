import XuGap.WickMatrix

/-!
# Real change of coordinates of a frame of rotation speeds
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
open scoped Classical
variable [Fintype α] (S : Momentum ≃ₗᵢ[ℝ] Momentum)

structure SpeedTurn (G : SphereFlows α) (S : Momentum ≃ₗᵢ[ℝ] Momentum) where
  adj : α → α → ℝ
  change : ∀ i w, S (G.speed i w) = ∑ a, adj a i • G.speed a (S w)
  orthogonal : ∀ a b, ∑ i, adj a i * adj b i = if a = b then 1 else 0

variable {S} (D : SpeedTurn G S)

theorem SpeedTurn.wick (i : α) (j : Fin 4) (w : Momentum) :
    (∑ k, wickMatrix S j k * (wickHalf 0 k * (G.speed i w k:ℂ))) =
      ∑ a, (D.adj a i:ℂ) * (wickHalf 0 j * (G.speed a (S w) j:ℂ)) := by
  change (∑ k, wickMatrix S j k * wickCoord (G.speed i w) k) = _
  rw [wickMatrix_apply,wickCoord,D.change]
  have h := map_sum (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ)
    (fun a => D.adj a i • G.speed a (S w)) Finset.univ
  change (∑ a, D.adj a i • G.speed a (S w)) j =
    ∑ a, D.adj a i * G.speed a (S w) j at h
  rw [h,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.ofReal_mul,mul_left_comm]

#print axioms XuGap.SpeedTurn.wick

end XuGap
