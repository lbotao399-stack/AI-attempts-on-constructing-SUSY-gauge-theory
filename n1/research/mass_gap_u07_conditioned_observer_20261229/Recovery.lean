import PairObserver.Window
import PairObserver.ViewLaw
import PairObserver.Conclusion

/-! Supply the integrated estimate with the regularized gain and no lower singular value hypothesis. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
variable [Fintype L] {s u V : ℝ}
variable {γ μ : Type} [Fintype γ] [DecidableEq γ] [Fintype μ]
  {W : Matrix γ (Slot n) ℂ} {Z : Matrix (Slot n) γ ℂ}
  {w : Finset L → μ → ℝ} {L₀ M₀ u' V' z : ℝ}
open Finset

include ha in
theorem Catalog.ridge (hu : 0 ≤ u) {a : ℝ} (ha' : 0 ≤ a)
    (T : (I : Finset L) → Matrix (↥I × Fin 2) (Slot n) ℂ)
    (hv : 0 ≤ V) (h : ∀ I, 0 < p I →
      u*‖T I‖ + hs ((C.U I-T I)*centered U m) ≤ V)
    (hp : ∀ I j, 0 ≤ w I j)
    (hj : ∀ I, 0 < p I → Nonempty (Additions (C.cell I) W (p I) (w I)))
    (S : Matrix γ (Slot n) ℂ)
    (hl : 0 ≤ L₀) (hl' : hs S*u + hs ((W-S)*centered U m) ≤ L₀)
    (hm₀ : 0 ≤ M₀) (hm' : ‖S‖*V + hs ((W-S)*centered U m)*R ≤ M₀)
    (d : u+(a/2)*L₀ ≤ u') (e : V+(a/2)*M₀ ≤ V')
    (x y : vec (Slot n)) (hs' : ‖x‖ * ‖y‖ ≤ s)
    (b : Bool) (v : Finset L → ℝ)
    (hv' : ∀ I ∈ classOfSize L b, 0 < p I → |v I| ≤
      variation (native U) (outside (rest U W u a) (C.cell I)) x y) :
    Nonempty (Reading γ β U b p v w m R s u' V' (a/2)) := by
  obtain ⟨hf,hb,hc⟩ := band_allowed U hu
  obtain ⟨h₁,h₂,_⟩ := window U W u a ha'
  refine ⟨⟨ha,C,W,nativeRead U W u a,S,T,x,y,band U u,u,V,L₀,M₀,hu,hf,hb,hc,
    h₂,hv,h,hp,hj,hl,hl',hm₀,hm',?_,?_,h₁,hs',hv'⟩⟩
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hl)) d
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hm₀)) e

#print axioms PairObserver.Catalog.ridge

end PairObserver
end
