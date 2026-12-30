import PairObserver.Deficit
import PairObserver.Eligible
import MovingTheorem

/-! An original source reading with a canonical lift, a rank budget and a mean bound on all occupied low spaces. -/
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
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}
open Finset
variable {F : Fine n →ₗ[ℂ] Fine n} {A S : ℝ}
variable [Fintype L]

include ha in
theorem conclusion (he : 0 ≤ ε) (hh : 0 < h)
    (hl : ∀ x, low U (h^2) x = x → (1-ε)*‖x‖^2 ≤ ‖normalized B x‖^2)
    (hg : ∀ v, normalized B v = 0 → (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac U v‖^2)
    (hf : Readable U B m (2/h) F) :
    (∀ x, LinearMap.adjoint (normalized B) (normalized B (F x)) = F x ∧
      ‖normalized B (F x)‖ = ‖F x‖) ∧
    (∀ l (D : Fine k →ₗ[ℂ] Fine l) (x : Fine l),
      F (LinearMap.adjoint (D.comp B) x) = LinearMap.adjoint (D.comp B) x) ∧
    (∀ I, 0 < p I → Support U m h ε B F C I) ∧
    ∀ (b : Bool) (v : Finset L → ℝ) (q : ℝ), 0 ≤ q →
      (∀ I ∈ classOfSize L b, 0 < p I →
        ∃ x, ‖x‖ ≤ 1 ∧ kineticLow C I q x ∧ |v I| ≤ |h| * ‖invisible B x‖) →
      m * sumSq b p v ≤ (2*ε*h^2)*(m * total p b) +
        2*(m^2+q) * envelope b p m R := by
  have s := C.support ha he hh hl hg hf
  refine ⟨canonical_lift B hf,fun _ => canonical_retained B hf,s,?_⟩
  intro b v q hq a
  exact C.deficit_sum he hq (fun i j e => ⟨s i e,a i j e⟩)

#print axioms PairObserver.conclusion

end PairObserver
end
