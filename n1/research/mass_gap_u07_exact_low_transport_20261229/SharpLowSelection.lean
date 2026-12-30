import XuGap.SharpLowCover
import XuGap.SharpLowGap

/-!
# A simultaneous same-history angle from local exposures
-/

noncomputable section
open XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n m : ℕ} [NeZero n] {A : Type*} [Fintype A]
    (p : Site m → Site n × A → ℝ)
    (T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b σ : ℝ) (U : Config n) (q c : ℝ)

/-- A certificate can use different paths and even different finite
index types on different input vectors. All are for the same actual
operator on the same draw. -/
def Exposure : Prop :=
  ∀ v, Low (basis U) (energy U) q v →
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq J)
      (L C δ G H : ℝ) (M : Cover p T b v I J L C δ),
      0 ≤ L ∧ 0 ≤ C ∧ (∑ t, M.guard t) ≤ G * ‖v‖^2 ∧
      (∑ j, M.edges j) ≤ H * ‖v‖^2 ∧ G + 2 * L * C * H + 2 * δ^2 ≤ c^2

variable {p T b U q c} (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hb : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1)
    (he : Exposure p T b U q c)

include hp hr hb he in
theorem Exposure.cost_le (v : Fine n) (hv : Low (basis U) (energy U) q v) :
    cost p T b v ≤ c^2 * ‖v‖^2 := by
  obtain ⟨I,J,i,j,d,L,C,δ,G,H,M,hL,hC,hg,he',h⟩ := he v hv
  exact (M.estimate hp hr hb hL hC G H hg he').trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))

variable {σ}
include hp hr hb he in
theorem Exposure.visible (hs : 0 < σ) :
    Visible U (retained p T b σ) q c := by
  refine angle_of_deficit _ _ _ _ _ σ hs (column_bound p T b σ hp hr hb) ?_
  intro v hv
  rw [deficit p T b σ hb v]
  exact mul_le_mul_of_nonneg_left (he.cost_le hp hr hb v hv) (sq_nonneg _)

include hp hr hb he in
theorem Exposure.gram (v : Fine n) (hv : Low (basis U) (energy U) q v) :
    σ^2 * ((1-c^2) * ‖v‖^2) ≤ ‖retained p T b σ v‖^2 ∧
      ‖retained p T b σ v‖^2 ≤ σ^2 * ‖v‖^2 := by
  have h := mul_le_mul_of_nonneg_left (he.cost_le hp hr hb v hv) (sq_nonneg σ)
  refine ⟨?_,column_bound p T b σ hp hr hb v⟩
  linarith only [h,deficit p T b σ hb v]

#print axioms XuGap.SharpLow.Exposure
#print axioms XuGap.SharpLow.Exposure.cost_le
#print axioms XuGap.SharpLow.Exposure.visible
#print axioms XuGap.SharpLow.Exposure.gram

end XuGap.SharpLow
