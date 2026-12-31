import ChargeLimit.Switch
import ChargeLimit.Probe
import ChargeLimit.Covariance

/-! Two components of the divergence suffice. The chain rule cancels
the vector index before the spinor rotation is read off. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : IsWightman T} {z y : ℂ}

def testLinear (V : Kinematics T) (l : Paper.Field) : Test →ₗ[ℂ] Op T where
  toFun := T.field l
  map_add' f g := by
    apply LinearMap.ext
    intro u
    simpa using V.linear l 1 f g u
  map_smul' a f := LinearMap.ext fun u => field_smul V l a f u

lemma current_sum (V : Kinematics T) (z y : ℂ) (μ α : Fin 4) (f : Fin 4 → Test) :
    T.supercurrent z y μ α (∑ i, f i) = ∑ i, T.supercurrent z y μ α (f i) := by
  have he (l : Paper.Field) : T.field l (∑ i, f i) = ∑ i, T.field l (f i) :=
    map_sum (testLinear V l) f Finset.univ
  simp only [Frames.expand,he,Finset.smul_sum]
  rw [Finset.sum_comm]

namespace Frames

lemma pull_div (V : Kinematics T) {A : Spin} {α β : Fin 4} (h : Select A α β)
    (z y : ℂ) (f : Test) :
    pull V 0 A (divCurrent T z y α f) = divCurrent T z y β (tilt 0 A f) := by
  have he (K : Fin 4 → Op T) : pull V 0 A (∑ i, K i) = ∑ i, pull V 0 A (K i) := by
    simp only [pull,Finset.mul_sum,Finset.sum_mul]
  simp only [divCurrent,he,pull_selected V h,partial_tilt,current_sum V,current_smul V]
  rw [Finset.sum_comm]

def DivComponent (T : QuantumTheory) (z y : ℂ) (α : Fin 4) : Prop :=
  ∀ (f : Test), HasCompactSupport (⇑f) → divCurrent T z y α f = 0

lemma DivComponent.rotate (V : Kinematics T) {A : Spin} {α β : Fin 4}
    (h : Select A α β) (hd : DivComponent T z y α) : DivComponent T z y β := by
  intro f hf
  have he := pull_div V h z y (CoreDomain.push 0 A f)
  rw [tilt_push,hd _ (CompactVectors.push_compact _ _ hf)] at he
  rw [← he,pull,mul_zero,zero_mul]

end Frames

open Frames
namespace TestFamily
variable (B : TestFamily)

lemma div_component (W : IsWightman T) {α : Fin 4}
    (h : ∀ n (f : ↥(B.atRadius n)), divCurrent T z y α f = 0) :
    DivComponent T z y α := by
  intro f hf
  obtain ⟨n,hn⟩ := supported.exists hf
  have he (u v : T.domain) : ⟪(u:T.H),(divCurrent T z y α f v:T.H)⟫_ℂ = 0 := by
    have hc := isClosed_eq (div_continuous (base W) z y α u v) (continuous_const (y:=(0:ℂ)))
    refine closure_minimal ?_ hc (B.dense n hn)
    intro g hg
    change ⟪(u:T.H),(divCurrent T z y α g v:T.H)⟫_ℂ = 0
    rw [h n ⟨g,hg⟩,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
  exact LinearMap.ext fun v => Subtype.ext (inner_self_eq_zero.mp (he _ v))

theorem two_divergences (W : IsWightman T)
    (h₀ : ∀ n (f : ↥(B.atRadius n)), divCurrent T z y 0 f = 0)
    (h₂ : ∀ n (f : ↥(B.atRadius n)), divCurrent T z y 2 f = 0) :
    ∀ α, DivComponent T z y α := by
  have ht := B.div_component W h₀
  have hs := B.div_component W h₂
  intro α
  fin_cases α
  · exact ht
  · exact ht.rotate (kin W) swap_upper
  · exact hs
  · exact hs.rotate (kin W) swap_lower

end TestFamily
end ChargeLimit.Physical
