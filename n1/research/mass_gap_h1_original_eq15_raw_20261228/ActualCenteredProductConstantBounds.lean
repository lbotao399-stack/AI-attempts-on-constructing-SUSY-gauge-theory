import XuGap.ActualLocalWordDensity
import XuGap.ContinuumSector
import XuGap.CenteredLocal
import XuGap.Transport
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
variable (B : Momentum→Module.End ℂ S.resolution.smooth)
  (hCov : ∀ x, (B x X.fields.vacuum:H)=S.move x (B 0 X.fields.vacuum))
  (hCenter : ⟪(X.fields.vacuum:H),(B 0 X.fields.vacuum:H)⟫_ℂ=0)
  (hFar : ∀ a : X.fields.fields univ, ∀ K : Set Momentum, IsCompact K →
    ∀ᶠ n : ℕ in atTop, ∀ x∈K, Commute (B (spaceRay n+x)) a.val.act)

include hCov hCenter hFar in
theorem actualCenteredProduct_compact_constant_bound (g : CompactTransfer) (τ : ℝ)
    (u : S.resolution.smooth) (A : CoreField S.resolution.smooth)
    (hA : A∈actualLocalCoreSpan X.fields) :
    ExcludesConstant (spaceSmear g.f (fun x => ⟪(u:H),(B x (A.act X.fields.vacuum):H)⟫_ℂ) τ) := by
  let Ω := X.fields.vacuum
  let w : H := A.back u
  let v : H := B 0 Ω
  let h (y : Momentum) : H := g.f y • S.move (shellShift τ y) v
  have hi : Integrable h := by
    apply smear_integrable volume g.test ((S.move_strong v).comp (shellShift_cont τ))
    intro y
    exact (S.move_contract _ |> fun hc => (S.move (shellShift τ y)).le_of_opNorm_le hc v).trans_eq (one_mul _)
  let z0 := ∫ y, h y
  have hz0 : ⟪(Ω:H),z0⟫_ℂ=0 := by
    unfold z0
    rw [← integral_inner hi]
    have heq (y : Momentum) : ⟪(Ω:H),h y⟫_ℂ=0 := by
      unfold h
      rw [inner_smul_right]
      have he := S.move_inner (-(shellShift τ y)) (Ω:H) v
      rw [neg_neg] at he
      have hfix : S.move (-(shellShift τ y)) (Ω:H)=(Ω:H) := S.fixed_of_ground X.ground _
      rw [hfix] at he
      rw [← he]
      change g.f y * ⟪(Ω:H),v⟫_ℂ=0
      rw [hCenter,mul_zero]
    simp_rw [heq,integral_zero]
  intro z M hM
  apply X.translations.far_constant (w:=w) hz0 spaceRay
  intro x
  let K := (fun y => x+shellShift τ y) '' tsupport g.f
  have hK : IsCompact K := g.compact.image (continuous_const.add (shellShift_cont τ))
  have hp : ∀ a : X.fields.fields univ, ∀ᶠ n : ℕ in atTop, ∀ k : K,
      Commute (B (spaceRay n+(k:Momentum))) a.val.act := by
    intro a
    filter_upwards [hFar a K hK] with n hn
    exact fun k => hn k k.property
  filter_upwards [actualLocalCoreSpan_eventual_uniform X.fields A hA
    (fun n (k:K) => B (spaceRay n+(k:Momentum))) hp] with n hn
  have hh : ⟪w,X.translations.U (spaceRay n+x) z0⟫_ℂ =
      spaceSmear g.f (fun y => ⟪(u:H),(B y (A.act Ω):H)⟫_ℂ) τ (spaceRay n+x) := by
    change ⟪w,S.move (spaceRay n+x) z0⟫_ℂ=_
    unfold z0 spaceSmear
    rw [← (S.move (spaceRay n+x)).integral_comp_comm hi,← integral_inner ((S.move (spaceRay n+x)).integrable_comp hi)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : g.f y=0
    · simp [h,hy]
    · have hk : x+shellShift τ y ∈ K := ⟨y,subset_closure hy,rfl⟩
      have heq := DFunLike.congr_fun (hn ⟨_,hk⟩).eq Ω
      change B (spaceRay n+(x+shellShift τ y)) (A.act Ω)=
        A.act (B (spaceRay n+(x+shellShift τ y)) Ω) at heq
      rw [add_assoc,heq]
      unfold h w
      rw [map_smul,inner_smul_right,← ContinuousLinearMap.mul_apply,← S.move_add,add_assoc,← hCov,
        actualLocalKet_formal]
  rw [hh]
  exact hM _

include hCov hCenter hFar in
theorem actualCenteredProduct_constant_bound (f : 𝓢(Momentum,ℂ)) (τ : ℝ)
    (u v : S.resolution.smooth) (p : ℕ) (C : ℝ)
    (hCont : ∀ u v : S.resolution.smooth, Continuous (fun x => ⟪(u:H),(B x v:H)⟫_ℂ))
    (hBound : ∀ x (u v : S.resolution.smooth), ‖⟪(u:H),(B x v:H)⟫_ℂ‖≤
      C*S.resolution.pieces.p p u*S.resolution.pieces.p p v) :
    ExcludesConstant (spaceSmear f (fun x => ⟪(u:H),(B x v:H)⟫_ℂ) τ) := by
  obtain ⟨a,ha,hlim⟩ := actualLocalCoreSpan_dense X.fields X.cyclic v p
  have hreg (v : S.resolution.smooth) : RegularBand (fun x => ⟪(u:H),(B x v:H)⟫_ℂ) :=
    ⟨hCont u v,C*S.resolution.pieces.p p u*S.resolution.pieces.p p v,fun x => hBound x u v⟩
  have h (j : ℕ) := spaceSmear_schwartz (hreg ((a j).act X.fields.vacuum)) τ
    (fun g => actualCenteredProduct_compact_constant_bound X B hCov hCenter hFar g τ u (a j) (ha j)) f
  let δ j := C*S.resolution.pieces.p p u*S.resolution.pieces.p p ((a j).act X.fields.vacuum-v)
  have hd : Tendsto δ atTop (𝓝 0) := by simpa [δ] using hlim.const_mul (C*S.resolution.pieces.p p u)
  refine ExcludesConstant.limit h (δ:=fun j => (∫ y, ‖f y‖)*δ j)
    (by simpa using hd.const_mul (∫ y, ‖f y‖)) ?_
  intro j x
  unfold spaceSmear
  rw [← integral_sub (spaceSmear_int (hreg ((a j).act X.fields.vacuum)) τ f x)
    (spaceSmear_int (hreg v) τ f x)]
  simp_rw [← mul_sub]
  refine convolution_L1 volume _ f.integrable
    (U := fun y => ⟪(u:H),(B (x+shellShift τ y) ((a j).act X.fields.vacuum):H)⟫_ℂ -
      ⟪(u:H),(B (x+shellShift τ y) v:H)⟫_ℂ) ?_
  intro y
  dsimp only
  rw [← inner_sub_right,← Submodule.coe_sub,← map_sub]
  exact hBound _ _ _

#print axioms XuGap.actualCenteredProduct_compact_constant_bound
#print axioms XuGap.actualCenteredProduct_constant_bound
end XuGap
