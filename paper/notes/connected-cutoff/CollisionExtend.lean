import CollisionJet
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-! # Tempered extension from compact separated tests with power growth

Dyadic differences gain a summable power after the Taylor estimate
at the collision planes. The resulting seminorm bound on the subspace
of separated tests admits a complex Hahn–Banach extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap NNReal
noncomputable section

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ι → E →L[ℝ] F) (S : (E → ℂ) → ℂ)

private def awayTests : Submodule ℂ 𝓢(E,ℂ) where
  carrier := {f | HasCompactSupport f ∧ tsupport f ⊆ separatedRegion B}
  zero_mem' := by
    change HasCompactSupport (fun _ : E => (0:ℂ)) ∧
      tsupport (fun _ : E => (0:ℂ)) ⊆ separatedRegion B
    simp [HasCompactSupport]
  add_mem' := by
    intro f g hf hg
    have h : tsupport ⇑(f+g) ⊆ tsupport f ∪ tsupport g := tsupport_add f g
    exact ⟨(IsCompact.union hf.1 hg.1).of_isClosed_subset (isClosed_tsupport _) h,
      h.trans (Set.union_subset hf.2 hg.2)⟩
  smul_mem' := by
    intro c f hf
    have h : tsupport ⇑(c • f) ⊆ tsupport f := tsupport_smul_subset_right (fun _ => c) f
    exact ⟨IsCompact.of_isClosed_subset hf.1 (isClosed_tsupport _) h,h.trans hf.2⟩

private def awayFunctional
    (hS : ∀ K, IsCompact K → K ⊆ separatedRegion B → WindowRegular K S) :
    Module.Dual ℂ (awayTests B) where
  toFun f := S f.val
  map_add' := by
    intro f g
    have h := hS _ (IsCompact.union f.property.1 g.property.1)
      (Set.union_subset f.property.2 g.property.2)
    have he := h.sub (f.val+g.val) g.val (tsupport_add f.val g.val) Set.subset_union_right
    rw [add_sub_cancel_right] at he
    exact eq_add_of_sub_eq he.symm
  map_smul' := by
    intro c f
    exact (hS _ f.property.1 f.property.2).smul f.val (Set.Subset.refl _) c

private theorem jetSize_mono (f : 𝓢(E,ℂ)) {k m k' m' : ℕ} (hk : k ≤ k') (hm : m ≤ m') :
    jetSize k m f ≤ jetSize k' m' f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro i hi
  exact Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ E ℂ)
    (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans (Prod.mk_le_mk.mpr ⟨hk,hm⟩)))

private theorem dyadic_sum (v : ℕ → ℂ) {A D : ℝ} (hd : 0 ≤ D) (h : ‖v 0‖ ≤ A)
    (hs : ∀ n, ‖v (n+1) - v n‖ ≤ D / 2^n) (n : ℕ) :
    ‖v n‖ ≤ A + 2*D := by
  suffices ∀ i : ℕ, ‖v i‖ + 2*D/2^i ≤ A + 2*D from
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*D/2^n)).trans (this n)
  intro i
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have h' : ‖v (i+1)‖ ≤ D/2^i + ‖v i‖ :=
      (norm_le_norm_sub_add _ (v i)).trans (add_le_add_left (hs i) _)
    refine (add_le_add_left h' _).trans (le_trans (le_of_eq ?_) ih)
    rw [pow_succ]
    ring

variable [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hB : ∀ i x, ∃ y, B i y = 0 ∧ ‖x-y‖ ≤ ‖B i x‖)
include hB
open Excision

/-- Control on each window by a power of its size gives a uniform
Schwartz seminorm on all compact separated tests. -/
theorem collision_seminorm
    (hS : ∀ K, IsCompact K → K ⊆ separatedRegion B → WindowRegular K S)
    {a m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ t : ℝ, 1 ≤ t → ∀ f : 𝓢(E,ℂ), tsupport f ⊆ collisionWindow B t →
      ‖S f‖ ≤ C * t^a * jetSize 0 m f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : 𝓢(E,ℂ), HasCompactSupport f → tsupport f ⊆ separatedRegion B →
      ‖S f‖ ≤ M * jetSize (m+(a+1)) (m+(a+1)) f := by
  obtain ⟨H,hH,hr⟩ := restrict_error B hB m 0 (a+1)
  simp only [zero_add] at hr
  refine ⟨C*(1+H) + 2*(C*2^a*2*H),by positivity,fun f hc hf => ?_⟩
  let T := jetSize (m+(a+1)) (m+(a+1)) f
  have hT : 0 ≤ T := apply_nonneg _ _
  have hz (y : E) (hy : y ∉ separatedRegion B) (j : ℕ) (_ : j < m+(a+1)) :
      iteratedFDeriv ℝ j f y = 0 :=
    by_contra fun hn => hy (hf (support_iteratedFDeriv_subset j hn))
  let u (n : ℕ) := restrictTest B (2^n) (one_le_pow₀ one_le_two) f
  have hu (n : ℕ) : tsupport (u n) ⊆ collisionWindow B (2^n) :=
    restrict_support B _ _ f
  have he (n : ℕ) : jetSize 0 m (f-u n) ≤ H*T/(2^n)^(a+1) := hr f hz _ _
  have h0 : ‖S (u 0)‖ ≤ C*(1+H)*T := by
    have hu0 : jetSize 0 m (u 0) ≤ T + H*T := by
      have h := map_sub_le_add (jetSize 0 m) f (f-u 0)
      rw [sub_sub_cancel] at h
      have h' : jetSize 0 m (f-u 0) ≤ H*T := by simpa using he 0
      exact h.trans (add_le_add (jetSize_mono f (Nat.zero_le _) (Nat.le_add_right _ _)) h')
    refine (hp _ (one_le_pow₀ one_le_two) _ (hu 0)).trans ?_
    rw [pow_zero,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left hu0 hC).trans_eq (by ring)
  have hs (n : ℕ) : ‖S (u (n+1)) - S (u n)‖ ≤ (C*2^a*2*H*T)/2^n := by
    have hle : (2:ℝ)^n ≤ 2^(n+1) := by gcongr <;> norm_num
    have hn := (hu n).trans (collisionWindow_mono B hle)
    have hl := hS _ (collisionWindow_compact B (2^(n+1))) (collisionWindow_subset B _)
    rw [← hl.sub _ _ (hu (n+1)) hn]
    have hss := (tsupport_sub (u (n+1)) (u n)).trans (Set.union_subset (hu (n+1)) hn)
    have hd : jetSize 0 m (u (n+1)-u n) ≤ 2*(H*T/(2^n)^(a+1)) := by
      have h := map_sub_le_add (jetSize 0 m) (f-u n) (f-u (n+1))
      rw [sub_sub_sub_cancel_left] at h
      rw [two_mul]
      exact h.trans (add_le_add (he n) ((he (n+1)).trans (by gcongr)))
    refine (hp _ (one_le_pow₀ one_le_two) _ hss).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C * (2^(n+1))^a)).trans_eq ?_
    rw [pow_succ (2:ℝ) n,mul_pow,pow_succ]
    field_simp
  obtain ⟨n,hn⟩ := restrict_eq B hc hf
  have h := dyadic_sum (fun i => S (u i)) (by positivity : 0 ≤ C*2^a*2*H*T) h0 hs n
  change u n = f at hn
  rw [hn] at h
  exact h.trans_eq (by change _ = _ * T; ring)

/-- A continuous complex-linear extension to all Schwartz tests.
The derivative and weight orders are both m + a + 1. -/
theorem collision_extend
    (hS : ∀ K, IsCompact K → K ⊆ separatedRegion B → WindowRegular K S)
    {a m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ t : ℝ, 1 ≤ t → ∀ f : 𝓢(E,ℂ), tsupport f ⊆ collisionWindow B t →
      ‖S f‖ ≤ C * t^a * jetSize 0 m f) :
    ∃ (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (M : ℝ), 0 ≤ M ∧
      (∀ f : 𝓢(E,ℂ), HasCompactSupport f → tsupport f ⊆ separatedRegion B → T f = S f) ∧
      ∀ f, ‖T f‖ ≤ M * jetSize (m+(a+1)) (m+(a+1)) f := by
  obtain ⟨M,hM,h⟩ := collision_seminorm B S hB hS hC hp
  let p : Seminorm ℂ 𝓢(E,ℂ) := NNReal.mk M hM • jetSize (E:=E) (m+(a+1)) (m+(a+1))
  have hp' : Continuous p := by
    change Continuous (fun f : 𝓢(E,ℂ) => M * jetSize (m+(a+1)) (m+(a+1)) f)
    exact continuous_const.mul (jetSize_continuous _ _)
  letI := (schwartz_withSeminorms ℂ E ℂ).toPolynormableSpace
  obtain ⟨T,hT,hbound⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm
    (awayTests B) (awayFunctional B S hS) hp' (fun f => h f.val f.property.1 f.property.2)
  exact ⟨T,M,hM,fun f hf hs => hT ⟨f,hf,hs⟩,hbound⟩

/-- If two extensions of order m agree off the collisions their
difference vanishes on all Schwartz tests with zero m-jet there. -/
theorem collision_unique {w m : ℕ} (T U : 𝓢(E,ℂ) →L[ℂ] ℂ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hT : ∀ f, ‖T f‖ ≤ C * jetSize w m f) (hU : ∀ f, ‖U f‖ ≤ D * jetSize w m f)
    (he : ∀ f : 𝓢(E,ℂ), HasCompactSupport f → tsupport f ⊆ separatedRegion B → T f = U f)
    (f : 𝓢(E,ℂ)) (hz : ∀ y ∉ separatedRegion B, ∀ j ≤ m, iteratedFDeriv ℝ j f y = 0) :
    T f = U f := by
  obtain ⟨H,hH,hr⟩ := restrict_error B hB m w 1
  let A := H * jetSize (w+(m+1)) (m+1) f
  have h : ‖T f-U f‖ ≤ 0 := by
    have htend : Tendsto (fun t : ℝ => (C+D)*A/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    let g := restrictTest B t ht f
    have hg : tsupport g ⊆ collisionWindow B t := restrict_support B t ht f
    have h1 := he g ((collisionWindow_compact B t).of_isClosed_subset (isClosed_tsupport _) hg)
      (hg.trans (collisionWindow_subset B t))
    have h2 : jetSize w m (f-g) ≤ A/t := by
      simpa only [pow_one] using hr f (fun y hy j hj => hz y hy j (Nat.le_of_lt_succ hj)) t ht
    have h3 : T f-U f = T (f-g) - U (f-g) := by rw [map_sub,map_sub,h1,sub_sub_sub_cancel_right]
    rw [h3]
    exact (norm_sub_le _ _).trans ((add_le_add (hT _) (hU _)).trans
      (by rw [← add_mul,mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (add_nonneg hC hD)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end
end Paper.Occupied
