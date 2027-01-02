import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Local finite order from pointwise bounds on compactly supported tests

The coefficient spaces and the complex sample weights can change at every
cutoff. We use the ℓ¹ superposition argument of FieldShift and FieldBanach
for an arbitrary sequence of tests bounded at each derivative order. -/
set_option autoImplicit false
namespace Paper.Occupied
open Filter
open scoped SchwartzMap ContDiff Topology lp
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℕ → Type*} [∀ n, Fintype (X n)]
    (y : ∀ n, X n → E) (c : ∀ n, X n → ℂ)

/-- Joint test sampled on a finite set with arbitrary complex weights. -/
def windowReading (n : ℕ) (f : E → ℂ) : ℂ := ∑ i, c n i * f (y n i)

section Superposition

variable (u : ℕ → 𝓢(E,ℂ))
    (hu : ∀ j : ℕ, ∃ C : ℝ, ∀ m x, ‖iteratedFDeriv ℝ j (u m) x‖ ≤ C)
include hu

private theorem jet_zero_bound : ∃ C : ℝ, ∀ m x, ‖u m x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using hu 0

private theorem jet_summable (z : ℓ¹(ℕ,ℂ)) (x : E) :
    Summable fun m => z m • u m x := by
  obtain ⟨C,h⟩ := jet_zero_bound u hu
  have hz : Summable (fun n => ‖z n‖) := by simpa using z.2.summable
  refine .of_norm_bounded (hz.mul_right C) fun m => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h m x) (norm_nonneg _)

private def jetEval (x : E) : ℓ¹(ℕ,ℂ) →L[ℂ] ℂ :=
  let C := (jet_zero_bound u hu).choose
  LinearMap.mkContinuous
    { toFun := fun z => ∑' m, z m • u m x
      map_add' := by
        intro z w
        simp only [lp.coeFn_add,Pi.add_apply,add_smul]
        exact (jet_summable u hu z x).tsum_add (jet_summable u hu w x)
      map_smul' := by
        intro a z
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
        exact (jet_summable u hu z x).tsum_const_smul a }
    C (by
      intro z
      have h : ∀ m x, ‖u m x‖ ≤ C := (jet_zero_bound u hu).choose_spec
      have hz : Summable (fun n => ‖z n‖) := by simpa using z.2.summable
      have hs : (∑' n, ‖z n‖) = ‖z‖ := by simp [lp.norm_eq_tsum_rpow]
      change ‖∑' m, z m • u m x‖ ≤ _
      refine (norm_tsum_le_tsum_norm (jet_summable u hu z x).norm).trans ?_
      rw [← hs,← tsum_mul_left]
      refine ((jet_summable u hu z x).norm.tsum_le_tsum ?_ (hz.mul_left C))
      intro m
      rw [norm_smul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (h m x) (norm_nonneg _))

private theorem jetEval_single (m : ℕ) (x : E) :
    jetEval u hu x (lp.single 1 m 1) = u m x := by
  change (∑' i, lp.single (E:=fun _ : ℕ => ℂ) 1 m 1 i • u i x) = _
  rw [tsum_eq_single m,lp.single_apply_self,one_smul]
  intro i hi
  rw [lp.single_apply_ne _ _ _ hi,zero_smul]

private theorem jetEval_smooth (z : ℓ¹(ℕ,ℂ)) :
    ContDiff ℝ ∞ (fun x => jetEval u hu x z) := by
  choose C h using fun j => hu j
  have hz : Summable (fun n => ‖z n‖) := by simpa using z.2.summable
  refine contDiff_tsum (f:=fun m x => z m • u m x)
    (v:=fun j m => ‖z m‖ * C j) (fun m => (u m).smooth'.const_smul _)
    (fun j _ => hz.mul_right _) ?_
  intro j m x _
  rw [iteratedFDeriv_const_smul_apply' ((u m).smooth j).contDiffAt,norm_smul]
  exact mul_le_mul_of_nonneg_left (h j m x) (norm_nonneg _)


private theorem jetEval_rep {K : Set E} (hK : IsCompact K)
    (hs : ∀ m, tsupport (u m) ⊆ K) (z : ℓ¹(ℕ,ℂ)) :
    ∃ f : 𝓢(E,ℂ), tsupport f ⊆ K ∧ ⇑f = fun x => jetEval u hu x z := by
  have ht : tsupport (fun x => jetEval u hu x z) ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hn
    apply hx
    have h0 (m : ℕ) : u m x = 0 :=
      by_contra fun hu' => hn (hs m (subset_tsupport _ hu'))
    change (∑' m, z m • u m x) = 0
    simp [h0]
  have hk : HasCompactSupport (fun x => jetEval u hu x z) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ht
  exact ⟨hk.toSchwartzMap (jetEval_smooth u hu z),ht,rfl⟩

end Superposition

/-- A local property of readings, stable under pointwise limits. On each
bounded sequence of joint tests the induced functional of ℓ¹ coefficients
must be continuous. Only values on smooth tests supported in K are used. -/
structure WindowRegular (K : Set E) (L : (E → ℂ) → ℂ) : Prop where
  smul (f : 𝓢(E,ℂ)) (hf : tsupport f ⊆ K) (a : ℂ) :
    L (a • f : 𝓢(E,ℂ)) = a * L f
  sub (f g : 𝓢(E,ℂ)) (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) :
    L (f - g : 𝓢(E,ℂ)) = L f - L g
  series (u : ℕ → 𝓢(E,ℂ)) (hs : ∀ m, tsupport (u m) ⊆ K)
      (hu : ∀ j : ℕ, ∃ C : ℝ, ∀ m x, ‖iteratedFDeriv ℝ j (u m) x‖ ≤ C) :
    ∃ T : ℓ¹(ℕ,ℂ) →L[ℂ] ℂ, ∀ z, T z = L (fun x => ∑' m, z m • u m x)

theorem windowReading_regular (K : Set E) (n : ℕ) :
    WindowRegular K (windowReading y c n) := by
  constructor
  · intro f _ a
    rw [windowReading,windowReading,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · intro f g _ _
    rw [windowReading,windowReading,windowReading,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_sub ..
  · intro u _ hu
    refine ⟨∑ i, c n i • jetEval u hu (y n i), fun z => ?_⟩
    simp only [windowReading,sum_apply,smul_apply,smul_eq_mul]
    rfl

private theorem window_smul_support {K : Set E} (hK : IsCompact K)
    {f : 𝓢(E,ℂ)} (hf : tsupport f ⊆ K) (a : ℂ) : tsupport ⇑(a • f) ⊆ K := by
  refine closure_minimal ?_ hK.isClosed
  intro x hx
  refine hf (subset_tsupport _ ?_)
  intro h
  apply hx
  change a • f x = 0
  rw [h,smul_zero]

variable (L : ℕ → (E → ℂ) → ℂ)

/-- This is applied separately at each fixed period. No uniformity across
periods or joint bound in the two indices is used. -/
theorem windowRegular_limit {K : Set E} (hK : IsCompact K)
    (hL : ∀ n, WindowRegular K (L n)) (V : (E → ℂ) → ℂ)
    (hv : ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → Tendsto (fun n => L n f) atTop (𝓝 (V f))) :
    WindowRegular K V := by
  constructor
  · intro f hf a
    exact tendsto_nhds_unique (hv _ (window_smul_support hK hf a))
      ((tendsto_const_nhds.mul (hv f hf)).congr fun n => ((hL n).smul f hf a).symm)
  · intro f g hf hg
    have hs : tsupport ⇑(f - g) ⊆ K :=
      (tsupport_sub f g).trans (Set.union_subset hf hg)
    exact tendsto_nhds_unique (hv _ hs)
      (((hv f hf).sub (hv g hg)).congr fun n => ((hL n).sub f g hf hg).symm)
  · intro u hs hu
    choose T hT using fun n => (hL n).series u hs hu
    have ht : Tendsto (fun n z => T n z) atTop
        (𝓝 (fun z : ℓ¹(ℕ,ℂ) => V (fun x => jetEval u hu x z))) := by
      refine tendsto_pi_nhds.mpr fun z => ?_
      obtain ⟨f,hf,he⟩ := jetEval_rep u hu hK hs z
      rw [← he]
      refine (hv f hf).congr fun n => ?_
      rw [he]
      exact (hT n z).symm
    exact ⟨continuousLinearMapOfTendsto T ht, fun _ => rfl⟩

private theorem jetEval_uniform (u : ℕ → 𝓢(E,ℂ))
    (hu : ∀ j : ℕ, ∃ C : ℝ, ∀ m x, ‖iteratedFDeriv ℝ j (u m) x‖ ≤ C)
    {K : Set E} (hK : IsCompact K) (hs : ∀ m, tsupport (u m) ⊆ K)
    (hL : ∀ n, WindowRegular K (L n))
    (hb : ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → ∃ C : ℝ, ∀ n, ‖L n f‖ ≤ C) :
    ∃ C : ℝ, ∀ m n, ‖L n (u m)‖ ≤ C := by
  choose T hT using fun n => (hL n).series u hs hu
  have he (z : ℓ¹(ℕ,ℂ)) (n : ℕ) : T n z = L n (fun x => jetEval u hu x z) := hT n z
  have h (z : ℓ¹(ℕ,ℂ)) : ∃ C : ℝ, ∀ n, ‖T n z‖ ≤ C := by
    obtain ⟨f,hf,hf'⟩ := jetEval_rep u hu hK hs z
    obtain ⟨C,hC⟩ := hb f hf
    refine ⟨C, fun n => ?_⟩
    rw [he,← hf']
    exact hC n
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=T) h
  refine ⟨C,fun m n => ?_⟩
  have ht := (T n).le_opNorm (lp.single 1 m 1)
  rw [he,lp.norm_single zero_lt_one,norm_one,mul_one] at ht
  simp only [jetEval_single] at ht
  exact ht.trans (hC n)

private theorem jet_extend {K : Set E} {f : 𝓢(E,ℂ)} (hf : tsupport f ⊆ K)
    {j : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D) :
    ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ D := by
  intro x
  by_cases hx : x ∈ K
  · exact hd x hx
  have h0 : iteratedFDeriv ℝ j f x = 0 :=
    by_contra fun hn => hx (hf (support_iteratedFDeriv_subset j hn))
  rwa [h0,norm_zero]

private theorem window_unit_bound {K : Set E} (hK : IsCompact K)
    (hL : ∀ n, WindowRegular K (L n))
    (hb : ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K →
      ∃ C : ℝ, ∀ n, ‖L n f‖ ≤ C) :
    ∃ m : ℕ, ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K →
      (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ 1) →
      ∀ n, ‖L n f‖ ≤ m := by
  by_contra! h
  choose u hs hd k hk using h
  have hu (j : ℕ) : ∃ C : ℝ, ∀ m x, ‖iteratedFDeriv ℝ j (u m) x‖ ≤ C := by
    choose B hB h using fun m => (u m).decay 0 j
    refine ⟨1 + ∑ m ∈ Finset.range j, B m, fun m x => ?_⟩
    by_cases hm : m < j
    · have hh : ‖iteratedFDeriv ℝ j (u m) x‖ ≤ B m := by simpa using h m x
      exact hh.trans ((Finset.single_le_sum (f:=B) (fun i _ => (hB i).le)
        (Finset.mem_range.mpr hm)).trans (le_add_of_nonneg_left zero_le_one))
    · exact (jet_extend (hs m) zero_le_one (hd m j (le_of_not_gt hm)) x).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hB i).le))
  obtain ⟨C,hC⟩ := jetEval_uniform L u hu hK hs hL hb
  obtain ⟨m,hm⟩ := exists_nat_gt C
  exact hm.not_ge ((hk m).le.trans (hC m (k m)))

/-- Pointwise boundedness on one support window gives a finite derivative
order and a constant uniform in both the cutoff and the smooth test. -/
theorem window_finite_order {K : Set E} (hK : IsCompact K)
    (hL : ∀ n, WindowRegular K (L n))
    (hb : ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K →
      ∃ C : ℝ, ∀ n, ‖L n f‖ ≤ C) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧
      ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → ∀ D : ℝ, 0 ≤ D →
      (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      ∀ n, ‖L n f‖ ≤ C * D := by
  obtain ⟨m,hm⟩ := window_unit_bound L hK hL hb
  refine ⟨m,m+1,by positivity,fun f hf D hD hd n => ?_⟩
  rcases hD.eq_or_lt with rfl | hpos
  · have hz (x : E) : f x = 0 := by
      have h := jet_extend hf le_rfl (hd 0 (Nat.zero_le _)) x
      rw [norm_iteratedFDeriv_zero] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have he : (0:ℂ) • f = f := by ext x; simp [hz]
    have h := (hL n).smul f hf 0
    rw [he,zero_mul] at h
    simp [h]
  let g := (D : ℂ)⁻¹ • f
  have hg : tsupport g ⊆ K := window_smul_support hK hf _
  have hdg (j : ℕ) (hj : j ≤ m) (x : E) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ 1 := by
    change ‖iteratedFDeriv ℝ j (fun x => (D:ℂ)⁻¹ • f x) x‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply' (f.smooth j).contDiffAt,norm_smul,norm_inv,
      Complex.norm_of_nonneg hD,inv_mul_le_iff₀ hpos,mul_one]
    exact hd j hj x hx
  have he : L n g = (D:ℂ)⁻¹ * L n f := (hL n).smul f hf _
  have h := hm g hg hdg n
  rw [he,norm_mul,norm_inv,Complex.norm_of_nonneg hD,inv_mul_le_iff₀ hpos,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD)

end
end Paper.Occupied
