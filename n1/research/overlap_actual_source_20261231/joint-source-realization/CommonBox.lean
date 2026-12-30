import PhysicalLocal
import DensityConsumers

/-! Compatibility of physically realized joint kernels across different
scale choices. Compact support must lie strictly inside both local boxes;
the common support-preserving approximation steers every factor inside both. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators Manifold ContDiff
open Filter Set Step18.Canonical Step17Prep.Product Step17Prep.Exponent
open Step17Prep.JointDensity Step17Prep.JointDensity.Port
namespace Step17Prep.JointRealization

/-- Smooth compact cutoff equal to 1 on K, supported inside any given open
neighborhood U. Same normal-space argument as the prior strict-half cutoff. -/
theorem exists_open_cutoff (U K : Set Paper.Space) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U) :
    ∃ c : OneTest, (∀x∈K,c x=1) ∧ HasCompactSupport c ∧ tsupport c⊆U := by
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let V : Set Paper.Space := U ∩ Metric.ball 0 (B+1)
  have hV : IsOpen V := hU.inter Metric.isOpen_ball
  have hKV : K⊆V := by
    intro x hx
    refine ⟨hKU hx,?_⟩
    simpa [Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt (hB x hx) (lt_add_one B)
  obtain ⟨W,hW,hKW,hWV⟩ := normal_exists_closure_subset hK.isClosed hV hKV
  have hcl : IsCompact (closure W) :=
    (isCompact_closedBall (0 : Paper.Space) (B+1)).of_isClosed_subset isClosed_closure
      (fun x hx => Metric.ball_subset_closedBall (hWV hx).2)
  have hi : K⊆interior (closure W) := fun x hx=>interior_maximal subset_closure hW (hKW hx)
  obtain ⟨c,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,Paper.Space)) (n:=⊤) hK.isClosed hi
  let g : Paper.Space→ℂ := fun x=>(c x : ℂ)
  have hs : Function.support g⊆closure W := by
    intro x hx
    by_contra hn
    exact hx (by simp [g,h0 x hn])
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hcl hs
  have hsm : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp c.contMDiff.contDiff
  refine ⟨hc.toSchwartzMap hsm,?_,hc,?_⟩
  · intro x hx
    change (c x : ℂ)=1
    rw [h1.self_of_nhdsSet x hx]
    norm_num
  · intro x hx
    exact (hWV (closure_minimal hs isClosed_closure hx)).1

/-- Products whose actual compact one-point factors are supported in U. -/
def CommonProducts (U : Set Paper.Space) (k : ℕ) : Set (JointTest k) :=
  {p | ∃ g : Fin k→OneTest, (∀j,HasCompactSupport (g j)) ∧ (∀j,tsupport (g j)⊆U) ∧ ∀x,p x=∏j,g j (x j)}

private theorem crop_common {k : ℕ} (U : Set Paper.Space) (c : Fin k→OneTest)
    (hc : ∀ j,tsupport (c j)⊆U) (p : JointTest k) (hp : p∈ProductSet k) : cropJoint c p∈CommonProducts U k := by
  obtain ⟨f,hf,hP⟩ := hp
  let g : Fin k→OneTest := fun j=>SchwartzMap.smulLeftCLM ℂ (c j) (f j)
  have he (j : Fin k) (x : Paper.Space) : g j x=c j x*f j x :=
    SchwartzMap.smulLeftCLM_apply_apply (F:=ℂ) (c j).hasTemperateGrowth (f j) x
  refine ⟨g,?_,?_,?_⟩
  · intro j
    have heq : (g j : Paper.Space→ℂ)=fun x=>c j x*f j x := funext (he j)
    rw [hasCompactSupport_def,heq]
    exact ((hf j).mul_left (f:=c j)).isCompact
  · intro j
    have heq : (g j : Paper.Space→ℂ)=fun x=>c j x*f j x := funext (he j)
    rw [heq]
    exact tsupport_mul_subset_left.trans (hc j)
  · intro x
    rw [cropJoint_apply,hP,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _=>(he j (x j)).symm)

/-- With the actual proven ProductDensity, compact joint tests whose
projection supports are inside U lie in the span closure of products whose
individual compact factors have that same support condition. -/
theorem common_span_closure {k : ℕ} (U : Set Paper.Space) (hU : IsOpen U) (f : JointTest k)
    (hf : HasCompactSupport f) (hpos : ∀x∈tsupport f,∀j,x j∈U) :
    f∈closure (Submodule.span ℂ (CommonProducts U k) : Set (JointTest k)) := by
  classical
  have hc (j : Fin k) : ∃ c : OneTest, (∀x∈((fun x : Configuration k=>x j) '' tsupport f),c x=1) ∧
      HasCompactSupport c ∧ tsupport c⊆U := by
    apply exists_open_cutoff U _ hU (hf.isCompact.image (by fun_prop))
    rintro x ⟨y,hy,rfl⟩
    exact hpos y hy j
  choose c h1 hc hstrict using hc
  let T := cropJoint c
  let A := Submodule.span ℂ (CommonProducts U k)
  have hmap : Submodule.span ℂ (ProductSet k) ≤ A.comap T.toLinearMap :=
    Submodule.span_le.mpr (fun p hp=>Submodule.subset_span (crop_common U c hstrict p hp))
  have hclosed : IsClosed (T ⁻¹' closure (A : Set (JointTest k))) := isClosed_closure.preimage T.continuous
  have hsub : (Submodule.span ℂ (ProductSet k) : Set (JointTest k))⊆T ⁻¹' closure (A : Set (JointTest k)) :=
    fun p hp=>subset_closure (hmap hp)
  have hfmem := closure_minimal hsub hclosed ((productDensity k) f)
  have hfix : T f=f := by
    ext x
    by_cases hx : x∈tsupport f
    · rw [cropJoint_apply]
      have hj (j : Fin k) : c j (x j)=1 := h1 j _ ⟨x,hx,rfl⟩
      simp [hj]
    · have hz : f x=0 := by by_contra h; exact hx (subset_tsupport f h)
      change cropJoint c f x=f x
      rw [cropJoint_apply,hz,mul_zero]
  simpa [T,A,hfix] using hfmem

/-- Product support follows from factor support by closed preimage and the
fact that a nonzero product has no zero factor. -/
theorem common_product_box {k : ℕ} (U : Set Paper.Space) (s : ℝ) (hs : s≠0)
    (hU : U⊆pointBox s) (p : JointTest k) (hp : p∈CommonProducts U k) : p∈PhysicalBox k s hs := by
  obtain ⟨g,_,hg,hP⟩ := hp
  apply in_physicalBox s hs
  intro x hx j
  have hsub : tsupport p⊆(fun y : Configuration k=>y j) ⁻¹' pointBox s := by
    apply closure_minimal _ ((pointBox_closed s).preimage (continuous_apply j))
    intro y hy
    apply hU (hg j _)
    apply subset_tsupport _
    by_contra hz
    exact hy (by rw [hP]; exact Finset.prod_eq_zero (Finset.mem_univ j) (Function.notMem_support.mp hz))
  exact hsub hx

/-- Two local kernels computed with arbitrary valid scales, cutoff data and
source bounds agree on compact tests whose support fits strictly inside both.
The original physical product coefficient F is identical on the two sides. -/
theorem physicalKernel_compatible (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (hk : 0<k)
    (a : Fin k→Paper.Field) (s t : ℝ) (hs : s≠0) (ht : t≠0)
    (ds : LocalData F a s hs) (dt : LocalData F a t ht)
    (f : JointTest k) (hf : HasCompactSupport f)
    (hfs : ∀x∈tsupport f,∀j,x j∈pointOpen s) (hft : ∀x∈tsupport f,∀j,x j∈pointOpen t) :
    physicalKernel F hF hk a s hs ds ⟨f,in_physicalBox s hs f (fun x hx j=>pointOpen_subset s (hfs x hx j))⟩ =
    physicalKernel F hF hk a t ht dt ⟨f,in_physicalBox t ht f (fun x hx j=>pointOpen_subset t (hft x hx j))⟩ := by
  classical
  let U := pointOpen s ∩ pointOpen t
  let A := Submodule.span ℂ (CommonProducts U k)
  let B := PhysicalBox k s hs ⊓ PhysicalBox k t ht
  have hUs : U⊆pointBox s := fun x hx=>pointOpen_subset s hx.1
  have hUt : U⊆pointBox t := fun x hx=>pointOpen_subset t hx.2
  have hspan : A≤B := Submodule.span_le.mpr (fun p hp=>⟨common_product_box U s hs hUs p hp,common_product_box U t ht hUt p hp⟩)
  let Ls : B→ₗ[ℂ] ℂ := (physicalKernel F hF hk a s hs ds).comp (Submodule.inclusion inf_le_left)
  let Lt : B→ₗ[ℂ] ℂ := (physicalKernel F hF hk a t ht dt).comp (Submodule.inclusion inf_le_right)
  have hEq (p : JointTest k) (hp : p∈A) : Ls ⟨p,hspan hp⟩ = Lt ⟨p,hspan hp⟩ := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨g,hg,hU,hP⟩ := hp
      change physicalKernel F hF hk a s hs ds ⟨p,_⟩=physicalKernel F hF hk a t ht dt ⟨p,_⟩
      rw [physicalKernel_product F hF hk a s hs ds g (fun j=> (hU j).trans hUs) _ hP,
          physicalKernel_product F hF hk a t ht dt g (fun j=> (hU j).trans hUt) _ hP]
    | zero => exact (map_zero Ls).trans (map_zero Lt).symm
    | add p q hp hq ihp ihq =>
      change Ls (⟨p,hspan hp⟩+⟨q,hspan hq⟩)=Lt (⟨p,hspan hp⟩+⟨q,hspan hq⟩)
      rw [map_add,map_add,ihp,ihq]
    | smul c p hp ih =>
      change Ls (c • ⟨p,hspan hp⟩)=Lt (c • ⟨p,hspan hp⟩)
      rw [map_smul,map_smul,ih]
  have hmem : f∈closure (A : Set (JointTest k)) := common_span_closure U ((pointOpen_open s).inter (pointOpen_open t)) f hf
    (fun x hx j=>⟨hfs x hx j,hft x hx j⟩)
  obtain ⟨fn,hfn,htendsto⟩ := mem_closure_iff_seq_limit.mp hmem
  let fb : B := ⟨f,⟨in_physicalBox s hs f (fun x hx j=>pointOpen_subset s (hfs x hx j)),
    in_physicalBox t ht f (fun x hx j=>pointOpen_subset t (hft x hx j))⟩⟩
  let b (n : ℕ) : B := ⟨fn n,hspan (hfn n)⟩
  have hbt : Tendsto b atTop (𝓝 fb) := tendsto_subtype_rng.mpr htendsto
  have hLs : Continuous Ls := (physicalKernel_continuous F hF hk a s hs ds).comp
    (continuous_subtype_val.subtype_mk _)
  have hLt : Continuous Lt := (physicalKernel_continuous F hF hk a t ht dt).comp
    (continuous_subtype_val.subtype_mk _)
  have hls := hLs.continuousAt.tendsto.comp hbt
  have hlt := hLt.continuousAt.tendsto.comp hbt
  exact tendsto_nhds_unique (hls.congr' (Eventually.of_forall (fun n=>hEq (fn n) (hfn n)))) hlt

#print axioms common_span_closure
#print axioms common_product_box
#print axioms physicalKernel_compatible
end Step17Prep.JointRealization
