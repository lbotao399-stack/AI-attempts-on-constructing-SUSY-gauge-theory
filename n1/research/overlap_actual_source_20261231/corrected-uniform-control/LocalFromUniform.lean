import CorrectedLinearity

/-! Arbitrary compact supports need not fit one fixed-size box. The exact
Step16 partition of unity decomposes each physical profile into finitely
many side-16 box profiles, uniformly for every profile supported in a
fixed compact K. True multilinearity expands the finite positional sum.
This derives the earlier local source estimate without a new old or
corrected compact support bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Set Step16Joint
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.Log Step17Prep.Jet Step17Prep.TranslationAverage
open Step17Prep.JointDensity Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.CorrectedUniform

abbrev CellIndex := Fin (4*1)→ℤ

/-- Literal Step16 compactified one-point profile. -/
def localOne (n : CellIndex) (f : JointTest 1) : JointTest 1 :=
  (localize 1 n f : compactTests 1).val

theorem localOne_box (n : CellIndex) (f : JointTest 1) :
    ∀ x∈tsupport (localOne n f),∀μ,|x 0 μ-translationCenter 1 n 0 μ|≤8 := by
  intro x hx μ
  have hnorm := localize_radius n f x hx
  rw [← Real.norm_eq_abs]
  exact (((PiLp.norm_apply_le ((x-translationCenter 1 n) 0) μ).trans
    (norm_le_pi_norm (x-translationCenter 1 n) 0)).trans hnorm).trans (by norm_num)

/-- Use the exact Step16 finite partition, now with one finite cell set
for ALL profiles supported in a given compact K. -/
theorem common_partition (K : Set (Configuration 1)) (hK : IsCompact K) :
    ∃ I : Finset CellIndex, ∀ f : JointTest 1,tsupport f⊆K→
      (∑ n∈I,localOne n f)=f := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨M,hM⟩ := exists_nat_ge (R+2)
  refine ⟨box 4 M,?_⟩
  intro f hf
  have hs : ∀ n∉box 4 M,∀x,partitionBump 1 n x*f x=0 := by
    intro n hn x
    by_contra hz
    have hfz : f x≠0 := fun h=>hz (by rw [h,mul_zero])
    have hbz : partitionBump 1 n x≠0 := fun h=>hz (by rw [h,zero_mul])
    have hnorm : ‖x‖≤R := hR (Set.mem_image_of_mem _ (hf (subset_closure hfz)))
    have hnrm := jointBump_nonzero_norm_le_two 1 _ hbz
    have hrad := radius_le_norm_add_margin 1 n x 2 hnrm
    have hr : (radius n:ℝ)≤M := by linarith
    exact hn (radius_mem_box (by exact_mod_cast hr))
  ext x
  rw [_root_.sum_apply]
  exact compactTest_sum 1 f _ hs x

/-- Fixed finite-order unweighted jet cost for multiplication by a
translated partition bump. Same constant over all partition cells. -/
theorem localOne_jet_bound (m : ℕ) :
    ∃ Q : ℝ,0≤Q ∧ ∀ (n : CellIndex) (f : JointTest 1),jet m (localOne n f)≤Q*jet m f := by
  obtain ⟨B,hB,hjet⟩ := partitionBump_uniform_jets 1 m
  refine ⟨(2:ℝ)^m*B,by positivity,?_⟩
  intro n f
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro j hj
  apply SchwartzMap.seminorm_le_bound ℂ 0 j _ (by positivity)
  intro x
  rw [pow_zero,one_mul]
  have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (⇑(localOne n f) : Configuration 1→ℂ)=fun y=>partitionBump 1 n y*f y := funext (localize_apply 1 n f)
  rw [he]
  calc
    _ ≤ ∑ i∈Finset.range (j+1), (j.choose i:ℝ)*‖iteratedFDeriv ℝ i (partitionBump 1 n) x‖*
      ‖iteratedFDeriv ℝ (j-i) f x‖ :=
      norm_iteratedFDeriv_mul_le (partitionBump_smooth 1 m n) (f.smooth m) x (by exact_mod_cast hjm)
    _ ≤ ∑ i∈Finset.range (j+1), (j.choose i:ℝ)*(B*jet m f) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul ((hjet n i (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hjm) x))
        (jet_deriv_le m (j-i) ((Nat.sub_le _ _).trans hjm) f x) (norm_nonneg _) hB
    _ = (2:ℝ)^j*(B*jet m f) := by
      rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]; norm_num
    _ ≤ (2:ℝ)^m*(B*jet m f) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      gcongr; norm_num
    _ = _ := by ring

/-- For any fixed rank k, uniform local box bounds imply an arbitrary
compact K product bound. The number of partition choices is finite and
depends on K and k, not on the profiles or their labels. -/
theorem compactProduct_from_uniform {F : Coeff Letter} (hF : ProfileLinear F)
    (h : UniformTranslatedProductBound F) (k : ℕ) (K : Set (Configuration 1)) (hK : IsCompact K) :
    ∃ C : ℝ,0≤C ∧ ∀ (a : Fin k→Paper.Field) (f : Fin k→JointTest 1),
      (∀ j,tsupport (f j)⊆K)→ ‖F (labelList a f)‖≤C*∏j,jet (rankOrder h k) (f j) := by
  classical
  obtain ⟨I,hI⟩ := common_partition K hK
  obtain ⟨Q,hQ,hQjet⟩ := localOne_jet_bound (rankOrder h k)
  let J : Finset (Fin k→CellIndex) := Fintype.piFinset (fun _=>I)
  refine ⟨(J.card:ℝ)*rankConstant h k*Q^k,by positivity [rankConstant_nonneg h k],?_⟩
  intro a f hf
  let W := physicalMulti F hF a
  have he : (fun j=>∑ n∈I,localOne n (f j))=f := funext fun j=>hI (f j) (hf j)
  have hexp := W.map_sum_finset (fun j n=>localOne n (f j)) (fun _=>I)
  rw [he] at hexp
  change ‖W f‖≤_
  rw [hexp]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r∈J,rankConstant h k*Q^k*(∏j,jet (rankOrder h k) (f j)) := by
      apply Finset.sum_le_sum
      intro r hr
      let g : Fin k→JointTest 1 := fun j=>localOne (r j) (f j)
      have hb := boxWord_labelList a g (fun j=>translationCenter 1 (r j) 0)
        (fun j=>localOne_box (r j) (f j))
      have hh := boxWord_bound h k (labelList a g) (by simp [labelList]) hb
      rw [weight_labelList] at hh
      change ‖F (labelList a g)‖≤_
      calc
        _ ≤ rankConstant h k*(∏j,jet (rankOrder h k) (g j)) := hh
        _ ≤ rankConstant h k*(∏j,Q*jet (rankOrder h k) (f j)) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun _ _=>apply_nonneg _ _) (fun j _=>hQjet (r j) (f j)))
            (rankConstant_nonneg _ _)
        _ = _ := by simp [Finset.prod_mul_distrib,mul_assoc]
    _ = _ := by simp [J,mul_assoc]

/-- Exact old local hypothesis required by compactKernel is no longer
independent when true multilinearity and the uniform fixed-box product
bound are available. -/
theorem sourceLocalBounds_from_uniform {F : Coeff Letter} (hF : ProfileLinear F)
    (h : UniformTranslatedProductBound F) : SourceLocalBounds F := by
  intro ls K hK
  let k := ls.length
  obtain ⟨C,hC,hb⟩ := compactProduct_from_uniform hF h k K hK
  refine ⟨rankOrder h k,C,hC,?_⟩
  intro w hw hs
  have hlen : w.length=k := by simpa [k] using congrArg List.length hw
  rw [←hlen] at hb ⊢
  let a : Fin w.length→Paper.Field := fun j=>(w.get j).label
  let f : Fin w.length→JointTest 1 := fun j=>(w.get j).test
  have he : labelList a f=w := by
    unfold labelList a f
    change List.ofFn (fun j=>w.get j)=w
    exact List.ofFn_get w
  have hh := hb a f (fun j=>hs _ (List.get_mem _ _))
  rw [←weight_labelList (rankOrder h w.length) a f,he] at hh
  exact hh

end Step17Prep.CorrectedUniform
