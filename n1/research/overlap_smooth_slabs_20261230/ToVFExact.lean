import ToVFCut

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

theorem compact_tensor (g : SpaceTest) (k : HasCompactSupport g) :
    ∀ᶠ n in atTop, Tensor ((window n).normed volume) g (smear n g) := by
  obtain ⟨D,b⟩ := IsCompact.exists_bound_of_continuousOn
    (show IsCompact (tsupport g) from k) planeEmbed.continuous.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt D
  filter_upwards [eventually_ge_atTop N,pulses.shrink 1 one_pos] with n hn q
  refine ⟨product_compact n g,fun t => ?_⟩
  ext y
  rw [slice_apply,SchwartzMap.smul_apply,smul_eq_mul]
  change product n g (planeEmbed y + clock t) = _
  have e : (fun i : Fin 3 => (planeEmbed y + clock t) i.succ) = y := by
    funext i
    simp [embed_succ,clock,EuclideanSpace.single_apply]
  unfold product
  rw [PiLp.add_apply,embed_zero,zero_add,clock_component,e]
  by_cases ht : (window n).normed volume t = 0
  · simp [ht]
  by_cases hy : g y = 0
  · simp [hy]
  have u : ‖planeEmbed y‖ ≤ D := b y (subset_tsupport _ hy)
  have d : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have a : planeEmbed y + clock t ∈ Metric.closedBall (0:E4) (curtain n).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖planeEmbed y + clock t‖ ≤ (n:ℝ)+1
    refine (norm_add_le ..).trans (add_le_add (u.trans (hN.le.trans d)) ?_)
    rw [clock_norm,Real.norm_eq_abs]
    exact (q t ht).le
  rw [(curtain n).one_of_mem_closedBall a,Complex.ofReal_one,one_mul]

theorem profiles : ProfileClaim :=
  ⟨smear,product_compact,thin,_,pulses,fun n t => (window n).normed_neg t,compact_tensor⟩

#print axioms GapWords.compact_tensor
#print axioms GapWords.profiles
end GapWords
