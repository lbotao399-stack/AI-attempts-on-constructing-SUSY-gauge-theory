import FoEDerivative
import FoECov

/-!
# The boundary derivative of a contractive Euclidean continuation has the energy sign
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

variable {B : ℝ → T.H →L[ℂ] T.H}

theorem edge {f g : ℝ → ℝ} {u m : ℝ} (a : ∀ t, 0 < t → f t ≤ u)
    (c : Tendsto f (𝓝[>] 0) (𝓝 u)) (d : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (b : Tendsto g (𝓝[>] 0) (𝓝 m)) : m ≤ 0 := by
  by_contra! h
  obtain ⟨e,he,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (b (lt_mem_nhds h))
  have p : StrictMonoOn f (Ioo 0 e) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 e)
    · exact fun t ht => (d t ht.1).continuousAt.continuousWithinAt
    intro t ht
    have ht' : t ∈ Ioo 0 e := interior_subset ht
    rw [(d t ht'.1).deriv]
    exact k ht'
  change 0 < e at he
  obtain ⟨x,xp,xe⟩ := exists_between he
  obtain ⟨y,xy,ye⟩ := exists_between xe
  have l : u ≤ f x := by
    apply le_of_tendsto c
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds xp)] with t tp tx
    exact (p ⟨tp,lt_trans tx xe⟩ ⟨xp,xe⟩ tx).le
  exact not_lt_of_ge (a y (xp.trans xy)) (l.trans_lt (p ⟨xp,xe⟩ ⟨xp.trans xy,ye⟩ xy))

theorem sign (b : Continuation T B) (v : T.U.smooth) :
    0 ≤ (⟪(v : T.H),(T.U.P 0 v : T.H)⟫_ℂ).re := by
  have h (u : T.H) : Tendsto (fun t => ⟪(v : T.H),B t u⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪(v : T.H),u⟫_ℂ) :=
    tendsto_const_nhds.inner (b.boundary u)
  have a (t : ℝ) (ht : 0 < t) :
      (⟪(v : T.H),B t v⟫_ℂ).re ≤ (⟪(v : T.H),(v : T.H)⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    simpa [pow_two] using (Complex.re_le_norm ⟪(v : T.H),B t v⟫_ℂ).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (b.contraction t ht v) (norm_nonneg (v : T.H))))
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt (fun y : ℝ => (⟪(v : T.H),B y v⟫_ℂ).re)
      (-(⟪(v : T.H),B t (T.U.gen axis v)⟫_ℂ).im) t := by
    simpa [Function.comp_def] using reCLM.hasFDerivAt.comp_hasDerivAt t (vertical b v v ht)
  have l := edge a (Complex.continuous_re.continuousAt.tendsto.comp (h v)) d
    (Complex.continuous_im.continuousAt.tendsto.comp (h (T.U.gen axis v))).neg
  rw [neg_nonpos,time_gen] at l
  exact l

theorem spectrum : SpectrumClaim := by
  intro T B b
  exact ⟨sign b, positive (sign b)⟩

#print axioms EuclideanEnergy.edge
#print axioms EuclideanEnergy.sign
#print axioms EuclideanEnergy.spectrum
end EuclideanEnergy
