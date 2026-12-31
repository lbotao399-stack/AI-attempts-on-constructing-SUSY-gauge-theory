import TargetReconstruction.Cone.Nodes

/-! Completion of a positive kernel and extension of symmetric time shifts. -/

namespace TargetReconstruction.Cone.Gns
open Complex Filter UniformSpace
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {S : Type} {K : S → S → ℂ} {τ : ℝ → S → S}

/-- Only the diagonal orbits need to be bounded. -/
structure Laws (K : S → S → ℂ) (τ : ℝ → S → S) : Prop where
  pos : ∀ n (c : Fin n → ℂ) (a : Fin n → S), 0 ≤ (∑ i, ∑ j, conj (c i) * c j * K (a i) (a j)).re
  herm : ∀ a b, K a b = conj (K b a)
  zero : ∀ a, τ 0 a = a
  add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ a, τ (s+t) a = τ s (τ t a)
  sym : ∀ s ≥ 0, ∀ a b, K (τ s a) b = K a (τ s b)
  bound : ∀ a, ∃ C : ℝ, ∀ s ≥ 0, ‖K a (τ s a)‖ ≤ C

private def ip (K : S → S → ℂ) (x y : S →₀ ℂ) : ℂ :=
  x.sum fun a c => y.sum fun b d => conj c * d * K a b

-- The free module construction follows WordSpace and Rotation.ConeKernel.
@[reducible] private def core (h : Laws K τ) : PreInnerProductSpace.Core ℂ (S →₀ ℂ) where
  inner := ip K
  conj_inner_symm x y := by
    change conj (ip K y x) = ip K x y
    simp only [ip, Finsupp.sum, map_sum, map_mul, conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← h.herm, mul_comm (y b)]
  re_inner_nonneg x := by
    let e := x.support.equivFin.symm
    have p := h.pos _ (fun i => x (e i)) fun i => (e i).1
    change 0 ≤ (ip K x x).re
    convert p using 2
    rw [ip, Finsupp.sum, ← Finset.sum_coe_sort, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum, ← Finset.sum_coe_sort, ← e.sum_comp]
  add_left x y z := by
    refine Finsupp.sum_add_index' (fun a => by simp) fun a c d => ?_
    simp only [map_add, add_mul, Finsupp.sum_add]
  smul_left x y r := by
    change ip K (r • x) y = conj r * ip K x y
    rw [ip, Finsupp.sum_smul_index' fun a => by simp, ip, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    simp only [smul_eq_mul, map_mul, mul_assoc]

private lemma hilbert (h : Laws K τ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (v : S → H), DenseRange (Finsupp.linearCombination ℂ v) ∧
      ∀ a b, ⟪v a, v b⟫_ℂ = K a b := by
  let E := S →₀ ℂ
  letI : PreInnerProductSpace.Core ℂ E := core h
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := {
    toNormedSpace := InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)
    toInner := (core h).toInner
    norm_sq_eq_re_inner x := Real.sq_sqrt ((core h).re_inner_nonneg x)
    conj_inner_symm := (core h).conj_inner_symm
    add_left := (core h).add_left
    smul_left := (core h).smul_left }
  let R := (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap
  let v (a : S) := R (.single a 1)
  have e : Finsupp.linearCombination ℂ v = R := by
    apply Finsupp.lhom_ext'
    intro a
    ext
    simp [v]
  refine ⟨Completion E, inferInstance, inferInstance, inferInstance, v, ?_, fun a b => ?_⟩
  · rw [e]
    exact Completion.denseRange_coe
  · change ⟪((Finsupp.single a 1 : E) : Completion E), ((Finsupp.single b 1 : E) : Completion E)⟫_ℂ = _
    rw [Completion.inner_coe]
    change ip K _ _ = _
    simp [ip]

private lemma sup_bound {ι : Type} [Nonempty ι] (u : ι → ℝ) (h : BddAbove (Set.range u))
    (r : ℝ) (hr : 0 ≤ r) (hu : ∀ i, ∃ j, u i ^ 2 ≤ r * u j) (i : ι) : u i ≤ r := by
  let M := ⨆ j, u j
  by_contra! l
  have m : r < M := l.trans_le (le_ciSup h i)
  have lt : M ≤ √(r * M) := by
    apply ciSup_le
    intro k
    obtain ⟨j, hj⟩ := hu k
    exact Real.le_sqrt_of_sq_le (hj.trans (mul_le_mul_of_nonneg_left (le_ciSup h j) hr))
  nlinarith [Real.sq_sqrt (mul_nonneg hr (hr.trans m.le))]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def lin (v : S → H) (τ : ℝ → S → S) (s : ℝ) :=
  Finsupp.linearCombination ℂ (fun b => v (τ s b))

private lemma contract (h : Laws K τ) (v : S → H) (iv : ∀ a b, ⟪v a, v b⟫_ℂ = K a b)
    (t : ℝ) (ht : 0 ≤ t) (x : S →₀ ℂ) :
    ‖lin v τ t x‖ ≤ ‖Finsupp.linearCombination ℂ v x‖ := by
  letI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0, Set.self_mem_Ici⟩⟩
  refine sup_bound (fun s : Set.Ici (0:ℝ) => ‖lin v τ s x‖) ?_ _ (norm_nonneg _) ?_ ⟨t,ht⟩
  · choose C hC using h.bound
    refine ⟨∑ i ∈ x.support, ‖x i‖ * √(C i), ?_⟩
    rintro _ ⟨s,rfl⟩
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _)
    have := hC i (s+s : ℝ) (add_nonneg s.2 s.2)
    rw [h.add _ s.2 _ s.2, ← h.sym _ s.2, ← iv, inner_self_eq_norm_sq_to_K, norm_pow,
      norm_algebraMap', norm_norm] at this
    exact this
  · intro s
    refine ⟨⟨s+s,Set.mem_Ici.mpr (add_nonneg s.2 s.2)⟩, ?_⟩
    have e : ⟪lin v τ s x, lin v τ s x⟫_ℂ = ⟪Finsupp.linearCombination ℂ v x, lin v τ (s+s) x⟫_ℂ := by
      simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, iv, h.sym _ s.2, h.add _ s.2 _ s.2]
    have := norm_inner_le_norm (𝕜 := ℂ) (Finsupp.linearCombination ℂ v x) (lin v τ (s+s) x)
    simpa only [← e, inner_self_eq_norm_sq_to_K, norm_pow, norm_algebraMap', norm_norm] using this

/-- A realization with dense span and a symmetric contraction semigroup. -/
structure Rep (K : S → S → ℂ) (τ : ℝ → S → S) (v : S → H) (X : ℝ → H →L[ℂ] H) : Prop where
  dense : DenseRange (Finsupp.linearCombination ℂ v)
  gram : ∀ a b, ⟪v a, v b⟫_ℂ = K a b
  act : ∀ s ≥ 0, ∀ a, X s (v a) = v (τ s a)
  zero : X 0 = 1
  add : ∀ s ≥ 0, ∀ t ≥ 0, X (s+t) = X s * X t
  sym : ∀ t ≥ 0, ∀ x y, ⟪X t x, y⟫_ℂ = ⟪x, X t y⟫_ℂ
  norm : ∀ t ≥ 0, ‖X t‖ ≤ 1

/-- Complete the free module and extend the contractions from its dense image. -/
theorem realize (h : Laws K τ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (v : S → H) (X : ℝ → H →L[ℂ] H), Rep K τ v X := by
  obtain ⟨H, ng, ins, cs, v, dn, iv⟩ := hilbert h
  let L := Finsupp.linearCombination ℂ v
  let X (s : ℝ) := (lin v τ s).extendOfNorm L
  have b (s : ℝ) (hs : 0 ≤ s) : ∀ x, ‖lin v τ s x‖ ≤ 1 * ‖L x‖ := fun x =>
    by rw [one_mul]; exact contract h v iv s hs x
  have act (s) (hs : 0 ≤ s) (x) : X s (L x) = lin v τ s x :=
    LinearMap.extendOfNorm_eq dn ⟨1,b s hs⟩ x
  have single (s) (hs : 0 ≤ s) (a : S) : X s (v a) = v (τ s a) := by
    simpa [L,lin] using act s hs (.single a 1)
  have ext (A B : H →L[ℂ] H) (p : ∀ a, A (v a) = B (v a)) : A = B := by
    apply ContinuousLinearMap.ext
    intro x
    refine dn.induction_on x (isClosed_eq A.continuous B.continuous) fun y => ?_
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, p]
  refine ⟨H,ng,ins,cs,v,X,dn,iv,single,ext _ _ (fun a => ?_),?_,?_,?_⟩
  · rw [single 0 le_rfl, h.zero]; rfl
  · intro s hs t ht
    apply ext
    intro a
    change X (s+t) _ = X s (X t _)
    rw [single _ (add_nonneg hs ht), single _ ht, single _ hs, h.add _ hs _ ht]
  · intro t ht x y
    refine dn.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    refine dn.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, single _ ht,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, iv, h.sym _ ht]
  · exact fun s hs => LinearMap.opNorm_extendOfNorm_le dn zero_le_one (b s hs)

variable {v : S → H} {X : ℝ → H →L[ℂ] H}

/-- Continuous diagonal coefficients give strong continuity on the whole completion. -/
theorem Rep.strong (r : Rep K τ v X)
    (hc : ∀ a, ContinuousOn (fun t => K a (τ t a)) (Set.Ici 0)) (x : H) :
    ContinuousOn (fun t => X t x) (Set.Ici 0) := by
  have basic (a : S) : ContinuousOn (fun t => X t (v a)) (Set.Ici 0) := by
    intro t ht
    have eq (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
        ⟪X s (v a), X u (v a)⟫_ℂ = K a (τ (s+u) a) := by
      rw [r.sym s hs, ← mul_apply_eq_comp, ← r.add s hs u hu,
        r.act _ (add_nonneg hs hu), r.gram]
    have hn : ContinuousOn (fun s => ‖X s (v a) - X t (v a)‖) (Set.Ici 0) := by
      have h1 := (hc a).comp (continuousOn_id.add continuousOn_id)
        (show Set.MapsTo (fun s : ℝ => s+s) (Set.Ici 0) (Set.Ici 0) from fun _ hs => Set.mem_Ici.mpr (add_nonneg hs hs))
      have h2 := (hc a).comp (continuousOn_id.add (continuousOn_const (c := t)))
        (show Set.MapsTo (fun s : ℝ => s+t) (Set.Ici 0) (Set.Ici 0) from fun _ hs => Set.mem_Ici.mpr (add_nonneg hs ht))
      refine (((Complex.continuous_re.comp_continuousOn h1).sub ((continuousOn_const (c := (2:ℝ))).mul (Complex.continuous_re.comp_continuousOn h2))).add
        (continuousOn_const (c := ‖X t (v a)‖ ^ 2))).sqrt.congr ?_
      intro s hs
      change ‖X s (v a) - X t (v a)‖ = √((K a (τ (s+s) a)).re - 2 * (K a (τ (s+t) a)).re + _)
      rw [← eq s s hs hs, ← eq s t hs ht, ← Real.sqrt_sq (norm_nonneg (X s (v a) - X t (v a))),
        norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (X s (v a))]
      rfl
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_self, norm_zero] using (hn t ht).tendsto
  let L := Finsupp.linearCombination ℂ v
  have fin (y : S →₀ ℂ) : ContinuousOn (fun s => X s (L y)) (Set.Ici 0) := by
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.smul (basic i)
  have bd (s) (hs : 0 ≤ s) (y : H) : dist (X s x) (X s y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using (X s).le_of_opNorm_le (r.norm s hs) (x-y)
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy⟩ := r.dense.exists_dist_lt x (show 0 < ε/3 by positivity)
  change dist x (L y) < _ at hy
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (fin y t ht).tendsto (ε/3) (by positivity)] with s hs he
  change dist (X s (L y)) (X t (L y)) < _ at he
  have b := bd t ht (L y)
  rw [dist_comm] at b
  linarith [dist_triangle (X s x) (X s (L y)) (X t x), bd s hs (L y),
    dist_triangle (X s (L y)) (X t (L y)) (X t x)]

end
end TargetReconstruction.Cone.Gns
