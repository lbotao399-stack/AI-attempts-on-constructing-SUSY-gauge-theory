import TargetReconstruction.AlgebraFromLower.FieldA
import TargetReconstruction.AlgebraFromLower.FieldB

/-! Integrating the pointwise flux law around one field. -/
namespace TargetReconstruction.LowerAlgebra
open Complex MeasureTheory Filter Paper Words
open scoped Topology ContDiff ComplexConjugate
noncomputable section
namespace A_Field

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {W : Word V → ℂ} {D : V →ₗ[ℂ] V} {J : Fin 4 → V}
    {k : ℕ} {v : Fin k → V} {f : Fin k → Test} {χ : Test}

/-- Index the distinguished field and keep track of the parity on its left. -/
theorem index (o : Ops V) (D : V →ₗ[ℂ] V) (u t : Word V) (a : V) (g : Test) :
    ∃ (n : ℕ) (v : Fin n → V) (f : Fin n → Test) (i : Fin n),
      word v f = u ++ (a,g) :: t ∧
      word (Flux.hit o D i v) f = parW o u ++ (D a,g) :: t ∧
      f i = g ∧ ∀ j, j ≠ i → (v j, f j) ∈ u ++ t := by
  induction u with
  | nil =>
    let v := fun j : Fin t.length => (t.get j).1
    let f := fun j : Fin t.length => (t.get j).2
    have hw : word v f = t := List.ofFn_get t
    have he : Flux.hit o D 0 (Fin.cons a v) = Fin.cons (D a) v := by
      funext j
      cases j using Fin.cases <;> simp [Flux.hit]
    refine ⟨_, Fin.cons a v, Fin.cons g f, 0, ?_, ?_, Fin.cons_zero _ _, ?_⟩
    · rw [cons_word, hw, List.nil_append]
    · rw [he, cons_word, hw]; rfl
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j =>
      simp only [List.nil_append, Fin.cons_succ]
      exact List.get_mem t j
  | cons b u ih =>
    obtain ⟨n,v,f,i,hw,hh,hi,hj⟩ := ih
    have he : Flux.hit o D i.succ (Fin.cons b.1 v) =
        Fin.cons (o.par b.1) (Flux.hit o D i v) := by
      funext j
      cases j using Fin.cases <;> simp [Flux.hit, Fin.succ_lt_succ_iff]
    refine ⟨_, Fin.cons b.1 v, Fin.cons b.2 f, i.succ, ?_, ?_, ?_, ?_⟩
    · rw [cons_word,hw]; rfl
    · rw [he,cons_word,hh]; rfl
    · rw [Fin.cons_succ,hi]
    intro j h
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.cons_succ,Fin.cons_succ,List.cons_append]
      exact List.mem_cons_of_mem _ (hj j (fun e => h (congrArg Fin.succ e)))

omit [AddCommGroup V] [Module ℂ V] in
/-- A locally constant test has derivative supported away from every field. -/
theorem disjoined_der (h : Disjoined (word v f)) (hc : HasCompactSupport χ)
    (hl : ∀ j, ∀ x ∈ tsupport (f j), ∃ c : ℂ, ∀ᶠ p in 𝓝 x, χ p = c)
    (a : V) (μ : Fin 4) : Disjoined ((a,der μ χ) :: word v f) := by
  have hs : tsupport (der μ χ) ⊆ tsupport χ := SchwartzMap.tsupport_lineDerivOp_subset _ _
  refine ⟨List.forall_mem_cons.mpr ⟨hc.isCompact.of_isClosed_subset
    (isClosed_tsupport _) hs, h.1⟩, List.pairwise_cons.mpr ⟨?_, h.2⟩⟩
  intro e he
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
  refine Set.disjoint_right.mpr fun x hx => notMem_tsupport_iff_eventuallyEq.mpr ?_
  obtain ⟨c,hc'⟩ := hl j x hx
  filter_upwards [hc'.eventually_nhds] with y hy
  have hy' : ⇑χ =ᶠ[𝓝 y] Function.const Space c := hy
  change der μ χ y = 0
  rw [der, SchwartzMap.lineDerivOp_apply_eq_fderiv, hy'.fderiv_eq, fderiv_const]
  rfl

theorem integrated (E : Smooth W G) (B : Flux.Bump o G J D)
    (h : Disjoined (word v f)) (i : Fin k) (hc : HasCompactSupport χ)
    (hr : ∀ x, conj (χ x) = χ x)
    (h₁ : ∀ x ∈ tsupport (f i), ∀ᶠ p in 𝓝 x, χ p = 1)
    (h₀ : ∀ j, j ≠ i → ∀ x ∈ tsupport (f j), ∀ᶠ p in 𝓝 x, χ p = 0) :
    shellFlux W J χ (word v f) = W (word (Flux.hit o D i v) f) := by
  have hl (j : Fin k) (x) (hx : x ∈ tsupport (f j)) :
      ∃ c : ℂ, ∀ᶠ p in 𝓝 x, χ p = c := by
    by_cases hj : j = i
    · subst j
      exact ⟨1,h₁ x hx⟩
    exact ⟨0,h₀ j hj x hx⟩
  have hv (μ : Fin 4) := value_cons E (disjoined_der h hc hl (J μ) μ)
  let F := fun μ x => wt μ * insert G (J μ) (der μ χ) v f x
  have hi (μ : Fin 4) (_ : μ ∈ Finset.univ) : Integrable (F μ) :=
    (hv μ).1.const_mul _
  have hw (μ : Fin 4) :
      wt μ * W ((J μ, der μ χ) :: word v f) = ∫ x, F μ x := by
    rw [(hv μ).2, ← integral_const_mul]
  unfold shellFlux
  simp_rw [hw]
  rw [← integral_finsetSum _ hi, ← integral_neg, value_word E (change_labels h _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change -(∑ μ, F μ x) = product f x * G k x (Flux.hit o D i v)
  by_cases hx : product f x = 0
  · simp [F, insert, hx]
  have hm : x ∈ Assembly.box f := Assembly.mem_box hx
  have hs := Set.mem_univ_pi.mp hm
  have he := B k v x (Assembly.injective h hm) i (re ∘ χ)
    (reCLM.contDiff.comp (χ.smooth ⊤)) (hc.comp_left (g := re) rfl)
    ((h₁ _ (hs i)).mono fun p hp => by simp [hp])
    (fun j hj => (h₀ j hj _ (hs j)).mono fun p hp => by simp [hp])
  rw [← he, mul_neg, Finset.mul_sum]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [F, insert, der_real hr, wt, Flux.Bump.weight]
  exact mul_left_comm _ _ _

end A_Field

theorem fieldNode : FieldNode := by
  intro V _ _ o W G d J D E hd _ hc u t a g χ h sh
  obtain ⟨n,v,f,i,hw,hh,hi,hj⟩ := A_Field.index o D u t a g
  rw [← hw] at h ⊢
  rw [← hh]
  refine A_Field.integrated E (A_Field.bump E hd hc) h i sh.compact sh.real ?_ ?_
  · rw [hi]
    exact sh.one (a,g) List.mem_cons_self
  · intro j hji x hx
    exact notMem_tsupport_iff_eventuallyEq.mp
      (Set.disjoint_right.mp (sh.off _ (hj j hji)) hx)

end
end TargetReconstruction.LowerAlgebra
