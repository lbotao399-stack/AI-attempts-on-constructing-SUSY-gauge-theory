import WardDag.AngularFinite
import WardLib.Pole

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open WardProof.Pole

/-- N6, no hypothesis. -/
theorem WardProof.AngularFinite : Ward.AngularFinite := by
  intro T h n m S V hV W hW
  obtain ⟨d₁, e₁, f₁, m₁, x₁⟩ := coords h n
  obtain ⟨d₂, e₂, f₂, m₂, x₂⟩ := coords h m
  obtain ⟨d₃, e₃, f₃, m₃, x₃⟩ := coords h S.order
  choose p₁ hp₁ using fun i => poly_rot h V (f₁ i) true
  choose p₂ hp₂ using fun i => poly_rot h W (f₂ i) true
  choose p₃ hp₃ using fun k l => poly_rot h (e₃ k) (f₃ l) false
  simp only [if_true] at hp₁ hp₂
  simp only [Bool.false_eq_true, if_false] at hp₃
  -- the value at the pole
  let c₀ (i : Fin d₁) (j : Fin d₂) (s : ℝ) : ℂ := S.cAt (e₁ i) (e₂ j) s pole
  let D₀ (i : Fin d₁) (j : Fin d₂) (s : ℝ) : T.L := S.dAt (e₁ i) (e₂ j) s pole
  have cov (s : ℝ) (w : E4) (hw : ‖w‖ = 1) :
      S.cAt V W s w = ∑ i, ∑ j, (p₁ i).eval (fun μ => (w μ : ℂ)) * (p₂ j).eval (fun μ => (w μ : ℂ)) * c₀ i j s ∧
      S.dAt V W s w = ∑ i, ∑ j, ((p₁ i).eval (fun μ => (w μ : ℂ)) * (p₂ j).eval (fun μ => (w μ : ℂ))) •
        T.rot (A w hw, 1) (D₀ i j s) := by
    have bk (X : T.L) : T.rot (A w hw, 1) (T.rot ((A w hw)⁻¹, 1) X) = X := by
      rw [← Module.End.mul_apply, ← map_mul]; simp [← Prod.one_eq_mk]
    have k := S.covariant (A w hw) 1 (A_unitary w hw) (one_mem _) ((s / 2) • pole) (-((s / 2) • pole))
      ((s / 2) • w) (-((s / 2) • w)) (by simp [euc_smul, euc_pole, A]) (by simp [euc_smul, euc_neg, euc_pole, A])
      _ (h.rot_dim ((A w hw)⁻¹, 1) n V hV) _ (h.rot_dim ((A w hw)⁻¹, 1) m W hW)
    rw [bk, bk] at k
    have a₁ := x₁ _ (h.rot_dim ((A w hw)⁻¹, 1) n V hV)
    have a₂ := x₂ _ (h.rot_dim ((A w hw)⁻¹, 1) m W hW)
    simp only [hp₁] at a₁
    simp only [hp₂] at a₂
    rw [a₁, a₂] at k
    refine ⟨k.1.trans ?_, k.2.trans ?_⟩
    · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [c₀, Theory.ShortDistance.cAt]; ring
    · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [D₀, Theory.ShortDistance.dAt, smul_smul]; congr 1; ring
  -- index set: scalar terms, and label terms
  let ι := (Fin d₁ × Fin d₂) ⊕ (Fin d₁ × Fin d₂ × Fin d₃ × Fin d₃)
  let P : ι → MvPolynomial (Fin 4) ℂ := Sum.elim (fun q => p₁ q.1 * p₂ q.2)
    fun q => p₁ q.1 * p₂ q.2.1 * p₃ q.2.2.1 q.2.2.2
  let a : ι → ℝ → ℂ := Sum.elim (fun q => c₀ q.1 q.2) fun _ _ => 0
  let Z : ι → ℝ → T.L := Sum.elim (fun _ _ => 0) fun q s => f₃ q.2.2.1 (D₀ q.1 q.2.1 s) • e₃ q.2.2.2
  have DM (i j s) : D₀ i j s ∈ T.dim S.order := S.D_mem _ _ _ (m₁ i) _ (m₂ j)
  let φ := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, P ∘ φ, a ∘ φ, Z ∘ φ, fun s s0 s1 w hw => ⟨?_, ?_⟩, fun k => ?_⟩
  · rw [(cov s w hw).1]
    refine Eq.trans ?_ (φ.sum_comp fun q => (P q).eval (fun μ => (w μ : ℂ)) * a q s).symm
    simp [ι, P, a, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · rw [(cov s w hw).2]
    refine Eq.trans ?_ (φ.sum_comp fun q => (P q).eval (fun μ => (w μ : ℂ)) • Z q s).symm
    simp only [ι, P, Z, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, smul_zero,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have tail : T.rot (A w hw, 1) (D₀ i j s) =
        ∑ k, ∑ l, (f₃ k (D₀ i j s) * (p₃ k l).eval fun μ => (w μ : ℂ)) • e₃ l := by
      refine (congrArg (T.rot (A w hw, 1)) (x₃ _ (DM i j s))).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      refine (congrArg (fun X => f₃ k (D₀ i j s) • X) (x₃ _ (h.rot_dim (A w hw, 1) _ _ (m₃ k)))).trans ?_
      simp only [hp₃, Finset.smul_sum, smul_smul]
    rw [tail]
    simp only [Finset.smul_sum, smul_smul, map_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by congr 1; ring
  · have path : ContinuousOn (fun s : ℝ => (((s / 2) • pole, -((s / 2) • pole)) : E4 × E4))
        (Set.Ioc 0 (S.r₀ (1 / 2))) := by fun_prop
    have maps : Set.MapsTo (fun s : ℝ => (((s / 2) • pole, -((s / 2) • pole)) : E4 × E4))
        (Set.Ioc 0 (S.r₀ (1 / 2))) (Theory.Shape (1 / 2) (S.r₀ (1 / 2))) := fun s hs => (shape _ hs.1 hs.2).1
    generalize hq : φ k = q
    simp only [Function.comp_apply, hq]
    rcases q with ⟨i, j⟩ | ⟨i, j, l, r⟩
    · refine ⟨fun s => zero_mem _, ?_, fun ℓ => ⟨by simp [Z]; exact continuousOn_const, ?_⟩⟩
      · exact (S.continuous (1 / 2) _ (m₁ i) _ (m₂ j) 0).1.comp path maps
      · obtain ⟨C, K, hC⟩ := S.growth (1 / 2) _ (m₁ i) _ (m₂ j) 0
        refine ⟨C, K, fun s s0 s1 => ?_⟩
        have t := hC _ _ (shape _ s0 s1).1
        rw [(shape _ s0 s1).2] at t
        exact ⟨t.1, by simpa [Z] using t.2⟩
    · have ev (ℓ : T.L →ₗ[ℂ] ℂ) (s) : ℓ (Z (Sum.inr (i, j, l, r)) s) =
          (ℓ (e₃ r) • f₃ l) (D₀ i j s) := by simp [Z, mul_comm]
      refine ⟨fun s => Submodule.smul_mem _ _ (m₃ r), by simp only [a, Sum.elim_inr]; exact continuousOn_const,
        fun ℓ => ⟨?_, ?_⟩⟩
      · simp only [ev]
        generalize ℓ (e₃ r) • f₃ l = g
        have t := (S.continuous (1 / 2) _ (m₁ i) _ (m₂ j) g).2.comp path maps
        exact t
      · obtain ⟨C, K, hC⟩ := S.growth (1 / 2) _ (m₁ i) _ (m₂ j) (ℓ (e₃ r) • f₃ l)
        refine ⟨C, K, fun s s0 s1 => ?_⟩
        have t := hC _ _ (shape _ s0 s1).1
        rw [(shape _ s0 s1).2] at t
        refine ⟨?_, by rw [ev]; exact t.2⟩
        simp only [a, Sum.elim_inr, norm_zero]; exact (norm_nonneg _).trans t.1

end GoT
