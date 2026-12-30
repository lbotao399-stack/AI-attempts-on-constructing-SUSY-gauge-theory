import WardDag.AngularFinite
import WardLib.PolyFin
import WardLib.Pole
import WardLib.SheetSpace
noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology

/-! One table of linear maps on tensors for the coefficients of all fields of dimension 7 with one fixed field.
Used by T10. -/
namespace GoT.WardLib.SheetSpace
open Tens GoT Theory

variable {T : Theory}

/-- one pair of fields -/
theorem tab1 (AF : Ward.AngularFinite) (h : Core T) {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} (hV : V ∈ T.dim n)
    (hW : W ∈ T.dim m) : ∀ᶠ D in atTop, ∃ (G : ℝ → E D →ₗ[ℂ] T.L) (H : Fin 4 → ℝ → E D →ₗ[ℂ] T.L),
    (∀ s x, G s x ∈ T.dim S.order) ∧ (∀ ν s x, H ν s x ∈ T.dim S.order) ∧
    ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ (w : E4) (η : Fin 4 → ℂ), ‖w‖ = 1 →
      G s (ten D (pt (cx w) η)) = S.dAt V W s w ∧ ∀ ν, H ν s (ten D (pt (cx w) η)) = η ν • S.dAt V W s w := by
  obtain ⟨K, p, a, Z, h1, h2⟩ := AF T h n m S V hV W hW
  let P : Fin K × Option (Fin 4) → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ := fun k => match k.2 with
    | none => MvPolynomial.rename Sum.inl (p k.1)
    | some ν => MvPolynomial.rename Sum.inl (p k.1) * MvPolynomial.X (Sum.inr ν)
  filter_upwards [polys P] with D ⟨ℓ, hℓ⟩
  have e0 (k) (w η : Fin 4 → ℂ) : ℓ (k, none) (ten D (pt w η)) = (p k).eval w := by
    rw [hℓ]; simp only [P, MvPolynomial.eval_rename]; rfl
  have e1 (k ν) (w η : Fin 4 → ℂ) : ℓ (k, some ν) (ten D (pt w η)) = (p k).eval w * η ν := by
    rw [hℓ]; simp only [P, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X]; rfl
  refine ⟨fun s => ∑ k, (ℓ (k, none)).smulRight (Z k s), fun ν s => ∑ k, (ℓ (k, some ν)).smulRight (Z k s), ?_, ?_, ?_⟩
  · intro s x
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ((h2 k).1 s)
  · intro ν s x
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ((h2 k).1 s)
  · intro s s0 s1 w η hw
    refine ⟨?_, fun ν => ?_⟩
    · rw [(h1 s s0 s1 w hw).2, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.smulRight_apply, e0]; rfl
    · rw [(h1 s s0 s1 w hw).2, LinearMap.sum_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.smulRight_apply, e1, smul_smul, mul_comm]; rfl

/-- The table: `L`, `Lν` for the pair `(V, W)`, linear in `V`. `sw` exchanges the two fields. -/
structure Table {n m : ℕ} (S : T.ShortDistance n m) (W : T.L) (D : ℕ) where
  G : ℝ → T.L →ₗ[ℂ] E D →ₗ[ℂ] T.L
  H : Fin 4 → ℝ → T.L →ₗ[ℂ] E D →ₗ[ℂ] T.L
  G' : ℝ → T.L →ₗ[ℂ] E D →ₗ[ℂ] T.L
  H' : Fin 4 → ℝ → T.L →ₗ[ℂ] E D →ₗ[ℂ] T.L
  mem : ∀ s V x, G s V x ∈ T.dim S.order ∧ G' s V x ∈ T.dim S.order
  memH : ∀ ν s V x, H ν s V x ∈ T.dim S.order ∧ H' ν s V x ∈ T.dim S.order
  eq : ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ V ∈ T.dim 7, ∀ (w : E4) (η : Fin 4 → ℂ), ‖w‖ = 1 →
    G s V (ten D (pt (cx w) η)) = S.dAt V W s w ∧ G' s V (ten D (pt (cx w) η)) = S.dAt W V s w
  eqH : ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ V ∈ T.dim 7, ∀ (w : E4) (η : Fin 4 → ℂ), ‖w‖ = 1 → ∀ ν,
    H ν s V (ten D (pt (cx w) η)) = η ν • S.dAt V W s w ∧ H' ν s V (ten D (pt (cx w) η)) = η ν • S.dAt W V s w

theorem table (AF : Ward.AngularFinite) (h : Core T) {n m : ℕ} (hn : 7 ≤ n) (hm : 7 ≤ m) (S : T.ShortDistance n m) {W : T.L}
    (hW : W ∈ T.dim n) (hW' : W ∈ T.dim m) : ∀ᶠ D in atTop, Nonempty (Table S W D) := by
  obtain ⟨d, e, f, he, hf⟩ := WardProof.Pole.coords h 7
  have a : ∀ᶠ D in atTop, ∀ i, _ := eventually_all.mpr fun i =>
    (tab1 AF h S (h.dim_mono hn (he i)) hW').and (tab1 AF h S hW (h.dim_mono hm (he i)))
  filter_upwards [a] with D a
  choose G H gm hm' g using fun i => (a i).1
  choose G' H' gm' hm'' g' using fun i => (a i).2
  let mk (X : Fin d → E D →ₗ[ℂ] T.L) : T.L →ₗ[ℂ] E D →ₗ[ℂ] T.L := ∑ i, (f i).smulRight (X i)
  have mk_ap (X) (V) (x) : mk X V x = ∑ i, f i V • X i x := by simp [mk, LinearMap.sum_apply]
  have mm (X : Fin d → E D →ₗ[ℂ] T.L) (hX : ∀ i x, X i x ∈ T.dim S.order) (V x) : mk X V x ∈ T.dim S.order := by
    rw [mk_ap]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hX i x)
  have l (V) (hV : V ∈ T.dim 7) (s w) : S.dAt V W s w = ∑ i, f i V • S.dAt (e i) W s w := by
    conv_lhs => rw [hf V hV]
    simp only [ShortDistance.dAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have r (V) (hV : V ∈ T.dim 7) (s w) : S.dAt W V s w = ∑ i, f i V • S.dAt W (e i) s w := by
    conv_lhs => rw [hf V hV]
    simp only [ShortDistance.dAt, map_sum, map_smul]
  refine ⟨⟨fun s => mk fun i => G i s, fun ν s => mk fun i => H i ν s, fun s => mk fun i => G' i s,
    fun ν s => mk fun i => H' i ν s, fun s V x => ⟨mm _ (fun i => gm i s) V x, mm _ (fun i => gm' i s) V x⟩,
    fun ν s V x => ⟨mm _ (fun i => hm' i ν s) V x, mm _ (fun i => hm'' i ν s) V x⟩, ?_, ?_⟩⟩
  · intro s s0 s1 V hV w η hw
    rw [mk_ap, mk_ap, l V hV, r V hV]
    exact ⟨Finset.sum_congr rfl fun i _ => by rw [(g i s s0 s1 w η hw).1],
      Finset.sum_congr rfl fun i _ => by rw [(g' i s s0 s1 w η hw).1]⟩
  · intro s s0 s1 V hV w η hw ν
    rw [mk_ap, mk_ap, l V hV, r V hV, Finset.smul_sum, Finset.smul_sum]
    exact ⟨Finset.sum_congr rfl fun i _ => by rw [(g i s s0 s1 w η hw).2, smul_comm],
      Finset.sum_congr rfl fun i _ => by rw [(g' i s s0 s1 w η hw).2, smul_comm]⟩

end GoT.WardLib.SheetSpace
