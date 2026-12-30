import TargetReconstruction.WickClause.Words

/-!
# Products of two continued functions

For two increasing sequences `s`, `t` that together list all places, the product `continued (l ∘ s) (z ∘ s) * continued (l ∘ t) (z ∘ t)` has the
product of the vacuum expectation values as its boundary value, and the product of the Schwinger functions as its Euclidean integral.
-/

namespace TargetReconstruction.Wick
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

variable {n a b : ℕ} {s : Fin a → Fin n} {t : Fin b → Fin n}

/-! ## Fubini -/

/-- The points at the places `s` and the points at the places `t`. -/
def splitEquiv (h : Function.Bijective (Sum.elim s t)) : (Fin n → Space) ≃ᵐ (Fin a → Space) × (Fin b → Space) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Space) (Equiv.ofBijective _ h)).symm.trans (MeasurableEquiv.sumPiEquivProdPi fun _ => Space)

theorem splitEquiv_apply (h : Function.Bijective (Sum.elim s t)) (x : Fin n → Space) : splitEquiv h x = (x ∘ s, x ∘ t) := rfl

theorem splitEquiv_preserving (h : Function.Bijective (Sum.elim s t)) : MeasurePreserving (splitEquiv h) volume volume :=
  ((volume_measurePreserving_piCongrLeft (fun _ => Space) (Equiv.ofBijective _ h)).symm _).trans
    (volume_measurePreserving_sumPiEquivProdPi fun _ => Space)

theorem integral_split (h : Function.Bijective (Sum.elim s t)) (A : (Fin a → Space) → ℂ) (B : (Fin b → Space) → ℂ) :
    ∫ x : Fin n → Space, A (x ∘ s) * B (x ∘ t) = (∫ x, A x) * ∫ x, B x := by
  rw [← integral_prod_mul]
  exact (splitEquiv_preserving h).integral_comp' fun p : (Fin a → Space) × (Fin b → Space) => A p.1 * B p.2

theorem integrable_split (h : Function.Bijective (Sum.elim s t)) {A : (Fin a → Space) → ℂ} {B : (Fin b → Space) → ℂ}
    (hA : Integrable A) (hB : Integrable B) : Integrable fun x : Fin n → Space => A (x ∘ s) * B (x ∘ t) :=
  ((splitEquiv_preserving h).integrable_comp_emb (splitEquiv h).measurableEmbedding).mpr (hA.mul_prod hB)

theorem prod_split (h : Function.Bijective (Sum.elim s t)) (F : Fin n → ℂ) : ∏ j, F j = (∏ i, F (s i)) * ∏ i, F (t i) := by
  rw [← (Equiv.ofBijective _ h).prod_comp, Fintype.prod_sum_type]; rfl

/-! ## Boundary values -/

/-- The places `s` have equal distances, so that `shifted` restricts to `shifted` up to a common time. -/
def Spaced (s : Fin a → Fin n) : Prop := ∃ d > (0:ℝ), ∃ c : ℝ, ∀ i, (n:ℝ) - (s i).val = d * ((a:ℝ) - i.val) + c

theorem restrict_mem (hs : StrictMono s) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ tube n) : z ∘ s ∈ tube a :=
  fun i j ij => hz (s i) (s j) (hs ij)

variable {T : QuantumTheory}

/-- The factor of the places `s`. -/
def part (T : QuantumTheory) (l : Fin n → Field) (s : Fin a → Fin n) (z : Fin n → Fin 4 → ℂ) : ℂ := T.continued (l ∘ s) (z ∘ s)

theorem part_holomorphic (hT : IsWightman T) (l : Fin n → Field) (hs : StrictMono s) : DifferentiableOn ℂ (part T l s) (tube n) :=
  (hT.analytic (l ∘ s)).comp (f := fun z : Fin n → Fin 4 → ℂ => z ∘ s)
    (differentiable_pi.mpr fun i => differentiable_apply (s i)).differentiableOn fun _ hz => restrict_mem hs hz

/-- On the shifted points the factor is the boundary family of its own places at a rescaled distance. -/
theorem part_shifted (hT : IsWightman T) (l : Fin n → Field) {d c : ℝ} (d0 : 0 < d)
    (h : ∀ i, (n:ℝ) - (s i).val = d * ((a:ℝ) - i.val) + c) {ε : ℝ} (ε0 : 0 < ε) (x : Fin n → Space) :
    part T l s (shifted ε x) = T.continued (l ∘ s) (shifted (d * ε) (x ∘ s)) := by
  rw [← continued_up hT (l ∘ s) (-((ε * c : ℝ) * I)) (shifted_mem (x ∘ s) (mul_pos d0 ε0)), part]
  congr 1
  funext i μ
  by_cases hμ : μ = 3
  · subst hμ
    have e : ε * ((n:ℝ) - (s i).val) = d * ε * ((a:ℝ) - i.val) + ε * c := by rw [h i]; ring
    simp only [shifted, up, Function.comp_apply, if_true, e]; push_cast; ring
  · simp [shifted, up, hμ]

/-- The boundary value of the product. -/
theorem boundary_split (hT : IsWightman T) (l : Fin n → Field) (hst : Function.Bijective (Sum.elim s t)) (hs : Spaced s) (ht : Spaced t)
    (h : Fin n → Test) :
    (∀ ε > 0, Integrable fun x : Fin n → Space => (∏ j, h j (x j)) * (part T l s (shifted ε x) * part T l t (shifted ε x))) ∧
    Tendsto (fun ε => ∫ x : Fin n → Space, (∏ j, h j (x j)) * (part T l s (shifted ε x) * part T l t (shifted ε x))) (𝓝[>] 0)
      (𝓝 (vev hT (l ∘ s) (h ∘ s) * vev hT (l ∘ t) (h ∘ t))) := by
  obtain ⟨d, d0, c, hd⟩ := hs
  obtain ⟨d', d0', c', hd'⟩ := ht
  have bs := hT.boundary (l ∘ s) (h ∘ s)
  have bt := hT.boundary (l ∘ t) (h ∘ t)
  have e : ∀ ε > 0, (fun x : Fin n → Space => (∏ j, h j (x j)) * (part T l s (shifted ε x) * part T l t (shifted ε x))) =
      fun x => (fun y : Fin a → Space => (∏ i, (h ∘ s) i (y i)) * T.continued (l ∘ s) (shifted (d * ε) y)) (x ∘ s) *
        (fun y : Fin b → Space => (∏ i, (h ∘ t) i (y i)) * T.continued (l ∘ t) (shifted (d' * ε) y)) (x ∘ t) := by
    intro ε ε0; funext x
    rw [part_shifted hT l d0 hd ε0, part_shifted hT l d0' hd' ε0, prod_split hst fun j => h j (x j)]
    simp only [Function.comp_apply]; ring
  have scale : ∀ r : ℝ, 0 < r → Tendsto (fun ε => r * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    intro r r0
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε => mul_pos r0 hε⟩
    have k : Continuous fun ε : ℝ => r * ε := by fun_prop
    simpa using (k.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨fun ε ε0 => ?_, ?_⟩
  · rw [e ε ε0]; exact integrable_split hst (bs.1 _ (mul_pos d0 ε0)) (bt.1 _ (mul_pos d0' ε0))
  · refine ((bs.2.comp (scale d d0)).mul (bt.2.comp (scale d' d0'))).congr' (eventually_mem_nhdsWithin.mono fun ε ε0 => ?_)
    exact ((congrArg (fun F => ∫ x : Fin n → Space, F x) (e ε ε0)).trans (integral_split hst
      (fun y : Fin a → Space => (∏ i, (h ∘ s) i (y i)) * T.continued (l ∘ s) (shifted (d * ε) y))
      (fun y : Fin b → Space => (∏ i, (h ∘ t) i (y i)) * T.continued (l ∘ t) (shifted (d' * ε) y)))).symm

/-! ## Euclidean integrals -/

theorem euclidean_mem {y : Fin n → Space} (h : ∀ i j, i < j → y j 3 < y i 3) : euclidean y ∈ tube n := by
  refine mem_tube_of_time (fun i j ij => ?_) fun i j μ hμ => by simp [euclidean, hμ]
  have := h i j ij
  simp [euclidean]; linarith

theorem continuous_euclidean : Continuous (euclidean (k:=n)) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  unfold euclidean; split_ifs <;> fun_prop

/-- A function on the tube is integrable against ordered tests with compact support at Euclidean points. -/
theorem euclid_integrable {F : (Fin n → Fin 4 → ℂ) → ℂ} (hF : ContinuousOn F (tube n)) {f : Fin n → Test}
    (hf : ∀ j, HasCompactSupport (f j)) (ho : ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), y 3 < x 3) (c : ℂ) :
    Integrable fun y : Fin n → Space => (∏ j, f j (y j)) * c * F (euclidean y) := by
  have m : ∀ y ∈ Set.pi univ fun j => tsupport (f j), euclidean y ∈ tube n := fun y hy =>
    euclidean_mem fun i j ij => ho i j ij _ (hy i (mem_univ i)) _ (hy j (mem_univ j))
  have k : ContinuousOn (fun y : Fin n → Space => (∏ j, f j (y j)) * c * F (euclidean y)) (Set.pi univ fun j => tsupport (f j)) :=
    ((continuous_prod f).mul continuous_const).continuousOn.mul (hF.comp continuous_euclidean.continuousOn m)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp (k.integrableOn_compact (isCompact_supports hf))
  intro y hy
  by_contra q
  exact hy (by simp only [prod_eq_zero f q, zero_mul])

/-- The Euclidean integral of the product. -/
theorem euclid_split (l : Fin n → Field) (hst : Function.Bijective (Sum.elim s t)) (f : Fin n → Test) :
    ∫ y : Fin n → Space, (∏ j, f j (y j)) * (∏ j, timeFactor (l j)) * (part T l s (euclidean y) * part T l t (euclidean y)) =
      T.schwinger (l ∘ s) (fun y => ∏ i, f (s i) (y i)) * T.schwinger (l ∘ t) (fun y => ∏ i, f (t i) (y i)) := by
  rw [QuantumTheory.schwinger, QuantumTheory.schwinger, ← integral_split hst]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have es : ∀ {m : ℕ} (r : Fin m → Fin n), part T l r (euclidean y) = T.continued (l ∘ r) (euclidean (y ∘ r)) := fun r => rfl
  simp only [es, prod_split hst fun j => f j (y j), prod_split hst fun j => timeFactor (l j), Function.comp_apply]
  ring

end
end TargetReconstruction.Wick
