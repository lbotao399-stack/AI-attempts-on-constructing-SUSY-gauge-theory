import TargetReconstruction.Statements.LabelSection

/-! # Fields and correlations from an equivariant section of the raw labels -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

variable {V : Type}

private def rawWord {R : Type} (s : V → R) (w : Word V) : Word R := w.map fun e => (s e.1, e.2)

private theorem rawApart {R : Type} (s : V → R) {w : Word V} {d ε : ℝ} (hw : Apart d ε w) : Apart d ε (rawWord s w) := by
  simpa only [Apart, rawWord, List.forall_mem_map, List.pairwise_map] using hw

private theorem rawSeparate {R : Type} (s : V → R) {w : Word V} {d : ℝ} (hw : Separate d w) : Separate d (rawWord s w) := by
  obtain ⟨ε, hε, ha⟩ := hw
  exact ⟨ε, hε, rawApart s ha⟩

variable [AddCommGroup V] [Module ℂ V] {o : Ops V}

private theorem value_zero_label {M : ℕ+} (F : SiteFields o M) (d β : ℝ) (c : SU2 → ℝ) (u u' : Word V) (f : Test) :
    F.value d β c (u ++ (0, f) :: u') = 0 := by
  have hz (U : GaugeField (M * 2)) : F.smeared d 0 f U = 0 := by
    simp [SiteFields.smeared]
  simp only [SiteFields.value, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hz,
    zero_mul, mul_zero, expectation, latticeIntegral, map_zero, integral_zero, zero_div]

private theorem nullAt_zero_label {d : ℝ} {β : ℕ → ℝ} {c : SU2 → ℝ} {M : ℕ → ℕ+} (F : ∀ n, SiteFields o (M n)) {S : Word V → ℂ}
    (h : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) : NullAt d S 0 := by
  intro u u' f hw
  have lim := h _ hw
  simp only [value_zero_label] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

variable {t : (Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}

private structure FixesRaw (X : RawFields o t c p N β Z) (σ : V →ₗ[ℂ] X.R) : Prop where
  right : ∀ v, X.π (σ v) = v
  act : ∀ (g : X.E) (a : V → V), (∀ r, X.π (g • r) = a (X.π r)) → ∀ v, σ (a v) = g • σ v
  target : ∀ u, σ (t u) = X.b u

private theorem chooseRaw (h : SectionFixing) (X : RawFields o t c p N β Z) : ∃ σ, FixesRaw X σ := by
  have stable : ∀ g : X.E, ∀ r ∈ LinearMap.range X.b, g • r ∈ LinearMap.range X.b := by
    rintro g _ ⟨u, rfl⟩
    obtain ⟨u', hu'⟩ := X.stable g u
    exact ⟨u', hu'.symm⟩
  have faithful : ∀ r ∈ LinearMap.range X.b, X.π r = 0 → r = 0 := by
    rintro _ ⟨u, rfl⟩ hu
    exact X.faithful u ((X.label u).symm.trans hu)
  obtain ⟨σ, hs, he, hb⟩ := h X.E X.R V X.s X.π (LinearMap.range X.b) X.semilinear X.onto X.kernel stable faithful
  refine ⟨σ, hs, ?_, ?_⟩
  · intro g a ha v
    simpa only [ha, hs] using he g (σ v)
  · intro u
    rw [← X.label, hb _ (LinearMap.mem_range_self X.b u)]

variable {X : RawFields o t c p N β Z} {σ : V →ₗ[ℂ] X.R}

private def rawSites (hσ : FixesRaw X σ) (m n : ℕ) : SiteFields o (N m n) where
  φ := (X.Φ m n).comp σ
  tame v := X.tame m n (σ v)
  parity v x U := by
    rw [LinearMap.comp_apply, hσ.act X.P o.par X.par]
    exact X.parity m n (σ v) x U
  step μ v x U := by
    simp only [LinearMap.comp_apply, X.step, apply_ite σ, hσ.act X.P o.par X.par]

private theorem rawCutoffs (hσ : FixesRaw X σ) (m : ℕ) (w : Word V) (hw : Separate (p m) w) :
    Tendsto (fun n => (rawSites hσ m n).value (p m) (β m n) c w) atTop (𝓝 (X.S m (rawWord σ w))) := by
  refine (X.cutoffs m _ (rawSeparate σ hw)).congr' (Eventually.of_forall fun n => ?_)
  simp only [SiteFields.value, SiteFields.smeared, rawSites, LinearMap.comp_apply, hσ.act X.P o.par X.par,
    rawWord, List.map_map, Function.comp_def]

private def rawValues (X : RawFields o t c p N β Z) (σ : V →ₗ[ℂ] X.R) (m : ℕ) (w : Word V) : ℂ := X.S m (rawWord σ w)

private theorem rawTurns (hσ : FixesRaw X σ) (hstar : ∀ v, o.star (o.star v) = v)
    (hrot : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, o.star (o.rot (A,B) v) = o.rot (A',B') (o.star v))
    (m : ℕ) : TurnLaws o (p m) (rawValues X σ m) := by
  have hz : NullAt (p m) (rawValues X σ m) 0 :=
    nullAt_zero_label (β := β m) (c := c) (rawSites hσ m) (rawCutoffs hσ m)
  constructor
  · intro A B hAB w w' hw hturn
    obtain ⟨g, hg, hS⟩ := X.rotation A B hAB
    apply hS m _ _ (rawSeparate σ hw)
    rw [rawWord, rawWord, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.Forall₂.imp (fun e e' he => ⟨(congrArg σ he.1).trans (hσ.act g (o.rot (A,B)) hg e.1), he.2⟩) hturn
  · intro v
    rw [hstar, sub_self]
    exact hz
  · intro A B A' B' hAB hB hA v
    rw [hrot A B A' B' hAB hB hA, sub_self]
    exact hz

private theorem rawRemaining (hσ : FixesRaw X σ) (hp : Tendsto p atTop atTop)
    (hc : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ) : Remaining o p (rawValues X σ) := by
  classical
  refine ⟨hp, hc, ?_, ?_⟩
  · intro m k a w w' hw hr
    obtain ⟨θ, hθ, hpos⟩ := X.reflection
    have h := hpos m k a (fun i => rawWord σ (w i)) (fun i => rawWord σ (w' i))
    simp only [rawValues, rawWord, List.map_append]
    apply h
    · intro i
      refine ⟨rawSeparate σ (hw i).1, ?_⟩
      rw [rawWord, List.forall_mem_map]
      exact (hw i).2
    · intro i
      rw [rawWord, rawWord, ← List.map_reverse, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      have hi := hr i
      unfold Reflected at hi
      exact hi.imp fun e e' he => ⟨(congrArg σ he.1).trans (hσ.act θ o.star hθ e.1), he.2⟩
  · intro A
    obtain ⟨C, K, j, hmany⟩ := X.many (A.image σ)
    refine ⟨C, K, j, hmany.mono ?_⟩
    intro m hm ε w hε hε' hA ha hbox
    have hmem : ∀ e ∈ rawWord σ w, e.1 ∈ A.image σ := by
      rw [rawWord, List.forall_mem_map]
      exact fun e he => Finset.mem_image_of_mem σ (hA e he)
    have h := hm ε _ hε hε' hmem (rawApart σ ha) (by rw [rawWord, List.forall_mem_map]; exact hbox)
    simpa only [rawValues, rawWord, List.map_map, Function.comp_def] using h

private theorem rawLimit (hσ : FixesRaw X σ) (W : Word V → ℂ)
    (hW : ∀ w : Word X.R, Disjoined w → Tendsto (fun m => X.S m w) atTop (𝓝 (W (w.map fun e => (X.π e.1, e.2)))))
    (w : Word V) (hw : Disjoined w) : Tendsto (fun m => rawValues X σ m w) atTop (𝓝 (W w)) := by
  have hd : Disjoined (rawWord σ w) := by
    simpa only [Disjoined, rawWord, List.forall_mem_map, List.pairwise_map] using hw
  have hπ : (rawWord σ w).map (fun e => (X.π e.1, e.2)) = w := by
    simp only [rawWord, List.map_map, Function.comp_def, hσ.right, Prod.mk.eta]
    exact congrFun List.map_id_fun w
  simpa only [rawValues, hπ] using hW _ hd

/-- One section fixes the target fields at every cutoff and carries the raw correlations to the quotient labels. -/
theorem fieldsFromRaw_of (h : SectionFixing) : FieldsFromRaw := by
  intro V _ _ o t c p N β Z hstar hrot hp hc X
  obtain ⟨σ, hσ⟩ := chooseRaw h X
  refine ⟨σ, hσ.right, rawSites hσ, rawValues X σ, fun _ _ _ _ _ => rfl, fun _ _ => rfl, ?_,
    rawCutoffs hσ, rawTurns hσ hstar hrot, rawRemaining hσ hp hc, rawLimit hσ⟩
  intro m n l x U
  simp only [rawSites, LinearMap.comp_apply, hσ.target, X.target]

end
end TargetReconstruction
