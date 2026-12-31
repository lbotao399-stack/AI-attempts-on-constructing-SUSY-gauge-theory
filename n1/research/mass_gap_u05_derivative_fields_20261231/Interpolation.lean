import DerivativeFields.Duality

/-! # A common set of determining probes -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open Module
variable {X I : Type} [AddCommGroup X] [Module ℂ X]
open LatticeDag.Xi
variable {q : I → Dual ℂ X} {b : I → ℂ}
variable {R₀ : I → X → ℕ → ℕ → ℂ} {T : I → ℕ → ℕ → ℂ}
variable {m r : ℕ}

/-! Choose a determining list of probes independently of any target. -/

theorem sampling [FiniteDimensional ℂ X] (q : I → Dual ℂ X)
    (sep : ∀ x : X, (∀ i, q i x = 0) → x = 0) :
    ∃ u : Fin (finrank ℂ X) → I, Injective u ∧ Bijective (LinearMap.pi (q ∘ u)) := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℂ q
  letI : Finite κ := hi.finite
  letI := Fintype.ofFinite κ
  have inj {ι : Type} (e : ι ≃ κ) : Injective (LinearMap.pi (q ∘ a ∘ e)) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    apply sep
    have sp : Submodule.span ℂ (Set.range q) ≤ LinearMap.ker (Dual.eval ℂ X x) := by
      rw [← hs, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective k
      exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hx) j)
    exact fun i => LinearMap.mem_ker.mp (sp (Submodule.subset_span (Set.mem_range_self i)))
  have he : Fintype.card κ = finrank ℂ X := by
    have hd : finrank ℂ (Dual ℂ X) = finrank ℂ X := by
      change finrank ℂ (X →ₗ[ℂ] ℂ) = _
      simp [finrank_linearMap ℂ ℂ X ℂ]
    exact le_antisymm (hi.fintype_card_le_finrank.trans_eq hd)
      ((LinearMap.finrank_le_finrank_of_injective (inj (Equiv.refl κ))).trans_eq (finrank_pi ℂ))
  let e := (Fintype.equivFinOfCardEq he).symm
  exact ⟨a ∘ e, ha.comp e.injective, inj e,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp (inj e)⟩

/-! A common set of probe rows and normalized columns in the image, including rank zero. -/

structure Anchor (q : I → Dual ℂ X) (u : Fin r → I) (w : Fin r → X) : Prop where
  inj : Injective u
  unit : ∀ j k, q (u j) (w k) = if j = k then 1 else 0
  separates : ∀ x : X, (∀ j, q (u j) x = 0) → ∀ p, q p x = 0

theorem anchor_exists [FiniteDimensional ℂ X] (q : I → Dual ℂ X) :
    ∃ (u : Fin (size q) → I) (w : Fin (size q) → X), Anchor q u w := by
  classical
  obtain ⟨u, hu, he, hs⟩ := sampling (seenRow q)
    (fun x hx => Subtype.ext (funext hx))
  have f (k : Fin (size q)) : ∃ x, ∀ j, q (u j) x = if j = k then 1 else 0 := by
    obtain ⟨⟨y,x,rfl⟩, e⟩ := hs (fun j => if j = k then 1 else 0)
    exact ⟨x, congrFun e⟩
  choose w hw using f
  refine ⟨u, w, hu, fun j k => hw k j, ?_⟩
  intro x hx p
  have e : (LinearMap.pi q).rangeRestrict x = 0 := by
    apply he
    rw [map_zero]
    exact funext hx
  exact congrFun (congrArg Subtype.val e) p

def combination (w : Fin r → X) (u : Fin r → I) (b : I → ℂ) : X :=
  ∑ j, b (u j) • w j

theorem Anchor.recover {u : Fin r → I} {w : Fin r → X} (h : Anchor q u w)
    (x : X) (p : I) : q p x = ∑ j, q (u j) x * q p (w j) := by
  have e (k : Fin r) : q (u k) (x - combination w u (fun i => q i x)) = 0 := by
    simp [combination, map_sum, h.unit]
  have a := h.separates _ e p
  simpa only [map_sub, sub_eq_zero, combination, map_sum, map_smul, smul_eq_mul] using a

theorem Anchor.solve {u : Fin r → I} {w : Fin r → X} (h : Anchor q u w) (b : I → ℂ) :
    (∃ x, ∀ p, q p x = b p) ↔ ∀ p, b p = ∑ j, b (u j) * q p (w j) := by
  constructor
  · rintro ⟨x,hx⟩ p
    simp_rw [← hx]
    exact h.recover x p
  intro f
  exact ⟨combination w u b, fun p => by
    simpa only [combination, map_sum, map_smul, smul_eq_mul] using (f p).symm⟩

/-! Prediction using only finite lattice readings at the same pair of cutoffs. -/

def order : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem raw_tendsto {F : ℕ → ℕ → ℂ} {b : ℂ} :
    (Tiny fun i N => F i N - b) ↔ Tendsto (fun p => F p.1 p.2) order (𝓝 b) := by
  simp only [Metric.tendsto_nhds, order, eventually_curry_iff, dist_eq_norm, Tiny]

def predict (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ)
    (u : Fin r → I) (w : Fin r → X) (p : I) (i N : ℕ) : ℂ :=
  ∑ j, T (u j) i N * R₀ p (w j) i N

theorem prediction_limit (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) (u : Fin r → I) (w : Fin r → X) (p : I) :
    Tiny fun i N => predict R₀ T u w p i N - ∑ j, b (u j) * q p (w j) := by
  apply raw_tendsto.mpr
  exact tendsto_finset_sum Finset.univ fun j _ =>
    (raw_tendsto.mp (hb (u j))).mul (raw_tendsto.mp (hq p (w j)))

def Predicts (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ)
    (u : Fin r → I) (w : Fin r → X) : Prop :=
  ∀ p, Tiny fun i N => T p i N - predict R₀ T u w p i N

theorem predicts_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) {u : Fin r → I} {w : Fin r → X}
    (h : Anchor q u w) :
    Predicts R₀ T u w ↔ FiniteFit R₀ T := by
  rw [finite_fit_iff hq hb, h.solve]
  exact forall_congr' fun p => tiny_match_iff (hb p) (prediction_limit hq hb u w p)

theorem predicted_solution (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) {u : Fin r → I} {w : Fin r → X}
    (h : Predicts R₀ T u w) (p : I) : q p (combination w u b) = b p := by
  simpa only [combination, map_sum, map_smul, smul_eq_mul] using
    ((tiny_match_iff (hb p) (prediction_limit hq hb u w p)).mp (h p)).symm

#print axioms DerivativeFields.sampling
#print axioms DerivativeFields.Anchor
#print axioms DerivativeFields.anchor_exists
#print axioms DerivativeFields.combination
#print axioms DerivativeFields.Anchor.recover
#print axioms DerivativeFields.Anchor.solve
#print axioms DerivativeFields.order
#print axioms DerivativeFields.raw_tendsto
#print axioms DerivativeFields.predict
#print axioms DerivativeFields.prediction_limit
#print axioms DerivativeFields.Predicts
#print axioms DerivativeFields.predicts_iff
#print axioms DerivativeFields.predicted_solution

end DerivativeFields
end
