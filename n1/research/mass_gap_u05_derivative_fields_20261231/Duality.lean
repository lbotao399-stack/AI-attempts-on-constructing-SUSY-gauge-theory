import DerivativeFields.Linear
import DerivativeFields.Separated
import LatticeDag.Split.Fields.Glue1

/-! # Rank, null fields and obstruction certificates -/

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

section
open Module
variable {X I : Type} [AddCommGroup X] [Module ℂ X]
open LatticeDag.Xi
variable {q : I → Dual ℂ X} {b : I → ℂ}
variable {R₀ : I → X → ℕ → ℕ → ℂ} {T : I → ℕ → ℕ → ℂ}
variable {m r : ℕ}

/-! Linear relations and obstructions with the limits eliminated from the tests. -/

def mix (c : Fin m → ℂ) (f : Fin m → ℕ → ℕ → ℂ) (i N : ℕ) : ℂ :=
  ∑ j, c j * f j i N

theorem mix_limit {f : Fin m → ℕ → ℕ → ℂ} {a : Fin m → ℂ}
    (h : ∀ j, Tiny fun i N => f j i N - a j) (c : Fin m → ℂ) :
    Tiny fun i N => mix c f i N - ∑ j, c j * a j := by
  apply (LatticeDag.Split.Tiny.sum Finset.univ
    (F := fun j i N => c j * (f j i N - a j))
    (fun j _ => LatticeDag.Split.Tiny.smul (h j) (c j))).congr
  intro i N
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rfl

theorem mix_eq {f : Fin m → ℕ → ℕ → ℂ} {a : Fin m → ℂ}
    (h : ∀ j, Tiny fun i N => f j i N - a j) (c : Fin m → ℂ) (z : ℂ) :
    (Tiny fun i N => mix c f i N - z) ↔ ∑ j, c j * a j = z :=
  tiny_match_iff (mix_limit h c) (F := mix c f) (H := fun _ _ => z)
    (by simp only [sub_self]; exact LatticeDag.Split.Tiny.zero)

theorem mix_zero {f : Fin m → ℕ → ℕ → ℂ} {a : Fin m → ℂ}
    (h : ∀ j, Tiny fun i N => f j i N - a j) (c : Fin m → ℂ) :
    Tiny (mix c f) ↔ ∑ j, c j * a j = 0 := by
  simpa only [sub_zero] using mix_eq h c 0

/-- Test a dependence between original columns at the two cutoffs. -/
def Annihilates (R₀ : I → X → ℕ → ℕ → ℂ) (u : Fin m → I) (c : Fin m → ℂ) : Prop :=
  ∀ x, Tiny (mix c fun j => R₀ (u j) x)

theorem annihilates_iff (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (u : Fin m → I) (c : Fin m → ℂ) :
    Annihilates R₀ u c ↔ ∀ x, ∑ j, c j * q (u j) x = 0 :=
  forall_congr' fun x => mix_zero (fun j => hq (u j) x) c

/-! Sharp support bound after removing all invisible directions. -/

def size (q : I → Dual ℂ X) : ℕ := finrank ℂ (LinearMap.range (LinearMap.pi q))

def seenRow (q : I → Dual ℂ X) (t : I) :
    Dual ℂ (LinearMap.range (LinearMap.pi q)) :=
  (LinearMap.proj t).comp (LinearMap.range (LinearMap.pi q)).subtype

theorem size_le [FiniteDimensional ℂ X] : size q ≤ finrank ℂ X :=
  LinearMap.finrank_range_le _

theorem seen_iff :
    (∃ y, ∀ t, seenRow q t y = b t) ↔ ∃ x, ∀ t, q t x = b t := by
  constructor
  · rintro ⟨⟨y, x, rfl⟩, he⟩
    exact ⟨x, he⟩
  rintro ⟨x, he⟩
  exact ⟨(LinearMap.pi q).rangeRestrict x, he⟩

theorem small_obstruction [FiniteDimensional ℂ X] :
    (¬ ∃ x, ∀ t, q t x = b t) ↔
      ∃ (m : ℕ) (u : Fin m → I) (c : Fin m → ℂ),
        m ≤ size q + 1 ∧ Injective u ∧ (∀ x, ∑ j, c j * q (u j) x = 0) ∧
          ∑ j, c j * b (u j) = 1 := by
  rw [← seen_iff, ← obstruction_iff]
  constructor
  · rintro ⟨m, u, c, hm, hu, hc, he⟩
    exact ⟨m, u, c, hm, hu, fun x => hc ((LinearMap.pi q).rangeRestrict x), he⟩
  rintro ⟨m, u, c, hm, hu, hc, he⟩
  refine ⟨m, u, c, hm, hu, ?_, he⟩
  rintro ⟨y, x, rfl⟩
  exact hc x

theorem small_local [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) :
    FiniteFit R₀ T ↔
      ∀ m ≤ size q + 1, ∀ u : Fin m → I, Injective u → LocalFit R₀ T u := by
  constructor
  · exact fun h m hm u hu => h m (hm.trans (Nat.succ_le_succ size_le)) u hu
  intro h
  rw [finite_fit_iff hq hb, ← seen_iff]
  apply (compatible_iff _ _).mpr
  intro m hm u hu
  obtain ⟨x,hx⟩ := solve_local hq hb (h m hm u hu)
  exact ⟨(LinearMap.pi q).rangeRestrict x, hx⟩

/-! A false fit has a unit-size residual on a single short list of raw probes. -/

def Respects (d : ℕ) (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ) : Prop :=
  ∀ m ≤ d + 1, ∀ u : Fin m → I, Injective u →
    ∀ c, Annihilates R₀ u c → Tiny (mix c (T ∘ u))

def Rejects (d : ℕ) (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → I) (c : Fin m → ℂ), m ≤ d + 1 ∧ Injective u ∧
    Annihilates R₀ u c ∧ Tiny fun i N => mix c (T ∘ u) i N - 1

theorem rejects_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) {d : ℕ} (hd : size q ≤ d) :
    Rejects d R₀ T ↔ ¬ FiniteFit R₀ T := by
  rw [finite_fit_iff hq hb]
  constructor
  · rintro ⟨m, u, c, -, -, hc, he⟩ ⟨x, hx⟩
    have h := (annihilates_iff hq u c).mp hc x
    simp_rw [hx] at h
    exact zero_ne_one (h.symm.trans ((mix_eq (fun j => hb (u j)) c 1).mp he))
  intro h
  obtain ⟨m, u, c, hm, hu, hc, he⟩ := small_obstruction.mp h
  exact ⟨m, u, c, hm.trans (Nat.succ_le_succ hd), hu, (annihilates_iff hq u c).mpr hc,
    (mix_eq (fun j => hb (u j)) c 1).mpr he⟩

theorem respects_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) {d : ℕ} (hd : size q ≤ d) :
    Respects d R₀ T ↔ FiniteFit R₀ T := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨m, u, c, hm, hu, hc, he⟩ := (rejects_iff hq hb hd).mpr hn
    have e := (mix_zero (fun j => hb (u j)) c).mp (h m hm u hu c hc)
    exact zero_ne_one (e.symm.trans ((mix_eq (fun j => hb (u j)) c 1).mp he))
  intro h m _ u _ c hc
  obtain ⟨x, hx⟩ := (finite_fit_iff hq hb).mp h
  apply (mix_zero (fun j => hb (u j)) c).mpr
  simp_rw [← hx]
  exact (annihilates_iff hq u c).mp hc x

end

section
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open Module
variable {d : ℕ → ℕ}

/-! Rank of the output columns at a specified level. -/

def rankAt (h : Regular G) (n : ℕ) : ℕ := size (restrictRow h n)

/-- The null subspace is the one defined by insertion in all point kernels. -/
theorem rank_identity (h : Regular G) (n : ℕ) :
    rankAt h n +
        finrank ℂ ((FieldNodes.null G).comap (Label.dim (n+2)).subtype) =
      finrank ℂ (Label.dim (n+2)) := by
  have he : LinearMap.ker (LinearMap.pi (restrictRow h n)) =
      (FieldNodes.null G).comap (Label.dim (n+2)).subtype := by
    rw [← table_ker h]
    ext x
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker]
    rfl
  rw [← he]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem measured_fit (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E)
    (n : ℕ) (μ : Fin 4) (V : Label) :
    FiniteFit (columns R' s n) (want R' s μ V) ↔
      ∀ m ≤ rankAt h n + 1, ∀ u : Fin m → Probe, Injective u →
        LocalFit (columns R' s n) (want R' s μ V) u :=
  small_local (column_tiny h hw n) (want_tiny h hw μ V)

theorem measured_reject (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E)
    (n : ℕ) (μ : Fin 4) (V : Label) :
    Rejects (rankAt h n) (columns R' s n) (want R' s μ V) ↔
      ¬ FiniteFit (columns R' s n) (want R' s μ V) :=
  rejects_iff (column_tiny h hw n) (want_tiny h hw μ V) le_rfl

/-! Only a finite basis of the source fields is needed at each level. -/

/-- The basis is chosen before either limit. -/
def testLabel (n : ℕ) (a : Fin (finrank ℂ (Label.dim n))) : Label :=
  finBasis ℂ (Label.dim n) a

theorem basis_test (n : ℕ) (L M : Label →ₗ[ℂ] (Probe → ℂ)) :
    (∀ V ∈ Label.dim n, ∃ W ∈ Label.dim (n+2), L W = M V) ↔
      ∀ a, ∃ W ∈ Label.dim (n+2), L W = M (testLabel n a) := by
  constructor
  · exact fun h a => h _ (finBasis ℂ (Label.dim n) a).property
  intro h V hV
  let U := ((Label.dim (n+2)).map L).comap (M.comp (Label.dim n).subtype)
  have hu : ⊤ ≤ U := by
    rw [← (finBasis ℂ (Label.dim n)).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact h a
  exact hu (show (⟨V,hV⟩ : Label.dim n) ∈ (⊤ : Submodule ℂ (Label.dim n)) from trivial)

theorem finite_basis_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (μ : Fin 4) :
    Calibration R' s μ ↔
      ∀ n a, FiniteFit (columns R' s n) (want R' s μ (testLabel n a)) := by
  unfold Calibration
  simp_rw [fit_iff h hw, basis_test]

/-- No selected kernel, candidate derivative or calibration coefficients in this condition. -/
def Preserves (R' : Renormalization P.tr) (s : Selection P.R) (μ : Fin 4) : Prop :=
  ∀ n a, Respects (finrank ℂ (Label.dim (n+2))) (columns R' s n)
    (want R' s μ (testLabel n a))

theorem preserves_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (μ : Fin 4) :
    Preserves R' s μ ↔ Calibration R' s μ := by
  rw [finite_basis_iff h hw]
  exact forall_congr' fun n => forall_congr' fun a =>
    respects_iff (column_tiny h hw n) (want_tiny h hw μ (testLabel n a)) size_le

theorem failure_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (μ : Fin 4) :
    (¬ Calibration R' s μ) ↔ ∃ n a, Rejects (rankAt h n)
      (columns R' s n) (want R' s μ (testLabel n a)) := by
  simp_rw [finite_basis_iff h hw, measured_reject h hw, not_forall]

end

#print axioms DerivativeFields.mix
#print axioms DerivativeFields.mix_limit
#print axioms DerivativeFields.mix_eq
#print axioms DerivativeFields.mix_zero
#print axioms DerivativeFields.Annihilates
#print axioms DerivativeFields.annihilates_iff
#print axioms DerivativeFields.size
#print axioms DerivativeFields.seenRow
#print axioms DerivativeFields.size_le
#print axioms DerivativeFields.seen_iff
#print axioms DerivativeFields.small_obstruction
#print axioms DerivativeFields.small_local
#print axioms DerivativeFields.Respects
#print axioms DerivativeFields.Rejects
#print axioms DerivativeFields.rejects_iff
#print axioms DerivativeFields.respects_iff
#print axioms DerivativeFields.rankAt
#print axioms DerivativeFields.rank_identity
#print axioms DerivativeFields.measured_fit
#print axioms DerivativeFields.measured_reject
#print axioms DerivativeFields.testLabel
#print axioms DerivativeFields.basis_test
#print axioms DerivativeFields.finite_basis_iff
#print axioms DerivativeFields.Preserves
#print axioms DerivativeFields.preserves_iff
#print axioms DerivativeFields.failure_iff

end DerivativeFields
end
