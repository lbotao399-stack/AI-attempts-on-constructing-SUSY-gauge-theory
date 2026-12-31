import DerivativeFields.Determinants
import DerivativeFields.Saturation
import DerivativeFields.Uniformity

/-! # The field equations and the exact null count -/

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
open Matrix
variable {u : Fin r → I} {w : Fin r → X} {p : I}

/-! Finite square matrices detect the dimension of the measured row space. -/

def square (q : I → Dual ℂ X) (u : Fin r → I) (w : Fin r → X) :
    Matrix (Fin r) (Fin r) ℂ :=
  of fun j k => q (u j) (w k)

theorem square_cover (h : (square q u w).det ≠ 0) (y : Fin r → ℂ) :
    ∃ x, ∀ j, q (u j) x = y j := by
  let M := square q u w
  let c := M⁻¹ *ᵥ y
  have a : M *ᵥ c = y := by
    unfold c
    rw [mulVec_mulVec, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h),
      one_mulVec]
  refine ⟨∑ j, c j • w j, fun k => ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm (c _)]
  exact congrFun a k

theorem square_bound [FiniteDimensional ℂ X] (h : (square q u w).det ≠ 0) :
    r ≤ size q := by
  let f := LinearMap.pi (seenRow q ∘ u)
  have hs : Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := square_cover h y
    exact ⟨(LinearMap.pi q).rangeRestrict x, funext hx⟩
  have e := f.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, Fintype.card_fin] at e
  exact e

theorem square_iff [FiniteDimensional ℂ X] :
    r ≤ size q ↔ ∃ (u : Fin r → I) (w : Fin r → X),
      Injective u ∧ (square q u w).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨u,w,ha⟩ := anchor_exists q
    let k := Fin.castLE h
    refine ⟨u ∘ k,w ∘ k,ha.inj.comp (Fin.castLE_injective h),?_⟩
    have e : square q (u ∘ k) (w ∘ k) = 1 := by
      ext i j
      simp [square, ha.unit, k, Matrix.one_apply, Fin.castLE_inj]
    rw [e, det_one]
    exact one_ne_zero
  rintro ⟨u,w,-,h⟩
  exact square_bound h

/-! The measured dimension is detected by raw determinants of a fixed basis. -/

def matrixAt (R₀ : I → X → ℕ → ℕ → ℂ) (u : Fin r → I) (w : Fin r → X)
    (i N : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun j k => R₀ (u j) (w k) i N

theorem square_basis {ι : Type} (e : Basis ι ℂ X)
    (q : I → Dual ℂ X) (u : Fin r → I) :
    (∀ a : Fin r → ι, (square q u (e ∘ a)).det = 0) ↔
      ∀ v, (square q u v).det = 0 := by
  refine ⟨basis_det e (square q u) id (LinearMap.pi (q ∘ u)) ?_, fun h a => h _⟩
  intro v j x
  ext l k
  by_cases h : k = j
  · subst k
    rw [id, Matrix.updateCol_self]
    simp [square]
  rw [id, Matrix.updateCol_ne h]
  simp [square, h]

/-- All r-row minors of the fixed basis vanish in the prescribed order. -/
def Drop [FiniteDimensional ℂ X] (R₀ : I → X → ℕ → ℕ → ℂ) (r : ℕ) : Prop :=
  ∀ u : Fin r → I, Injective u →
    ∀ a, Tiny fun i N => (matrixAt R₀ u (finBasis ℂ X ∘ a) i N).det

theorem drop_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x) (r : ℕ) :
    Drop R₀ r ↔ size q < r := by
  have e (u : Fin r → I) (w : Fin r → X) :
      (Tiny fun i N => (matrixAt R₀ u w i N).det) ↔ (square q u w).det = 0 :=
    det_zero_iff (F := matrixAt R₀ u w) (M := square q u w) fun j k => hq (u j) (w k)
  unfold Drop
  simp_rw [e, square_basis]
  rw [← not_le, square_iff]
  constructor
  · rintro h ⟨u, w, hu, hw⟩
    exact hw (h u hu w)
  intro h u hu w
  exact by_contra fun he => h ⟨u, w, hu, he⟩

end

section
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open Module
variable {d : ℕ → ℕ}

/-! One fixed size of unaugmented lattice minors detects the field equations. -/

def responses (R' : Renormalization P.tr) (s : Selection P.R) (n : ℕ)
    (p : Probe) (V : Label.dim n) : ℕ → ℕ → ℂ :=
  read R' s p V

def restricted (h : Regular G) (n : ℕ) (p : Probe) : Module.Dual ℂ (Label.dim n) :=
  (row h p).comp (Label.dim n).subtype

theorem response_count (h : Regular G) (n : ℕ) :
    size (restricted h n) + finrank ℂ ↥(FieldNodes.null G ⊓ Label.dim n) =
      finrank ℂ (Label.dim n) := by
  have he : LinearMap.ker (LinearMap.pi (restricted h n)) =
      (FieldNodes.null G ⊓ Label.dim n).comap (Label.dim n).subtype := by
    rw [← table_ker h]
    ext x
    rw [Submodule.mem_comap, Submodule.mem_inf, Submodule.coe_subtype,
      and_iff_left x.property, LinearMap.mem_ker, LinearMap.mem_ker]
    rfl
  have e := (LinearMap.pi (restricted h n)).finrank_range_add_finrank_ker
  rw [he, (Submodule.comapSubtypeEquivOfLe
    (show FieldNodes.null G ⊓ Label.dim n ≤ Label.dim n from inf_le_right)).finrank_eq] at e
  exact e

theorem raw_drop (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (n r : ℕ) :
    Drop (responses R' s n) r ↔ size (restricted h n) < r :=
  drop_iff (R₀ := responses R' s n) (q := restricted h n) (fun p V => row_tiny h hw p V) r

theorem free_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (n : ℕ) :
    Drop (responses R' s n) (freeSize n + 1) ↔
      finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(FieldNodes.null (E.G s) ⊓ Label.dim n) := by
  rw [raw_drop h hw, freeSize]
  have e := response_count h n
  have hle : finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) :=
    Submodule.finrank_mono inf_le_right
  omega

theorem free_exact_iff (h : Regular (E.G s)) (hw : SeparatedWordsO P R' E) (n : ℕ) :
    (Drop (responses R' s n) (freeSize n + 1) ∧ ¬ Drop (responses R' s n) (freeSize n)) ↔
      finrank ℂ ↥(freeNull ⊓ Label.dim n) = finrank ℂ ↥(FieldNodes.null (E.G s) ⊓ Label.dim n) := by
  rw [free_iff h hw, raw_drop h hw, freeSize]
  have e := response_count h n
  have hle : finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) :=
    Submodule.finrank_mono inf_le_right
  omega

end

section
open Module
variable {X I : Type} [AddCommGroup X] [Module ℂ X]
open LatticeDag.Xi
variable {q : I → Dual ℂ X} {b : I → ℂ}
variable {R₀ : I → X → ℕ → ℕ → ℂ} {T : I → ℕ → ℕ → ℂ}
variable {m r : ℕ}
open Matrix
variable {u : Fin r → I} {w : Fin r → X} {p : I}

/-! When the count is sharp, a single size of bordered determinants suffices. -/

theorem minor_zero [FiniteDimensional ℂ X] (h : size q ≤ r) (p : I)
    (u : Fin r → I) (v : Side r → X) : (minor q p u v).det = 0 := by
  let e : Fin (r+1) ≃ Side r :=
    (Fintype.equivFinOfCardEq (α := Side r) (by simp [Nat.add_comm])).symm
  rw [← det_submatrix_equiv_self e]
  change (square q (join p u ∘ e) (v ∘ e)).det = 0
  by_contra hn
  exact (Nat.not_succ_le_self r) ((square_bound hn).trans h)

theorem top_iff [FiniteDimensional ℂ X] (hd : size q = r) :
    (∀ p, ∀ u : Fin r → I, Injective (join p u) → ∀ w,
      (border q b u w p).det = 0) ↔ ∃ x, ∀ p, q p x = b p := by
  subst r
  constructor
  · intro f
    obtain ⟨u, w, h⟩ := anchor_exists q
    rw [h.solve]
    intro p
    by_cases hp : p ∈ Set.range u
    · obtain ⟨k,rfl⟩ := hp
      simp [h.unit]
    have e := f p u (join_injective h.inj hp) w
    rwa [h.det_border, sub_eq_zero] at e
  rintro ⟨x, hx⟩ p u _ w
  rw [border_eq_minor hx]
  exact minor_zero le_rfl _ _ _

def BorderTest [FiniteDimensional ℂ X] (R₀ : I → X → ℕ → ℕ → ℂ)
    (T : I → ℕ → ℕ → ℂ) (r : ℕ) : Prop :=
  ∀ p, ∀ u : Fin r → I, Injective (join p u) →
    ∀ a, Tiny fun i N => (extra R₀ T p u (finBasis ℂ X ∘ a) i N).det

theorem border_test_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) (hd : size q = r) :
    BorderTest R₀ T r ↔ FiniteFit R₀ T := by
  rw [finite_fit_iff hq hb, ← top_iff hd]
  refine forall_congr' fun p => forall_congr' fun u => forall_congr' fun _ => ?_
  rw [← augmented_basis (finBasis ℂ X)]
  refine forall_congr' fun a => det_zero_iff (F := extra R₀ T p u (finBasis ℂ X ∘ a))
    (M := border q b u (finBasis ℂ X ∘ a) p) ?_
  intro j k
  cases j <;> cases k
  · exact hb p
  · exact hq p _
  · exact hb _
  · exact hq _ _

end

section
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : OneMap.Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ OneMap.Fam} {B : ℕ → Submodule ℂ OneMap.Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] OneMap.Fam}
open LatticeDag.Construct
variable {O : Selection P.R → Moves} {H : Selection P.R → Points} {Y : Ordered.Fields P}
open LatticeDag.BoundsSplit
variable {notes : Notes P.tr} {aux : LatticeGap.Xi.Auxiliary P}
variable {K : ℕ → Renormalization P.tr}
open LatticeOpen
open LatticeDag.Split hiding Fam
variable {names : FieldNodes.Names}
open Module

/-! A two-sided count and a single size of bordered tests for each derivative. -/

def Counts (P : Programme) (Y : Ordered.Fields P) : Prop :=
  ∀ (s : Selection P.R) n, Drop (responses Y.R s n) (freeSize n + 1) ∧
    ¬ Drop (responses Y.R s n) (freeSize n)

def ExtraTests (P : Programme) (Y : Ordered.Fields P) : Prop :=
  ∀ (s : Selection P.R) μ n a, BorderTest (columns Y.R s n)
    (want Y.R s μ (testLabel n a)) (freeSize (n+2))

def ExactNull (P : Programme) (O : Selection P.R → Moves) (Y : Ordered.Fields P) : Prop :=
  ∀ G, LatticeOpen.Words P O Y G → ∀ s n, finrank ℂ ↥(freeNull ⊓ Label.dim n) =
    finrank ℂ ↥(FieldNodes.null (G s) ⊓ Label.dim n)

theorem exact_of_counts (O : Selection P.R → Moves) (h : Counts P Y) :
    ExactNull P O Y :=
  fun _ w s n => (free_exact_iff (w.smooth s) w.words n).mp (h s n)

theorem exact_iff (w : LatticeOpen.Words P O Y H) : ExactNull P O Y ↔ Counts P Y :=
  ⟨fun h s n => (free_exact_iff (w.smooth s) w.words n).mpr (h H w s n), exact_of_counts O⟩

theorem ExactNull.equations (h : ExactNull P O Y) : Equations P O Y :=
  fun G w s n => (h G w s n).le

theorem Counts.size (h : Counts P Y) (w : LatticeOpen.Words P O Y H)
    (s : Selection P.R) (n : ℕ) :
    DerivativeFields.size (restricted (G := H s) (w.smooth s) n) = freeSize n := by
  have a := (raw_drop (w.smooth s) w.words n _).mp (h s n).1
  have b := (raw_drop (w.smooth s) w.words n _).not.mp (h s n).2
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp a) (not_lt.mp b)

theorem extra_iff (w : LatticeOpen.Words P O Y H) (h : Counts P Y) :
    ExtraTests P Y ↔ Fits P Y.R := by
  refine forall_congr' fun s => forall_congr' fun μ => ?_
  rw [finite_basis_iff (w.smooth s) w.words]
  exact forall_congr' fun n => forall_congr' fun a =>
    border_test_iff (column_tiny (w.smooth s) w.words n)
      (want_tiny (w.smooth s) w.words μ (testLabel n a)) (h.size w s (n+2))

/-! One criterion for all derivatives and both inequalities on null dimensions. -/

def UpperTests (P : Programme) (Y : Ordered.Fields P) : Prop :=
  ∀ (s : Selection P.R) n, Drop (responses Y.R s n) (freeSize n + 1)

theorem equations_iff (w : LatticeOpen.Words P O Y H) :
    Equations P O Y ↔ UpperTests P Y := by
  constructor
  · exact fun h s n => (free_iff (w.smooth s) w.words n).mpr (h H w s n)
  intro h G a s n
  exact (free_iff (a.smooth s) a.words n).mp (h s n)

theorem joint_iff (w : LatticeOpen.Words P O Y H) :
    (∃ L hd, Goal P (install O L hd) Y ∧ ExactNull P (install O L hd) Y) ↔
      Counts P Y ∧ ExtraTests P Y := by
  constructor
  · rintro ⟨L,hd,d,e⟩
    have a := (exact_iff (same_words _ w)).mp e
    exact ⟨a, (extra_iff w a).mpr ((goal_fits w).mp ⟨L,hd,d⟩)⟩
  rintro ⟨a,h⟩
  obtain ⟨L,hd,d⟩ := (goal_fits w).mpr ((extra_iff w a).mp h)
  exact ⟨L,hd,d,exact_of_counts _ a⟩

theorem joint_before (l : SmallLattice P O notes aux names Y) (ch : Energy.Choice P.tr)
    (g : Grid notes) :
    (∃ L hd, SmallLattice P (install O L hd) notes aux names Y ∧
      Goal P (install O L hd) Y ∧ ExactNull P (install O L hd) Y) ↔
      Counts P Y ∧ ExtraTests P Y := by
  obtain ⟨_, w⟩ := realized l ch g
  rw [← joint_iff w]
  exact exists_congr fun L => exists_congr fun hd =>
    ⟨fun h => h.2, fun h => ⟨same_lattice l L hd, h⟩⟩

end

#print axioms DerivativeFields.square
#print axioms DerivativeFields.square_cover
#print axioms DerivativeFields.square_bound
#print axioms DerivativeFields.square_iff
#print axioms DerivativeFields.matrixAt
#print axioms DerivativeFields.square_basis
#print axioms DerivativeFields.Drop
#print axioms DerivativeFields.drop_iff
#print axioms DerivativeFields.responses
#print axioms DerivativeFields.restricted
#print axioms DerivativeFields.response_count
#print axioms DerivativeFields.raw_drop
#print axioms DerivativeFields.free_iff
#print axioms DerivativeFields.free_exact_iff
#print axioms DerivativeFields.minor_zero
#print axioms DerivativeFields.top_iff
#print axioms DerivativeFields.BorderTest
#print axioms DerivativeFields.border_test_iff
#print axioms DerivativeFields.Counts
#print axioms DerivativeFields.ExtraTests
#print axioms DerivativeFields.ExactNull
#print axioms DerivativeFields.exact_of_counts
#print axioms DerivativeFields.exact_iff
#print axioms DerivativeFields.ExactNull.equations
#print axioms DerivativeFields.Counts.size
#print axioms DerivativeFields.extra_iff
#print axioms DerivativeFields.UpperTests
#print axioms DerivativeFields.equations_iff
#print axioms DerivativeFields.joint_iff
#print axioms DerivativeFields.joint_before

end DerivativeFields
end
