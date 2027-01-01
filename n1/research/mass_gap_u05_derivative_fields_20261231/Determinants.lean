import DerivativeFields.Interpolation
import DerivativeFields.Linear

/-! # Tests by ordinary and bordered determinants -/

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

/-! The bordered minor at a normalized determining set of probes. -/

abbrev Side (r : ℕ) := Fin 1 ⊕ Fin r

def border (q : I → Dual ℂ X) (b : I → ℂ) (u : Fin r → I) (w : Fin r → X)
    (p : I) : Matrix (Side r) (Side r) ℂ :=
  fromBlocks (of fun _ _ => b p) (of fun _ j => q p (w j))
    (of fun j _ => b (u j)) (of fun j k => q (u j) (w k))

theorem Anchor.det_border (h : Anchor q u w) (b : I → ℂ) (p : I) :
    (border q b u w p).det = b p - ∑ j, b (u j) * q p (w j) := by
  have e : (of fun j k => q (u j) (w k)) = (1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext j k
    exact (h.unit j k).trans Matrix.one_apply.symm
  letI : Invertible (1 : Matrix (Fin r) (Fin r) ℂ) := ⟨1, one_mul _, one_mul _⟩
  unfold border
  rw [e, det_fromBlocks₂₂, det_one, one_mul, det_fin_one]
  simp [Matrix.invOf_eq_nonsing_inv, Matrix.mul_apply, mul_comm]

def join (p : I) (u : Fin r → I) : Side r → I := Sum.elim (fun _ => p) u

def minor (q : I → Dual ℂ X) (p : I) (u : Fin r → I)
    (v : Side r → X) : Matrix (Side r) (Side r) ℂ :=
  of fun j k => q (join p u j) (v k)

theorem join_injective (hu : Injective u) (hp : p ∉ Set.range u) :
    Injective (join p u) := by
  intro i j
  cases i <;> cases j
  · exact fun _ => congrArg Sum.inl (Subsingleton.elim _ _)
  · exact fun h => (hp ⟨_, h.symm⟩).elim
  · exact fun h => (hp ⟨_, h⟩).elim
  · exact fun h => congrArg Sum.inr (hu h)

/-! Compatibility of the augmented minors, with exact rank and singular cases. -/

theorem Anchor.det_minor (h : Anchor q u w) (p : I) (v : Side r → X) :
    (minor q p u v).det = 0 := by
  by_contra hn
  let M := minor q p u v
  let i : Side r := Sum.inl 0
  let x := ∑ j, (M⁻¹ j i) • v j
  have e (l : Side r) : q (join p u l) x = if l = i then 1 else 0 := by
    have a := congrArg (fun A : Matrix (Side r) (Side r) ℂ => A l i)
      (M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hn))
    change (M * M⁻¹) l i = (1 : Matrix (Side r) (Side r) ℂ) l i at a
    rw [Matrix.mul_apply, Matrix.one_apply] at a
    simp only [x, map_sum, map_smul, smul_eq_mul, mul_comm (M⁻¹ _ i)]
    exact a
  have z : q p x = 0 := h.separates x (fun j => by simpa [join, i] using e (.inr j)) p
  have a : q p x = 1 := by simpa [join, i] using e i
  exact zero_ne_one (z.symm.trans a)

theorem border_eq_minor {x : X} (hx : ∀ p, q p x = b p) (p : I) (u : Fin r → I)
    (w : Fin r → X) :
    border q b u w p = minor q p u (join x w) := by
  ext i j
  cases i <;> cases j <;> simp [border, minor, join, hx]

def Extends (q : I → Dual ℂ X) (b : I → ℂ) (d : ℕ) : Prop :=
  ∀ r ≤ d, ∀ (p : I) (u : Fin r → I), Injective (join p u) →
    (∀ v, (minor q p u v).det = 0) → ∀ w, (border q b u w p).det = 0

theorem extends_iff [FiniteDimensional ℂ X] {d : ℕ} (hd : size q ≤ d) :
    Extends q b d ↔ ∃ x, ∀ p, q p x = b p := by
  constructor
  · intro f
    obtain ⟨u, w, h⟩ := anchor_exists q
    rw [h.solve]
    intro p
    by_cases hp : p ∈ Set.range u
    · obtain ⟨k,rfl⟩ := hp
      simp [h.unit]
    have e := f _ hd p u (join_injective h.inj hp) (h.det_minor p) w
    rwa [h.det_border, sub_eq_zero] at e
  rintro ⟨x, hx⟩ r _ p u _ m w
  rw [border_eq_minor hx]
  exact m _

/-! Determinants taken before either lattice limit. -/

def cell (R₀ : I → X → ℕ → ℕ → ℂ) (p : I) (u : Fin r → I)
    (v : Side r → X) (i N : ℕ) : Matrix (Side r) (Side r) ℂ :=
  of fun j k => R₀ (join p u j) (v k) i N

def extra (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ)
    (p : I) (u : Fin r → I) (w : Fin r → X) (i N : ℕ) : Matrix (Side r) (Side r) ℂ :=
  fromBlocks (of fun _ _ => T p i N) (of fun _ j => R₀ p (w j) i N)
    (of fun j _ => T (u j) i N) (of fun j k => R₀ (u j) (w k) i N)

theorem det_limit {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ℕ → ℕ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (h : ∀ j k, Tiny fun i N => F i N j k - M j k) :
    Tiny fun i N => (F i N).det - M.det := by
  have a : Tendsto (fun z => F z.1 z.2) order (𝓝 M) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
      (raw_tendsto (F := fun i N => F i N j k)).mp (h j k)
  have hc : Continuous (fun A : Matrix ι ι ℂ => A.det) := continuous_id.matrix_det
  exact (raw_tendsto (F := fun i N => (F i N).det)).mpr ((hc.tendsto _).comp a)

theorem det_zero_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ℕ → ℕ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (h : ∀ j k, Tiny fun i N => F i N j k - M j k) :
    (Tiny fun i N => (F i N).det) ↔ M.det = 0 := by
  simpa only [sub_zero] using
    (tiny_match_iff (det_limit h) (H := fun _ _ => 0) (b := 0)
      (by simp only [sub_self]; exact LatticeDag.Split.Tiny.zero))

/-! An inversion-free test with no rank guessed and no bounded-inverse premise. -/

/-- The first column of the larger matrix is the differentiated reading. Each other
column is an allowed field. Tests of smaller sizes handle deficient rank. -/
def MinorTest (R₀ : I → X → ℕ → ℕ → ℂ) (T : I → ℕ → ℕ → ℂ) (d : ℕ) : Prop :=
  ∀ r ≤ d, ∀ (p : I) (u : Fin r → I), Injective (join p u) →
    (∀ v, Tiny fun i N => (cell R₀ p u v i N).det) →
      ∀ w, Tiny fun i N => (extra R₀ T p u w i N).det

theorem minor_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) {d : ℕ} (hd : size q ≤ d) :
    MinorTest R₀ T d ↔ FiniteFit R₀ T := by
  rw [finite_fit_iff hq hb, ← extends_iff hd]
  refine forall_congr' fun r => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun u => forall_congr' fun _ => ?_
  apply imp_congr
  · exact forall_congr' fun v => det_zero_iff
      (F := cell R₀ p u v) (M := minor q p u v) fun j k => hq (join p u j) (v k)
  refine forall_congr' fun w => det_zero_iff
    (F := extra R₀ T p u w) (M := border q b u w p) ?_
  intro j k
  cases j <;> cases k
  · exact hb p
  · exact hq p _
  · exact hb _
  · exact hq _ _

end

section
open Module Matrix
variable {X J K ι : Type} [AddCommGroup X] [Module ℂ X]
variable [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-! Testing determinant identities on a finite set of column choices. -/

theorem basis_zeros (b : Basis ι ℂ X) (L : (J → X) → ℂ)
    (hl : ∀ v j, ∃ g : Dual ℂ X, ∀ x, g x = L (update v j x))
    (hb : ∀ a : J → ι, L (b ∘ a) = 0) (v : J → X) : L v = 0 := by
  have h (s : Finset J) : ∀ w : J → X, (∀ j ∉ s, w j ∈ Set.range b) → L w = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      choose a ha using (fun j => hw j (by simp))
      rw [show w = b ∘ a from (funext ha).symm, hb]
    | @insert j s _ ih =>
      intro w hw
      obtain ⟨g,hg⟩ := hl w j
      have e : g = 0 := by
        apply b.ext
        intro i
        rw [hg, LinearMap.zero_apply]
        apply ih
        intro k hk
        by_cases e : k = j
        · subst k
          exact ⟨i, by simp⟩
        rw [update_of_ne e]
        exact hw k (by simp [e, hk])
      have a := hg (w j)
      rw [e, LinearMap.zero_apply, update_eq_self] at a
      exact a.symm
  exact h Finset.univ v fun j hj => (hj (Finset.mem_univ j)).elim

theorem basis_det (b : Basis ι ℂ X) (M : (J → X) → Matrix K K ℂ)
    (σ : J → K) (L : X →ₗ[ℂ] (K → ℂ))
    (hm : ∀ v j x, M (update v j x) = (M v).updateCol (σ j) (L x))
    (hb : ∀ a : J → ι, (M (b ∘ a)).det = 0) (v : J → X) : (M v).det = 0 := by
  apply basis_zeros b (fun w => (M w).det) _ hb
  intro t j
  let g : Dual ℂ X := {
    toFun := fun x => ((M t).updateCol (σ j) (L x)).det
    map_add' := fun x y => by rw [map_add, det_updateCol_add]
    map_smul' := fun c x => by rw [map_smul, det_updateCol_smul]; rfl }
  exact ⟨g, fun x => by change _ = (M (update t j x)).det; rw [hm]; rfl⟩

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

/-! Testing both ordinary and augmented minors on basis columns alone. -/

theorem ordinary_basis {ι : Type} (e : Basis ι ℂ X)
    (q : I → Dual ℂ X) (p : I) (u : Fin r → I) :
    (∀ a : Side r → ι, (minor q p u (e ∘ a)).det = 0) ↔
      ∀ v, (minor q p u v).det = 0 := by
  refine ⟨basis_det e (minor q p u) id (LinearMap.pi (q ∘ join p u)) ?_, fun h a => h _⟩
  intro v j x
  ext l k
  by_cases h : k = j
  · subst k
    rw [id, Matrix.updateCol_self]
    simp [minor]
  rw [id, Matrix.updateCol_ne h]
  simp [minor, h]

theorem augmented_basis {ι : Type} (e : Basis ι ℂ X)
    (q : I → Dual ℂ X) (b : I → ℂ) (p : I) (u : Fin r → I) :
    (∀ a : Fin r → ι, (border q b u (e ∘ a) p).det = 0) ↔
      ∀ w, (border q b u w p).det = 0 := by
  refine ⟨basis_det e (fun w => border q b u w p) Sum.inr (LinearMap.pi (q ∘ join p u)) ?_,
    fun h a => h _⟩
  intro v j x
  ext l k
  cases k with
  | inl a =>
    rw [Matrix.updateCol_ne (Sum.inl_ne_inr)]
    cases l <;> rfl
  | inr k =>
    by_cases h : k = j
    · subst k
      rw [Matrix.updateCol_self]
      cases l <;> simp [border, join]
    rw [Matrix.updateCol_ne (mt Sum.inr.inj h)]
    cases l <;> simp [border, h]

/-! Only finitely many basis minors for each list of raw probes. -/

/-- No inversion, rank assumption or bound on condition numbers. -/
def Panels [FiniteDimensional ℂ X] (R₀ : I → X → ℕ → ℕ → ℂ)
    (T : I → ℕ → ℕ → ℂ) : Prop :=
  ∀ r ≤ finrank ℂ X, ∀ (p : I) (u : Fin r → I), Injective (join p u) →
    (∀ a, Tiny fun i N => (cell R₀ p u (finBasis ℂ X ∘ a) i N).det) →
      ∀ a, Tiny fun i N => (extra R₀ T p u (finBasis ℂ X ∘ a) i N).det

theorem panels_iff [FiniteDimensional ℂ X]
    (hq : ∀ t x, Tiny fun i N => R₀ t x i N - q t x)
    (hb : ∀ t, Tiny fun i N => T t i N - b t) :
    Panels R₀ T ↔ FiniteFit R₀ T := by
  rw [finite_fit_iff hq hb, ← extends_iff size_le]
  refine forall_congr' fun r => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun u => forall_congr' fun _ => ?_
  apply imp_congr
  · rw [← ordinary_basis (finBasis ℂ X)]
    refine forall_congr' fun a => det_zero_iff (F := cell R₀ p u (finBasis ℂ X ∘ a))
      (M := minor q p u (finBasis ℂ X ∘ a)) ?_
    exact fun j k => hq (join p u j) _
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

#print axioms DerivativeFields.Side
#print axioms DerivativeFields.border
#print axioms DerivativeFields.Anchor.det_border
#print axioms DerivativeFields.join
#print axioms DerivativeFields.minor
#print axioms DerivativeFields.join_injective
#print axioms DerivativeFields.Anchor.det_minor
#print axioms DerivativeFields.border_eq_minor
#print axioms DerivativeFields.Extends
#print axioms DerivativeFields.extends_iff
#print axioms DerivativeFields.cell
#print axioms DerivativeFields.extra
#print axioms DerivativeFields.det_limit
#print axioms DerivativeFields.det_zero_iff
#print axioms DerivativeFields.MinorTest
#print axioms DerivativeFields.minor_iff
#print axioms DerivativeFields.basis_zeros
#print axioms DerivativeFields.basis_det
#print axioms DerivativeFields.ordinary_basis
#print axioms DerivativeFields.augmented_basis
#print axioms DerivativeFields.Panels
#print axioms DerivativeFields.panels_iff

end DerivativeFields
end
