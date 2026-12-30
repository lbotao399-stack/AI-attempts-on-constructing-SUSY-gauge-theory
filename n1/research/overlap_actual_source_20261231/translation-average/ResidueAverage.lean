import CanonicalTranslationLimit

/-! Translations §2: the average over the *actual* microscopic residue
classes modulo a coarse cell of M spacings in each of the four coordinates.
We use the canonical representatives 0,...,M−1 (not valMinAbs), and prove
representative independence from the physical coarse periodicity supplier.
The operation is a finite coefficient-wise scalar average, not an average
of the full partition functions. -/
set_option autoImplicit false
noncomputable section
open Step17Prep
open scoped BigOperators
namespace Step17Prep.TranslationAverage

abbrev IntegerVector := Fin 4 → ℤ
abbrev Residues (M : ℕ+) := Fin 4 → ZMod M.val

def residue (M : ℕ+) (d : IntegerVector) : Residues M := fun μ => (d μ : ZMod M.val)

def representative (M : ℕ+) (r : Residues M) : IntegerVector := fun μ => (r μ).val

def coarse (M : ℕ+) (q : IntegerVector) : IntegerVector := fun μ => (M.val:ℤ)*q μ

@[simp] theorem residue_add (M : ℕ+) (d e : IntegerVector) : residue M (d+e) = residue M d + residue M e := by
  funext μ
  exact Int.cast_add _ _

@[simp] theorem residue_representative (M : ℕ+) (r : Residues M) : residue M (representative M r) = r := by
  funext μ
  exact (Int.cast_natCast ((r μ).val)).trans (ZMod.natCast_zmod_val _)

/-- Actual representative coordinate, given by integer Euclidean remainder.
Negative shifts are handled by emod rather than a truncating quotient. -/
theorem representative_residue (M : ℕ+) (d : IntegerVector) (μ : Fin 4) :
    representative M (residue M d) μ = d μ % (M.val:ℤ) := ZMod.val_intCast _

/-- One representative per class in the actual half-open micro cell [0,M). -/
theorem representative_range (M : ℕ+) (r : Residues M) (μ : Fin 4) :
    0 ≤ representative M r μ ∧ representative M r μ < (M.val:ℤ) := by
  constructor
  · exact Int.natCast_nonneg _
  · change ((r μ).val:ℤ) < (M.val:ℤ)
    exact_mod_cast (r μ).val_lt

/-- The actual physical coarse displacement is M times a microscopic shift;
no extra real-spacing approximation is introduced. -/
theorem mesh_coarse (a : ℝ) (M : ℕ+) (q : IntegerVector) :
    meshVector a (coarse M q) = meshVector (a*(M.val:ℝ)) q := by
  ext μ
  change a * (((M.val:ℤ)*q μ : ℤ):ℝ) = a*(M.val:ℝ)*(q μ:ℝ)
  push_cast
  ring

/-- The same residue implies that the two lifted microscopic displacements
differ by a literal integer coarse vector. This is the needed direction for averaging. -/
theorem same_residue_coarse (M : ℕ+) (d e : IntegerVector) (h : residue M d = residue M e) :
    ∃ q : IntegerVector, d = coarse M q + e := by
  have hd (μ : Fin 4) : (M.val:ℤ) ∣ (d μ-e μ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (d μ-e μ) M.val).mp
    rw [Int.cast_sub]
    change (residue M d μ) - (residue M e μ)=0
    rw [h,sub_self]
  choose q hq using hd
  refine ⟨q,?_⟩
  funext μ
  change d μ = (M.val:ℤ)*q μ + e μ
  linarith [hq μ]

/-- There are exactly M^4 representatives (not a three-dimensional average,
not including the upper endpoint M). -/
theorem residue_card (M : ℕ+) : Fintype.card (Residues M) = M.val^4 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

/-- Componentwise group translation of microscopic residue classes. -/
def shiftResidue (M : ℕ+) (d : IntegerVector) : Residues M ≃ Residues M := Equiv.addRight (residue M d)

@[simp] theorem shiftResidue_apply (M : ℕ+) (d : IntegerVector) (r : Residues M) :
    shiftResidue M d r = r+residue M d := rfl

/-- Minimal additive translation law on the actual source carrier. The concrete
physical word implementation and grade preservation are in the next module. -/
structure Translation (X : Type) where
  act : IntegerVector → X → X
  add : ∀ d e x, act d (act e x) = act (d+e) x
  zero : ∀ x, act 0 x = x

variable {X : Type} (T : Translation X)

def CoarsePeriodic (M : ℕ+) (C : X → ℂ) : Prop := ∀ q x, C (T.act (coarse M q) x) = C x

def MicroscopicallyInvariant (C : X → ℂ) : Prop := ∀ d x, C (T.act d x) = C x

/-- Representative independence at each coefficient, using only the physical
coarse-periodic scalar property, before any sum or convolution. -/
theorem coefficient_residue_congr (M : ℕ+) (C : X → ℂ) (hC : CoarsePeriodic T M C)
    (d e : IntegerVector) (h : residue M d = residue M e) (x : X) :
    C (T.act d x) = C (T.act e x) := by
  obtain ⟨q,hq⟩ := same_residue_coarse M d e h
  rw [hq, ← T.add, hC]

/-- Scalar average on an arbitrary system of representatives; used to state
exact independence of the representative choices. -/
def avgWith (M : ℕ+) (R : Residues M → IntegerVector) (C : X → ℂ) : X → ℂ :=
  fun x => ((M.val:ℂ)^4)⁻¹ * ∑ r, C (T.act (R r) x)

/-- Actual normalized microscopic-cell average of the subtracted scalar
coefficient, with no assumed shift invariance. -/
def avg (M : ℕ+) (C : X → ℂ) : X → ℂ := avgWith T M (representative M) C

/-- No dependence on translation representative choices: both systems enumerate
the same classes, and can choose arbitrary integer lifts for each class. -/
theorem avgWith_independent (M : ℕ+) (R R' : Residues M → IntegerVector)
    (hR : ∀ r,residue M (R r)=r) (hR' : ∀ r,residue M (R' r)=r)
    (C : X → ℂ) (hC : CoarsePeriodic T M C) : avgWith T M R C = avgWith T M R' C := by
  funext x
  unfold avgWith
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  exact coefficient_residue_congr T M C hC (R r) (R' r) ((hR r).trans (hR' r).symm) x

/-- The actual average is invariant under ALL integer shifts: add the shift
to every representative, reduce modulo M, and permute the full residue cell.
This does not assume the averaged scalar is already invariant. -/
theorem avg_invariant (M : ℕ+) (C : X → ℂ) (hC : CoarsePeriodic T M C) :
    MicroscopicallyInvariant T (avg T M C) := by
  intro d x
  unfold avg avgWith
  congr 1
  calc
    _ = ∑ r : Residues M, C (T.act (representative M r+d) x) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [T.add]
    _ = ∑ r : Residues M, C (T.act (representative M (shiftResidue M d r)) x) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply coefficient_residue_congr T M C hC
      simp
    _ = _ := Equiv.sum_comp (shiftResidue M d) (fun r => C (T.act (representative M r) x))

/-- Exact normalization of the constant coefficient, including M=1. -/
theorem avg_const (M : ℕ+) (z : ℂ) : avg T M (fun _ => z) = fun _ => z := by
  funext x
  unfold avg avgWith
  rw [Finset.sum_const,Finset.card_univ,residue_card,nsmul_eq_mul,Nat.cast_pow]
  have hm : (M.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr M.pos.ne'
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hm),one_mul]

/-- When the physical connected coefficients satisfy the exact translation
coboundary of Translations (5), their finite average gives the same scalar
change C-PC. This does not assert a logarithm construction for any auxiliary
observable or assume a logarithm of a zero-normalization source. -/
theorem averaged_coboundary (M : ℕ+) (C K : X → ℂ)
    (h : ∀ d x, K (T.act d x)-K x = C x-C (T.act d x)) :
    avg T M K - K = C - avg T M C := by
  funext x
  have he : ∀ r : Residues M, K (T.act (representative M r) x)-K x =
      C x-C (T.act (representative M r) x) := fun r => h _ _
  have hs := congrArg (fun t : ℂ => ((M.val:ℂ)^4)⁻¹*t)
    (Finset.sum_congr (rfl : (Finset.univ : Finset (Residues M)) = Finset.univ) (fun r _ => he r))
  simp only [Finset.sum_sub_distrib,mul_sub] at hs
  have hk := congrFun (avg_const T M (K x)) x
  have hc := congrFun (avg_const T M (C x)) x
  change _ = _ at hk hc
  unfold avg avgWith at hk hc
  change ((M.val:ℂ)^4)⁻¹ * (∑ _r : Residues M, K x) = K x at hk
  change ((M.val:ℂ)^4)⁻¹ * (∑ _r : Residues M, C x) = C x at hc
  rw [hk,hc] at hs
  exact hs

#print axioms residue_representative
#print axioms representative_residue
#print axioms representative_range
#print axioms mesh_coarse
#print axioms same_residue_coarse
#print axioms residue_card
#print axioms coefficient_residue_congr
#print axioms avgWith_independent
#print axioms avg_invariant
#print axioms avg_const
#print axioms averaged_coboundary
end Step17Prep.TranslationAverage
