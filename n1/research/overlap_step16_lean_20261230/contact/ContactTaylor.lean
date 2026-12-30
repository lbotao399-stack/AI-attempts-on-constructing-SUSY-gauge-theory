import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!  Step16 auxiliary finite-contact supplier for Products §4 (8).
The jet centre for every label in the joint test is the same physical z.
No change of regulator, source signs, or readout coefficients is used. -/

open Filter Set
open scoped Topology BigOperators SchwartzMap ContDiff
noncomputable section

namespace Step16Contact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- All marked external positions equal the root's central site. -/
def diagonal {k : ℕ} (z : X) : Fin k → X := fun _ => z

/-- A full joint Taylor polynomial of total degree ≤ d at all arguments z.
The derivative order is the joint order, not a separate truncation at each slot. -/
def jointTaylor {k : ℕ} (d : ℕ) (z : X) (f : (Fin k → X) → ℂ) :
    (Fin k → X) → ℂ :=
  fun y => ∑ n ∈ Finset.range (d+1),
    (n.factorial : ℂ)⁻¹ *
      (iteratedFDeriv ℝ n f (diagonal z)) (fun _ => y - diagonal z)

theorem derivative_eq_zero_off_support {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℂ} {z : Y} (h : z ∉ tsupport f) (n : ℕ) :
    iteratedFDeriv ℝ n f z = 0 := by
  by_contra hne
  exact h ((support_iteratedFDeriv_subset (𝕜 := ℝ) n) hne)

/-- Joint Taylor subtraction is exactly local at the full coincidence diagonal. -/
theorem jointTaylor_eq_zero {k : ℕ} (d : ℕ) (z : X)
    (f : (Fin k → X) → ℂ) (h : diagonal z ∉ tsupport f) :
    jointTaylor d z f = 0 := by
  funext y
  unfold jointTaylor
  simp only [derivative_eq_zero_off_support h, ContinuousMultilinearMap.zero_apply, mul_zero,
    Finset.sum_const_zero]
  rfl

/-- Product of all marked-slot test profiles, with their original ordered
labels. The scalar profile factor is commutative; physical odd-source
signs remain in the scalar readout, not in this profile product. -/
def productProfile {k : ℕ} (f : Fin k → X → ℂ) : (Fin k → X) → ℂ :=
  fun y => ∏ i, f i (y i)

/-- Product profiles cannot have support at the full diagonal unless
every slot support contains that same root. -/
theorem diagonal_notMem_product_tsupport {k : ℕ} (f : Fin k → X → ℂ)
    (z : X) (h : ∃ j, z ∉ tsupport (f j)) :
    diagonal z ∉ tsupport (productProfile f) := by
  obtain ⟨j, hj⟩ := h
  let U : Set (Fin k → X) := (fun y => y j) ⁻¹' (tsupport (f j))ᶜ
  have hopen : IsOpen U := isClosed_closure.isOpen_compl.preimage (continuous_apply j)
  have hz : diagonal z ∈ U := hj
  have hzero : ∀ y ∈ U, productProfile f y = 0 := by
    intro y hy
    unfold productProfile
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact image_eq_zero_of_notMem_tsupport hy
  rw [tsupport]
  intro hc
  have hmeet := mem_closure_iff_nhds.mp hc U (hopen.mem_nhds hz)
  obtain ⟨y, hy, hs⟩ := hmeet
  exact hs (hzero y hy)

/-- Every derivative at the coincidence root is zero when the
marked-slot closed supports have no common point. -/
theorem product_jointTaylor_eq_zero {k : ℕ} (d : ℕ)
    (f : Fin k → X → ℂ) (h : ∀ z, ∃ j, z ∉ tsupport (f j)) (z : X) :
    jointTaylor d z (productProfile f) = 0 :=
  jointTaylor_eq_zero d z _ (diagonal_notMem_product_tsupport f z (h z))

/-- The condition holds for a list meeting two disjoint closed supports;
this is the Products §5 separated-group use of local counterterms. -/
theorem no_common_of_disjoint {k : ℕ} (f : Fin k → X → ℂ)
    (i j : Fin k) (h : Disjoint (tsupport (f i)) (tsupport (f j))) :
    ∀ z, ∃ t, z ∉ tsupport (f t) := by
  intro z
  by_cases hi : z ∈ tsupport (f i)
  · exact ⟨j, fun hj => Set.disjoint_left.mp h hi hj⟩
  · exact ⟨i, hi⟩

/-- At one scalar support, exactly the operation W_s(T_{d,z} Phi)
of Products (8), with the short-lift criterion as a supplied predicate.
The scalar readout is the original one; any coefficient and spin sign
already in it is retained. We only need W(0)=0 on this polynomial domain,
not the stronger (usually false) extension as a linear derivative map on
all arbitrary nonsmooth functions. The case w_I<0 is handled by no subtraction,
not interpreted as Taylor degree zero. -/
def localScalar {k : ℕ} (d : ℕ) (z : X) (shortLift : Bool)
    (W : ((Fin k → X) → ℂ) → ℂ) (f : (Fin k → X) → ℂ) : ℂ :=
  if shortLift then W (jointTaylor d z f) else 0

/-- On profiles crossing disjoint groups even a signed, derivative-sensitive
original W vanishes because the entire local Taylor polynomial is zero. -/
theorem localScalar_eq_zero_separated {k : ℕ} (d : ℕ) (z : X)
    (shortLift : Bool) (W : ((Fin k → X) → ℂ) → ℂ) (hW : W 0 = 0)
    (f : Fin k → X → ℂ) (i j : Fin k)
    (h : Disjoint (tsupport (f i)) (tsupport (f j))) :
    localScalar d z shortLift W (productProfile f) = 0 := by
  unfold localScalar
  rw [product_jointTaylor_eq_zero d f (no_common_of_disjoint f i j h) z, hW]
  split <;> rfl

/-- All root/level scalar contact subtractions crossing disjoint groups
vanish. No positivity or division by a subword vacuum is used. -/
theorem scalarSum_eq_zero_separated {k : ℕ} {R : Type*} [Fintype R]
    (d : R → ℕ) (z : R → X) (shortLift : R → Bool)
    (W : R → ((Fin k → X) → ℂ) → ℂ) (hW : ∀ r, W r 0 = 0)
    (f : Fin k → X → ℂ)
    (i j : Fin k) (h : Disjoint (tsupport (f i)) (tsupport (f j))) :
    (∑ r, localScalar (d r) (z r) (shortLift r) (W r) (productProfile f)) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  exact localScalar_eq_zero_separated _ _ _ _ (hW r) f i j h

/-- Each finite contact jet (including derivative contacts) is a continuous
linear functional on the *joint* Schwartz space. Coefficients used to combine
these jets may be complex and signed. -/
def jetEvaluation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : Y) (n : ℕ) (v : Fin n → Y) : 𝓢(Y, ℂ) →L[ℂ] ℂ := by
  classical
  refine SchwartzMap.mkCLMtoNormedSpace
    (fun f : 𝓢(Y, ℂ) => iteratedFDeriv ℝ n (f : Y → ℂ) z v) ?_ ?_ ?_
  · intro f g
    change iteratedFDeriv ℝ n ((f : Y → ℂ) + (g : Y → ℂ)) z v = _
    have hf : ContDiffAt ℝ n (f : Y → ℂ) z :=
      (f.smooth (n : ℕ∞)).contDiffAt
    have hg : ContDiffAt ℝ n (g : Y → ℂ) z :=
      (g.smooth (n : ℕ∞)).contDiffAt
    rw [iteratedFDeriv_add_apply hf hg]
    rfl
  · intro c f
    change iteratedFDeriv ℝ n (fun x => c • f x) z v = _
    have hf : ContDiffAt ℝ n (f : Y → ℂ) z :=
      (f.smooth (n : ℕ∞)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply' hf]
    rfl
  · refine ⟨{(0,n)}, ∏ i, ‖v i‖, by positivity, ?_⟩
    intro f
    simp only [Finset.sup_singleton]
    calc
      ‖iteratedFDeriv ℝ n (f : Y → ℂ) z v‖ ≤
          ‖iteratedFDeriv ℝ n (f : Y → ℂ) z‖ * ∏ i, ‖v i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (SchwartzMap.seminorm ℂ 0 n) f * ∏ i, ‖v i‖ :=
        mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n z)
          (by positivity)
      _ = _ := mul_comm _ _

@[simp] theorem jetEvaluation_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : Y) (n : ℕ) (v : Fin n → Y) (f : 𝓢(Y, ℂ)) :
    jetEvaluation z n v f = iteratedFDeriv ℝ n (f : Y → ℂ) z v := rfl

theorem jetEvaluation_eq_zero_off_support {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Y) (n : ℕ)
    (v : Fin n → Y) (f : 𝓢(Y, ℂ)) (h : z ∉ tsupport (f : Y → ℂ)) :
    jetEvaluation z n v f = 0 := by
  rw [jetEvaluation_apply, derivative_eq_zero_off_support h]
  rfl

/-- Arbitrary finite signed contact jets at full coincidence roots, with
potentially different orders. This is the form of local Taylor readouts
written as explicit derivative coefficients. -/
def diagonalJets {k : ℕ} {R : Type*} [Fintype R]
    (z : R → X) (n : R → ℕ) (v : ∀ r, Fin (n r) → (Fin k → X))
    (c : R → ℂ) : 𝓢(Fin k → X, ℂ) →L[ℂ] ℂ :=
  ∑ r, c r • jetEvaluation (diagonal (z r)) (n r) (v r)

theorem diagonalJets_eq_zero_off_diagonal {k : ℕ} {R : Type*} [Fintype R]
    (z : R → X) (n : R → ℕ) (v : ∀ r, Fin (n r) → (Fin k → X))
    (c : R → ℂ) (f : 𝓢(Fin k → X, ℂ))
    (h : ∀ x, diagonal x ∉ tsupport (f : (Fin k → X) → ℂ)) :
    diagonalJets z n v c f = 0 := by
  classical
  simp only [diagonalJets, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [jetEvaluation_eq_zero_off_support _ _ _ f (h _), smul_zero]

/-- A contact functional: evaluation at a fixed full-coincidence tuple.
It is continuous for the actual Schwartz topology. -/
def contactEvaluation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Y) :
    𝓢(Y, ℂ) →L[ℂ] ℂ := by
  classical
  refine SchwartzMap.mkCLMtoNormedSpace (fun f : 𝓢(Y, ℂ) => f z) ?_ ?_ ?_
  · intro f g
    exact SchwartzMap.add_apply f g z
  · intro c f
    simp
  · refine ⟨{(0, 0)}, 1, by norm_num, ?_⟩
    intro f
    simp only [Finset.sup_singleton, one_mul]
    exact SchwartzMap.norm_le_seminorm ℂ f z

@[simp] theorem contactEvaluation_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (z : Y) (f : 𝓢(Y, ℂ)) : contactEvaluation z f = f z := rfl

/-- Explicit nonzero Schwartz witness. -/
theorem exists_contact_witness {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (z : Y) : ∃ f : 𝓢(Y, ℂ), f z = 1 := by
  obtain ⟨u, _, hu, hsmooth, _, huz⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Filter.univ_mem : Set.univ ∈ 𝓝 z)
  let v := Complex.ofRealCLM ∘ u
  have hvc : HasCompactSupport v := hu.comp_left rfl
  have hvs : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hsmooth
  refine ⟨hvc.toSchwartzMap hvs, ?_⟩
  change (u z : ℂ) = 1
  norm_cast

/-- Adversarial contact ambiguity: even with continuity fixed, separated
test data does not determine the extension. This is a contact at a real
physical root; the input can be any existing candidate distribution and
a nonzero complex coefficient. -/
theorem contact_ambiguity {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (z : Y) (T : 𝓢(Y, ℂ) →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0) :
    (∀ f : 𝓢(Y, ℂ), z ∉ tsupport (f : Y → ℂ) →
          (T + c • contactEvaluation z) f = T f) ∧
      T + c • contactEvaluation z ≠ T := by
  constructor
  · intro f h
    have hz : f z = 0 := image_eq_zero_of_notMem_tsupport h
    simp [hz]
  · intro he
    obtain ⟨f, hf⟩ := exists_contact_witness z
    have hh := congrArg (fun (F : 𝓢(Y, ℂ) →L[ℂ] ℂ) => F f) he
    simp [hf] at hh
    exact hc hh

/-- Exact open strict-time support obstruction from the target's
TimeOrdered predicate. For k≥2 choose one i<j; no full-coincidence root
can lie in the test support. The compactness half of TimeOrdered is not
needed for this implication. -/
theorem strictTime_notMem_diagonal {k : ℕ} {time : X → ℝ} (i j : Fin k)
    (hij : i < j) (z : X) (f : 𝓢(Fin k → X, ℂ))
    (h : tsupport (f : (Fin k → X) → ℂ) ⊆
      {y | ∀ a b : Fin k, a < b → time (y b) < time (y a)}) :
    diagonal z ∉ tsupport (f : (Fin k → X) → ℂ) := by
  intro hz
  exact lt_irrefl (time z) (h hz i j hij)

/-- Therefore all strict-time tests of a list (in particular actual
TimeOrdered tests) can agree for two different tempered joint test
functionals, even with a nonzero finite contact coefficient. -/
theorem strictTime_contact_ambiguity [FiniteDimensional ℝ X] {k : ℕ}
    (time : X → ℝ) (i j : Fin k) (hij : i < j) (z : X)
    (T : 𝓢(Fin k → X, ℂ) →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0) :
    (∀ f : 𝓢(Fin k → X, ℂ),
      tsupport (f : (Fin k → X) → ℂ) ⊆
      {y | ∀ a b : Fin k, a < b → time (y b) < time (y a)} →
        (T + c • contactEvaluation (diagonal (k:=k) z)) f = T f) ∧
      T + c • contactEvaluation (diagonal (k:=k) z) ≠ T := by
  rcases contact_ambiguity (diagonal (k:=k) z) T c hc with ⟨hvanish, hneq⟩
  exact ⟨fun f h => hvanish f (strictTime_notMem_diagonal i j hij z f h), hneq⟩

#print axioms jointTaylor_eq_zero
#print axioms jetEvaluation
#print axioms diagonalJets_eq_zero_off_diagonal
#print axioms product_jointTaylor_eq_zero
#print axioms scalarSum_eq_zero_separated
#print axioms contact_ambiguity
#print axioms strictTime_contact_ambiguity

end Step16Contact
