import ContactFourier
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact finite-cutoff source contact supplier. No physical coefficients
are generated here: the normalized ordered word coefficients must come from
Products §§2–4 and the original common unmarked history. -/
open Filter Set
open scoped Topology BigOperators ContDiff SchwartzMap
noncomputable section
namespace Step16Contact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def directional (h : X) (f : X → ℂ) : X → ℂ :=
  fun x => fderiv ℝ f x h

theorem smooth_directional (h : X) {f : X → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directional h f) :=
  (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

def slotVector {k : ℕ} (i : Fin k) (h : X) : Fin k → X :=
  Function.update 0 i h

theorem productProfile_smooth {k : ℕ} {f : Fin k → X → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (productProfile f) := by
  unfold productProfile
  exact contDiff_prod fun i _ => (hf i).comp (contDiff_apply ℝ X i)

theorem directional_productProfile {k : ℕ}
    (i : Fin k) (h : X) (f : Fin k → X → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    directional (slotVector i h) (productProfile f) =
      productProfile (Function.update f i (directional h (f i))) := by
  funext x
  let hline : ℝ → Fin k → X := fun t => x + t • slotVector i h
  have hld : HasDerivAt hline (slotVector i h) 0 := by
    simpa [hline] using ((hasDerivAt_id (0:ℝ)).smul_const (slotVector i h)).const_add x
  have hfd := (((productProfile_smooth hf).differentiable (by simp) x).hasFDerivAt
    ).comp_hasDerivAt_of_eq (0:ℝ) hld (by simp [hline])
  let c := ∏ j ∈ (Finset.univ.erase i), f j (x j)
  have hsingle : HasDerivAt (fun t : ℝ => f i (x i + t • h))
      (directional h (f i) (x i)) 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).smul_const h).const_add (x i)
    simpa [directional, Function.comp_def] using (((hf i).differentiable (by simp) (x i)).hasFDerivAt
      ).comp_hasDerivAt_of_eq (0:ℝ) hh (by simp)
  have he : productProfile f ∘ hline = fun t => (f i (x i+t • h))*c := by
    funext t
    unfold Function.comp productProfile
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    simp only [hline, Pi.add_apply, Pi.smul_apply, slotVector,
      Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hd := (hsingle.mul_const c)
  rw [← he] at hd
  have huniq := hfd.unique hd
  unfold directional
  change fderiv ℝ (productProfile f) x (slotVector i h) = _
  rw [show fderiv ℝ (productProfile f) x (slotVector i h) =
      directional h (f i) (x i) * c by simpa [Function.comp_def, hline, directional] using huniq]
  unfold productProfile c
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The order of the derivative directions is explicit: the head is the
outermost derivative. No mixed-derivative interchange is presumed. -/
def nestedJet : List X → (X → ℂ) → (X → ℂ)
  | [], f => f
  | h :: hs, f => directional h (nestedJet hs f)

theorem smooth_nestedJet (hs : List X) {f : X → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (nestedJet hs f) := by
  induction hs with
  | nil => exact hf
  | cons h hs ih => exact smooth_directional h ih

theorem nestedJet_eq_iteratedFDeriv (hs : List X) {f : X → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    nestedJet hs f = fun x => iteratedFDeriv ℝ hs.length f x (fun j => hs.get j) := by
  induction hs with
  | nil =>
    funext x
    simp [nestedJet, iteratedFDeriv_zero_apply]
  | cons h hs ih =>
    rw [nestedJet, ih]
    funext x
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ hs.length f) x :=
      hf.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top hs.length)
    change directional h (fun y => iteratedFDeriv ℝ hs.length f y (fun j => hs.get j)) x =
      iteratedFDeriv ℝ (hs.length+1) f x (fun j => (h::hs).get j)
    rw [hd.iteratedFDeriv_succ_apply_left']
    rfl

/-- Apply the prescribed derivative directions only to their designated
external-profile slots; spectators need not have the same positions. -/
def slotDerivatives {k : ℕ} : List (Fin k × X) → (Fin k → X → ℂ) → (Fin k → X → ℂ)
  | [], f => f
  | (i,h) :: hs, f =>
    Function.update (slotDerivatives hs f) i (directional h (slotDerivatives hs f i))

theorem smooth_slotDerivatives {k : ℕ} (hs : List (Fin k × X))
    {f : Fin k → X → ℂ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ∀ i, ContDiff ℝ ∞ (slotDerivatives hs f i) := by
  induction hs with
  | nil => exact hf
  | cons hd hs ih =>
    obtain ⟨i,h⟩ := hd
    intro j
    by_cases e : j = i
    · subst j
      simpa [slotDerivatives] using smooth_directional h (ih i)
    · simpa [slotDerivatives, Function.update_of_ne e] using ih j

theorem product_slotDerivatives {k : ℕ} (hs : List (Fin k × X))
    (f : Fin k → X → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    nestedJet (hs.map fun p => slotVector p.1 p.2) (productProfile f) =
      productProfile (slotDerivatives hs f) := by
  induction hs with
  | nil => rfl
  | cons hd hs ih =>
    obtain ⟨i,h⟩ := hd
    simp only [List.map_cons, nestedJet, ih, slotDerivatives]
    exact directional_productProfile i h _ (smooth_slotDerivatives hs hf)

/-- Exact product-profile evaluation of a joint contact, including
arbitrary derivative jets on the spectator labels. -/
theorem jointJet_eq_slotDerivatives {k : ℕ} (hs : List (Fin k × X))
    (f : Fin k → X → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (z : Fin k → X) :
    iteratedFDeriv ℝ (hs.map fun p => slotVector p.1 p.2).length
      (productProfile f) z
      (fun j => (hs.map fun p => slotVector p.1 p.2).get j) =
      ∏ i, slotDerivatives hs f i (z i) := by
  rw [← congrFun (nestedJet_eq_iteratedFDeriv _ (productProfile_smooth hf)) z,
    product_slotDerivatives hs f hf]
  rfl

section OrderedExponent

variable {A R : Type*} [Ring A] [Algebra ℂ A] [Fintype R]

/-- Preserve the actual order of the exponent factors, rather than
assuming that their physical odd subwords commute separately. -/
def orderedWord (a : R → A) : (m : ℕ) → (Fin m → R) → A
  | 0, _ => 1
  | m+1, w => a (w 0) * orderedWord a m (Fin.tail w)

theorem pow_sum_orderedWord (a : R → A) (m : ℕ) :
    (∑ r, a r)^m = ∑ w : Fin m → R, orderedWord a m w := by
  classical
  induction m with
  | zero => simp [orderedWord, Fintype.card_fun]
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun v : R × (Fin m → R) => a v.1 * orderedWord a m v.2)]
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => R))
    intro v
    simp [orderedWord, Fin.consEquiv_apply, Fin.tail_def]

/-- Finite nilpotent exponential through the coefficient extractor.
K is the number of labels. The true nilpotence and the normalization
by the nonzero integrated vacuum are obligations of the physical input. -/
def normalizedExpCoeff (a : R → A) (K : ℕ) (readout : A →ₗ[ℂ] ℂ) : ℂ :=
  ∑ m ∈ Finset.range (K+1), (m.factorial : ℂ)⁻¹ *
    readout ((∑ r, a r)^m)

theorem normalizedExpCoeff_ordered (a : R → A) (K : ℕ) (readout : A →ₗ[ℂ] ℂ) :
    normalizedExpCoeff a K readout =
    ∑ m ∈ Finset.range (K+1), ∑ w : Fin m → R,
      (m.factorial : ℂ)⁻¹ * readout (orderedWord a m w) := by
  unfold normalizedExpCoeff
  apply Finset.sum_congr rfl
  intro m _
  rw [pow_sum_orderedWord, map_sum, Finset.mul_sum]

/-- Dropping exactly the chosen class of exponent atoms (for example,
multi-label scalar subtractions, *not* the singleton subtractions). -/
def omitAtoms (dropAtom : R → Prop) [DecidablePred dropAtom] (a : R → A) (r : R) : A :=
  if dropAtom r then 0 else a r

theorem orderedWord_omit (dropAtom : R → Prop) [DecidablePred dropAtom] (a : R → A)
    (m : ℕ) (w : Fin m → R) :
    orderedWord (omitAtoms dropAtom a) m w =
      if ∃ j, dropAtom (w j) then 0 else orderedWord a m w := by
  induction m with
  | zero => simp [orderedWord]
  | succ m ih =>
    have he : (∃ j, dropAtom (w j)) ↔ dropAtom (w 0) ∨ ∃ j, dropAtom (Fin.tail w j) := by
      constructor
      · rintro ⟨j, hj⟩
        refine Fin.cases (fun h => Or.inl h) (fun t h => Or.inr ⟨t,h⟩) j hj
      · rintro (h | ⟨j,h⟩)
        · exact ⟨0,h⟩
        · exact ⟨j.succ,h⟩
    simp only [he]
    simp only [orderedWord, omitAtoms, ih]
    by_cases h0 : dropAtom (w 0) <;> by_cases h1 : ∃ j, dropAtom (Fin.tail w j) <;>
      simp [h0,h1]

/-- Exact difference of the two exponent prescriptions. Every surviving
word contains a designated atom; all factorials and actual source ordering
are kept. This avoids incorrectly subtracting only the highest degree
counterterm or averaging products of scalar coefficients directly. -/
theorem normalizedExpCoeff_difference (dropAtom : R → Prop) [DecidablePred dropAtom]
    (a : R → A) (K : ℕ) (readout : A →ₗ[ℂ] ℂ) :
    normalizedExpCoeff a K readout -
        normalizedExpCoeff (omitAtoms dropAtom a) K readout =
      ∑ m ∈ Finset.range (K+1), ∑ w : Fin m → R,
        if ∃ j, dropAtom (w j)
        then (m.factorial : ℂ)⁻¹ * readout (orderedWord a m w)
        else 0 := by
  rw [normalizedExpCoeff_ordered, normalizedExpCoeff_ordered, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [orderedWord_omit]
  split <;> simp_all

end OrderedExponent

section SourceSupplier

variable {A R : Type*} [Ring A] [Algebra ℂ A] [Fintype R]

/-- External labels occur exactly once in a compatible ordered word.
The empty exponent atom is excluded. These are source-label tests,
not disjointness tests on physical sites or gauge histories. -/
def CompatibleWord {k m : ℕ} (labels : R → Finset (Fin k)) (w : Fin m → R) : Prop :=
  (∀ j, (labels (w j)).Nonempty) ∧
    ∀ i : Fin k, ∃! j : Fin m, i ∈ labels (w j)

/-- Full joint evaluation tuple together with the ordered list of
directions assigned to labelled external slots. Directions may thus
include differentiation on spectator fields. -/
structure WordJetData (k : ℕ) (X : Type*) where
  z : Fin k → X
  dirs : List (Fin k × X)

/-- Joint jet on the full external space, not one independent integration
or test space per subset. -/
def WordJetData.toCLM {k : ℕ} (data : WordJetData k X) :
    𝓢(Fin k → X, ℂ) →L[ℂ] ℂ :=
  jetEvaluation data.z
    (data.dirs.map fun p => slotVector p.1 p.2).length
    (fun j => (data.dirs.map fun p => slotVector p.1 p.2).get j)

theorem WordJetData.toCLM_product {k : ℕ} (data : WordJetData k X)
    (f : Fin k → X → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (Φ : 𝓢(Fin k → X, ℂ)) (hΦ : (Φ : (Fin k → X) → ℂ) = productProfile f) :
    data.toCLM Φ = ∏ i, slotDerivatives data.dirs f i (data.z i) := by
  unfold WordJetData.toCLM
  rw [jetEvaluation_apply, hΦ]
  exact jointJet_eq_slotDerivatives data.dirs f hf data.z

/-- The exact coefficient in front of each compatible word is computed
from base by the *same* normalized readout, not assigned arbitrarily.
All actual source signs, gauge/fermion interactions, and spectator
correlations reside in that readout. -/
def sourceWordContacts {k : ℕ} (labels : R → Finset (Fin k))
    (dropAtom : R → Prop) (base : R → A) (readout : A →ₗ[ℂ] ℂ)
    (data : ∀ m, (Fin m → R) → WordJetData k X) :
    𝓢(Fin k → X, ℂ) →L[ℂ] ℂ := by
  classical
  exact ∑ m ∈ Finset.range (k+1), ∑ w : Fin m → R,
    if (∃ j, dropAtom (w j)) ∧ CompatibleWord labels w then
      ((m.factorial : ℂ)⁻¹ * readout (orderedWord base m w)) • (data m w).toCLM
    else 0

/-- Physical input interface for a fixed cutoff. base is the very same
source atom list stripped of profile readouts, and a carries their actual
profile readouts. This proves the contact difference on product profiles
from exact structural facts about the original source, not from a bound
on an unrelated finite jet functional. -/
theorem physical_exponent_contact_bridge {k : ℕ}
    (labels : R → Finset (Fin k)) (dropAtom : R → Prop) [DecidablePred dropAtom]
    (base a : R → A) (readout : A →ₗ[ℂ] ℂ)
    (data : ∀ m, (Fin m → R) → WordJetData k X)
    (f : Fin k → X → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (Φ : 𝓢(Fin k → X, ℂ)) (hΦ : (Φ : (Fin k → X) → ℂ) = productProfile f)
    (hzero : ∀ m (w : Fin m → R), ¬ CompatibleWord labels w →
      readout (orderedWord a m w) = 0)
    (hreadout : ∀ m (w : Fin m → R), CompatibleWord labels w →
      readout (orderedWord a m w) =
        readout (orderedWord base m w) *
          ∏ i, slotDerivatives (data m w).dirs f i ((data m w).z i)) :
    normalizedExpCoeff a k readout -
      normalizedExpCoeff (omitAtoms dropAtom a) k readout =
      sourceWordContacts labels dropAtom base readout data Φ := by
  classical
  rw [normalizedExpCoeff_difference]
  simp only [sourceWordContacts, ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hd : ∃ j, dropAtom (w j) <;> by_cases hg : CompatibleWord labels w
  · simp only [hd, hg, and_self, if_true, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hreadout _ _ hg, WordJetData.toCLM_product _ f hf Φ hΦ]
    ring
  · simp [hd, hg, hzero _ _ hg]
  · simp [hd, hg]
  · simp [hd, hg]

/-- Exact partial-diagonal support given the actual center and external
labels of the omitted multi-label atoms. Only a single coincident pair
is needed, and no restrictions are imposed on spectator locations. -/
theorem sourceWordContacts_vanish_strictTime {k : ℕ}
    (labels : R → Finset (Fin k)) (dropAtom : R → Prop)
    (base : R → A) (readout : A →ₗ[ℂ] ℂ)
    (data : ∀ m, (Fin m → R) → WordJetData k X)
    (hlocal : ∀ m (w : Fin m → R), CompatibleWord labels w →
      ∀ j, dropAtom (w j) →
        (onPartialDiagonal (labels (w j)) (data m w).z) ∧
        ∃ i ∈ labels (w j), ∃ l ∈ labels (w j), i ≠ l)
    (time : X → ℝ) (Φ : 𝓢(Fin k → X, ℂ))
    (hΦ : tsupport (Φ : (Fin k → X) → ℂ) ⊆
      {y | ∀ i j : Fin k, i < j → time (y j) < time (y i)}) :
    sourceWordContacts labels dropAtom base readout data Φ = 0 := by
  classical
  simp only [sourceWordContacts, ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro m _
  apply Finset.sum_eq_zero
  intro w _
  by_cases hh : (∃ j, dropAtom (w j)) ∧ CompatibleWord labels w
  · rcases hh with ⟨⟨j,hj⟩,hc⟩
    have hh : (∃ j, dropAtom (w j)) ∧ CompatibleWord labels w := ⟨⟨j,hj⟩,hc⟩
    obtain ⟨hl, i, hi, l, hll, hne⟩ := hlocal m w hc j hj
    have hz := strictTime_notMem_partialDiagonal Φ hΦ (labels (w j)) (data m w).z hl i l hi hll hne
    simp [hh, WordJetData.toCLM, jetEvaluation_eq_zero_off_support _ _ _ _ hz]
  · simp [hh]

end SourceSupplier

#print axioms directional_productProfile
#print axioms nestedJet_eq_iteratedFDeriv
#print axioms jointJet_eq_slotDerivatives
#print axioms pow_sum_orderedWord
#print axioms normalizedExpCoeff_ordered
#print axioms normalizedExpCoeff_difference
#print axioms physical_exponent_contact_bridge
#print axioms sourceWordContacts_vanish_strictTime

end Step16Contact
