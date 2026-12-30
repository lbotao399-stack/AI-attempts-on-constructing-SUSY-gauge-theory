import ContactTaylor
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finite signed joint derivative contacts commute with the local Fourier
extension in Limits §§4--5 once the actual smooth expansion converges in
Schwartz topology or at the finite collection of derivative jets.
Plain pointwise Fourier convergence of profile values is not sufficient. -/

open Filter Set
open scoped Topology BigOperators SchwartzMap ContDiff
noncomputable section
namespace Step16Contact

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A finite complex-linear sum of arbitrary-order derivative contacts at
joint tuples, including tuples on partial (not only full) diagonals. -/
def finiteJetContacts {R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) : 𝓢(Y, ℂ) →L[ℂ] ℂ :=
  ∑ r, a r • jetEvaluation (z r) (n r) (v r)

@[simp] theorem finiteJetContacts_apply {R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (f : 𝓢(Y, ℂ)) :
    finiteJetContacts z n v a f =
      ∑ r, a r * iteratedFDeriv ℝ (n r) (f : Y → ℂ) (z r) (v r) := by
  classical
  simp [finiteJetContacts, smul_eq_mul]

/-- Strongest simple interface: a bona-fide Fourier HasSum in Schwartz
topology (not just pointwise) commutes with the entire contact map. -/
theorem hasSum_finiteJetContacts_of_schwartz {I R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (g : I → 𝓢(Y, ℂ)) (f : 𝓢(Y, ℂ))
    (h : HasSum g f) :
    HasSum (fun i => finiteJetContacts z n v a (g i))
      (finiteJetContacts z n v a f) :=
  (finiteJetContacts z n v a).hasSum h

/-- Even the weaker local expansion at a fixed finite set of multilinear
derivative jets suffices for exact exchange. The incoming HasSum is a
norm-topological convergence of the order-n REAL Fréchet derivative
maps on the joint test space, with the original complex coefficient. -/
theorem hasSum_one_jet_of_derivative_hasSum {I : Type*}
    (z : Y) (n : ℕ) (v : Fin n → Y) (g : I → 𝓢(Y, ℂ))
    (f : 𝓢(Y, ℂ))
    (h : HasSum (fun i => iteratedFDeriv ℝ n (g i : Y → ℂ) z)
        (iteratedFDeriv ℝ n (f : Y → ℂ) z)) :
    HasSum (fun i => jetEvaluation z n v (g i)) (jetEvaluation z n v f) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Y) ℂ v).hasSum h

/-- Joint linearity of iterated derivatives in the complex source
coefficient, despite taking the derivative over ℝ. -/
theorem derivative_scale (z : Y) (n : ℕ) (f : 𝓢(Y, ℂ)) (c : ℂ) :
    iteratedFDeriv ℝ n ((c • f : 𝓢(Y, ℂ)) : Y → ℂ) z =
      c • iteratedFDeriv ℝ n (f : Y → ℂ) z := by
  change iteratedFDeriv ℝ n (fun x => c • f x) z = _
  exact iteratedFDeriv_const_smul_apply' (f.smooth (n : ℕ∞)).contDiffAt

/-- Fourier exchange through all contacts when the smooth expansion
has the corresponding derivative HasSum at each contact. No positivity
or point-evaluation representation is involved. -/
theorem hasSum_finiteJetContacts_of_jet_hasSum {I R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (g : I → 𝓢(Y, ℂ)) (f : 𝓢(Y, ℂ))
    (h : ∀ r, HasSum (fun i => iteratedFDeriv ℝ (n r) (g i : Y → ℂ) (z r))
       (iteratedFDeriv ℝ (n r) (f : Y → ℂ) (z r))) :
    HasSum (fun i => finiteJetContacts z n v a (g i))
      (finiteJetContacts z n v a f) := by
  classical
  have hs (r : R) : HasSum (fun i => a r * jetEvaluation (z r) (n r) (v r) (g i))
      (a r * jetEvaluation (z r) (n r) (v r) f) :=
    (hasSum_one_jet_of_derivative_hasSum _ _ _ g f (h r)).mul_left (a r)
  have hfin (s : Finset R) :
      HasSum (fun i => ∑ r ∈ s, a r * jetEvaluation (z r) (n r) (v r) (g i))
        (∑ r ∈ s, a r * jetEvaluation (z r) (n r) (v r) f) := by
    induction s using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : I => (0:ℂ)) 0)
    | @insert r s hr ih =>
      simpa [Finset.sum_insert hr] using (hs r).add ih
  simpa [finiteJetContacts_apply] using hfin Finset.univ

/-- Explicit Fourier coefficients variant; the incoming assumption
is the local smooth Fourier series for the actual derivative maps. -/
theorem hasSum_fourier_contacts {I R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (c : I → ℂ) (e : I → 𝓢(Y, ℂ)) (f : 𝓢(Y, ℂ))
    (h : ∀ r, HasSum (fun i => c i • iteratedFDeriv ℝ (n r) (e i : Y → ℂ) (z r))
       (iteratedFDeriv ℝ (n r) (f : Y → ℂ) (z r))) :
    HasSum (fun i => c i * finiteJetContacts z n v a (e i))
      (finiteJetContacts z n v a f) := by
  have h' (r : R) :
      HasSum (fun i => iteratedFDeriv ℝ (n r) ((c i • e i : 𝓢(Y, ℂ)) : Y → ℂ) (z r))
        (iteratedFDeriv ℝ (n r) (f : Y → ℂ) (z r)) := by
    simpa only [derivative_scale] using h r
  simpa [map_smul, smul_eq_mul] using
    hasSum_finiteJetContacts_of_jet_hasSum z n v a (fun i => c i • e i) f h'

/-- Finite signed jet functional mapped-series estimate. K depends
on the original finite list, derivative directions, and contact coefficients;
nothing here bounds these data uniformly in regulator, levels, or list length. -/
def jetConstant {R : Type*} [Fintype R] (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (A : R → ℝ) : ℝ :=
  ∑ r, ‖a r‖ * (∏ j, ‖v r j‖) * A r

theorem jetConstant_nonneg {R : Type*} [Fintype R]
    (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (A : R → ℝ) (hA : ∀ r, 0 ≤ A r) :
    0 ≤ jetConstant n v a A := by
  unfold jetConstant
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (hA r)

/-- A local smooth Fourier component may carry polynomial growth in
frequency. Once derivative growth is bounded at every actual contact,
the scalar jet sum pays it with the original coefficients intact. -/
theorem finiteJetContacts_norm_bound {R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (A : R → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (e : 𝓢(Y, ℂ))
    (hDeriv : ∀ r, ‖iteratedFDeriv ℝ (n r) (e : Y → ℂ) (z r)‖ ≤ A r * G) :
    ‖finiteJetContacts z n v a e‖ ≤ jetConstant n v a A * G := by
  classical
  rw [finiteJetContacts_apply]
  calc
    _ ≤ ∑ r, ‖a r * iteratedFDeriv ℝ (n r) (e : Y → ℂ) (z r) (v r)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r, ‖a r‖ * (A r * G * ∏ j, ‖v r j‖) := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDeriv r) (by positivity))
    _ = _ := by
      unfold jetConstant
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- The product of the coefficient decay and the derivative growth
can be any proven summable majorant. This yields absolute convergence
in the scalar contact readouts, even if not yet in full Schwartz topology. -/
theorem summable_norm_fourier_contacts {I R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (A : R → ℝ) (hA : ∀ r, 0 ≤ A r)
    (c : I → ℂ) (e : I → 𝓢(Y, ℂ)) (decay growth : I → ℝ)
    (hc : ∀ i, ‖c i‖ ≤ decay i) (hg : ∀ i, 0 ≤ growth i)
    (hd : ∀ i r, ‖iteratedFDeriv ℝ (n r) (e i : Y → ℂ) (z r)‖ ≤ A r * growth i)
    (hs : Summable (fun i => decay i * growth i)) :
    Summable (fun i => ‖c i * finiteJetContacts z n v a (e i)‖) := by
  have hK := jetConstant_nonneg n v a A hA
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _
    (hs.mul_left (jetConstant n v a A))
  intro i
  have hdec := (norm_nonneg (c i)).trans (hc i)
  rw [norm_mul]
  calc
    _ ≤ decay i * (jetConstant n v a A * growth i) :=
      mul_le_mul (hc i) (finiteJetContacts_norm_bound z n v a A (growth i)
        (hg i) (e i) (hd i)) (norm_nonneg _) hdec
    _ = _ := by ring

/-- Once the actual smooth Fourier expansion converges at the required
jets, the preceding absolute-sum estimate bounds the value on the joint
test by the explicit finite jet constant times the summable majorant.
This is the derivative-contact version of the local Fourier lifting
bound; the analogous finite point sum is only the case n=0. -/
theorem fourier_contact_norm_bound {I R : Type*} [Fintype R]
    (z : R → Y) (n : R → ℕ) (v : ∀ r, Fin (n r) → Y)
    (a : R → ℂ) (A : R → ℝ) (hA : ∀ r, 0 ≤ A r)
    (c : I → ℂ) (e : I → 𝓢(Y, ℂ)) (decay growth : I → ℝ)
    (hc : ∀ i, ‖c i‖ ≤ decay i) (hg : ∀ i, 0 ≤ growth i)
    (hd : ∀ i r, ‖iteratedFDeriv ℝ (n r) (e i : Y → ℂ) (z r)‖ ≤ A r * growth i)
    (hs : Summable (fun i => decay i * growth i)) (f : 𝓢(Y, ℂ))
    (h : ∀ r, HasSum (fun i => c i • iteratedFDeriv ℝ (n r) (e i : Y → ℂ) (z r))
       (iteratedFDeriv ℝ (n r) (f : Y → ℂ) (z r))) :
    ‖finiteJetContacts z n v a f‖ ≤ jetConstant n v a A * ∑' i, decay i * growth i := by
  have ha := summable_norm_fourier_contacts z n v a A hA c e decay growth hc hg hd hs
  have he := (hasSum_fourier_contacts z n v a c e f h).tsum_eq
  rw [← he]
  calc
    _ ≤ ∑' i, ‖c i * finiteJetContacts z n v a (e i)‖ := norm_tsum_le_tsum_norm ha
    _ ≤ ∑' i, jetConstant n v a A * (decay i * growth i) := by
      refine Summable.tsum_le_tsum ?_ ha (hs.mul_left _)
      intro i
      have hdec := (norm_nonneg (c i)).trans (hc i)
      rw [norm_mul]
      calc
        _ ≤ decay i * (jetConstant n v a A * growth i) :=
          mul_le_mul (hc i) (finiteJetContacts_norm_bound z n v a A (growth i)
            (hg i) (e i) (hd i)) (norm_nonneg _) hdec
        _ = _ := by ring
    _ = _ := tsum_mul_left

/-- Exact Limits exponent: coefficient order -(m+d+2) against
growth +m leaves -(d+2), independent of the derivative order m. -/
theorem decay_growth_cancel (r : ℝ) (hr : 0 ≤ r) (m d : ℕ) :
    (1 / (1+r)^(m+d+2)) * (1+r)^m = 1 / (1+r)^(d+2) := by
  have hbase : (1 : ℝ) + r ≠ 0 := by positivity
  rw [show m+d+2=m+(d+2) by omega, pow_add]
  field_simp

section PartialDiagonal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- One coincidence cluster among a larger list: the slots outside s
remain arbitrary. This is the partial-diagonal support of a multi-label
contact, not only the full diagonal of the complete list. -/
def onPartialDiagonal {k : ℕ} (s : Finset (Fin k)) (x : Fin k → X) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, x i = x j

/-- The actual strict time support excludes *every* partial collision
having at least two distinct labels, independent of the coordinates in
the spectator slots. Compactness is not required for this implication. -/
theorem strictTime_notMem_partialDiagonal {k : ℕ} {time : X → ℝ}
    (f : 𝓢(Fin k → X, ℂ))
    (h : tsupport (f : (Fin k → X) → ℂ) ⊆
      {y | ∀ i j : Fin k, i < j → time (y j) < time (y i)})
    (s : Finset (Fin k)) (x : Fin k → X) (hx : onPartialDiagonal s x)
    (i j : Fin k) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    x ∉ tsupport (f : (Fin k → X) → ℂ) := by
  intro hsupport
  rcases lt_or_gt_of_ne hne with hij | hji
  · apply lt_irrefl (time (x i))
    simpa [hx i hi j hj] using h hsupport i j hij
  · apply lt_irrefl (time (x j))
    simpa [hx i hi j hj] using h hsupport j i hji

/-- A product profile excludes ANY joint tuple if some slot is outside
its closed support. This extends the full-diagonal argument. -/
theorem tuple_notMem_product_tsupport {k : ℕ} (f : Fin k → X → ℂ)
    (x : Fin k → X) (h : ∃ j, x j ∉ tsupport (f j)) :
    x ∉ tsupport (productProfile f) := by
  obtain ⟨j, hj⟩ := h
  let U : Set (Fin k → X) := (fun y => y j) ⁻¹' (tsupport (f j))ᶜ
  have hopen : IsOpen U := isClosed_closure.isOpen_compl.preimage (continuous_apply j)
  have hz : x ∈ U := hj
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

/-- A subset contact connecting two disjoint supports vanishes at every
derivative order (including transversal derivatives), for arbitrary
spectator profile values and supports. -/
theorem product_partialDiagonal_derivative_zero {k : ℕ}
    (f : Fin k → X → ℂ) (x : Fin k → X)
    (i j : Fin k) (hij : x i = x j)
    (h : Disjoint (tsupport (f i)) (tsupport (f j))) (n : ℕ) :
    iteratedFDeriv ℝ n (productProfile f) x = 0 := by
  apply derivative_eq_zero_off_support
  apply tuple_notMem_product_tsupport f x
  by_cases hi : x i ∈ tsupport (f i)
  · refine ⟨j, fun hj => ?_⟩
    exact Set.disjoint_left.mp h hi (by simpa [hij] using hj)
  · exact ⟨i, hi⟩

/-- A finite scalar sum of signed jets whose each contact has a (possibly
different) coincident subset with two distinct marks. Every actual
TimeOrdered test is annihilated, including arbitrary joint tests, not
only product-profile tests. -/
theorem partialJetContacts_eq_zero_strictTime {k : ℕ} {R : Type*} [Fintype R]
    (time : X → ℝ) (f : 𝓢(Fin k → X, ℂ))
    (h : tsupport (f : (Fin k → X) → ℂ) ⊆
      {y | ∀ i j : Fin k, i < j → time (y j) < time (y i)})
    (s : R → Finset (Fin k)) (z : R → (Fin k → X))
    (n : R → ℕ) (v : ∀ r, Fin (n r) → (Fin k → X)) (a : R → ℂ)
    (hz : ∀ r, onPartialDiagonal (s r) (z r))
    (hnontrivial : ∀ r, ∃ i ∈ s r, ∃ j ∈ s r, i ≠ j) :
    finiteJetContacts z n v a f = 0 := by
  rw [finiteJetContacts_apply]
  apply Finset.sum_eq_zero
  intro r _
  obtain ⟨i, hi, j, hj, hne⟩ := hnontrivial r
  have hn := strictTime_notMem_partialDiagonal f h (s r) (z r) (hz r) i j hi hj hne
  rw [derivative_eq_zero_off_support hn]
  simp

end PartialDiagonal

#print axioms hasSum_finiteJetContacts_of_schwartz
#print axioms hasSum_fourier_contacts
#print axioms finiteJetContacts_norm_bound
#print axioms summable_norm_fourier_contacts
#print axioms fourier_contact_norm_bound
#print axioms decay_growth_cancel
#print axioms strictTime_notMem_partialDiagonal
#print axioms product_partialDiagonal_derivative_zero
#print axioms partialJetContacts_eq_zero_strictTime
end Step16Contact
