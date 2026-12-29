import XuGap.Sprint23RecordedStep
import XuGap.Sprint23PackingIdentity

/-! Absolute summation over *both* marked rosters. Right occurrences carry
different cost-one records. This prevents cancellation between right choices
even if they have identical supports. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Ring Records
open scoped Records
variable {I V R S : Type*} [DecidableEq V] [NormedCommRing R] [NormedCommRing S]
variable (X : I → Finset V) (a : I → R) (A : Finset I) (F : R →+* S)

omit [DecidableEq V] in
theorem gas_map : gas X (F ∘ a) A = F (gas X a A) := by
  classical
  unfold gas
  rw [map_sum]
  refine sum_congr rfl fun B _ => ?_
  split
  · rw [map_prod]; rfl
  · exact (map_zero _).symm

theorem pair_map (ha : IsUnit (gas X a A)) (D E : Finset V) :
    pairKernel X (F ∘ a) A D E = F (pairKernel X a A D E) := by
  have h : inverse (F (gas X a A)) = F (inverse (gas X a A)) := by
    rw [← mul_one (inverse _), inverse_mul_eq_iff_eq_mul _ _ _ (ha.map F),
      ← map_mul, mul_inverse_cancel _ ha, map_one]
  unfold pairKernel avoid
  simp only [gas_map,h]
  split <;> simp only [map_sub,map_mul,map_zero]

def tag (i : I) : Stamp I Empty := ⟨{i},∅⟩

variable [Fintype I] [DecidableEq I]
omit [DecidableEq V] in
theorem tagged_norm (f : I → R) :
    ∑ i ∈ A, ‖f i‖ ≤ ‖∑ i ∈ A, MonoidAlgebra.single (tag i) (f i)‖ := by
  classical
  have inj : Function.Injective (tag (I := I)) := by
    intro i j he
    exact singleton_injective (congrArg Stamp.sites he)
  let k := ∑ i ∈ A, MonoidAlgebra.single (tag i) (f i)
  have he (i : I) (hi : i ∈ A) : k (tag i) = f i := by
    unfold k
    rw [Finsupp.finset_sum_apply, sum_eq_single_of_mem i hi]
    · simp [MonoidAlgebra.single_apply]
    · intro j _ hji
      rw [MonoidAlgebra.single_apply, if_neg (fun h => hji (inj h))]
  change _ ≤ ∑ g, Cost.wt g * ‖k g‖
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (A.image tag))
    (fun g _ _ => mul_nonneg (Cost.pos g).le (norm_nonneg _)))
  rw [sum_image inj.injOn]
  refine sum_le_sum fun i hi => ?_
  rw [he i hi]
  change ‖f i‖ ≤ Real.exp (2*((∅ : Finset Empty).card:ℝ)) * ‖f i‖
  simp

/-- A lift in which the norm dominates the absolute sum over all right
partners, while the gas is still the original common unmarked one. -/
theorem lift_pairs (q : I → R) (p : R) (D : Finset V)
    (hx : ∀ i ∈ A, (X i).Nonempty) (ha : IsUnit (gas X a A)) :
    (∑ i ∈ A, ‖p * q i * pairKernel X a A D (X i)‖) ≤
    ‖MonoidAlgebra.single (1 : Stamp I Empty) p *
      covariance X (MonoidAlgebra.singleOneRingHom ∘ a)
        (fun i => MonoidAlgebra.single (tag i) (q i)) A D‖ := by
  refine (tagged_norm A (fun i => p * q i * pairKernel X a A D (X i))).trans_eq ?_
  rw [covariance_pairs X _ _ A D hx, mul_sum]
  apply congrArg norm
  refine sum_congr rfl fun i _ => ?_
  rw [pair_map X a A _ ha, MonoidAlgebra.singleOneRingHom_apply,
    MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,mul_one,one_mul,mul_assoc]

variable [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [NormOneClass R]
variable {J O : Type*} [DecidableEq O] {X A} {o : I → O} {n : I → ℕ} {u v C : ℝ}

/-- Absolute regular-gas birth estimate, including coincident left and right
supports and arbitrary unmarked chains. No loss depending on either roster. -/
theorem absolute_pairs (hu : 0 < u) (hu' : u ≤ 1) (hv : 4*u*v ≤ 1)
    (hC : 0 ≤ C) (hc : Cover A X o n v C)
    (q : I → R) {g₀ g₂ : ℝ} (h₀ : 0 ≤ g₀) (h₂ : 0 ≤ g₂)
    (ha : rooted A o n a g₀) (hq : rooted A o n q g₂) (hs : 300*C*g₀ ≤ u/16)
    (B : Finset J) (p : J → R) (Y : J → Finset V) (l : J → ℕ)
    (hy : ∀ j ∈ B, ((Y j).card:ℝ) ≤ v*l j)
    (r : V → ℝ) (s : ℝ)
    (hdiam : ∀ i ∈ A, ∀ x ∈ X i, ∀ y ∈ X i, r x - r y ≤ (n i:ℝ)/2)
    (hr : ∀ i ∈ A, q i ≠ 0 → ∀ x ∈ X i, r x ≤ (n i:ℝ)/2)
    (hl : ∀ j ∈ B, ∀ x ∈ Y j, s - (l j:ℝ)/2 ≤ r x) :
    IsUnit (gas X a A) ∧
    (∑ j ∈ B, ∑ i ∈ A, ‖p j * q i * pairKernel X a A (Y j) (X i)‖) ≤
      (4800*C/u) * Real.exp (-s) * g₂ * ∑ j ∈ B, ‖p j‖ * Real.exp (l j:ℝ) := by
  letI : CompleteSpace R := FiniteDimensional.complete ℝ R
  have ia := (conn_regular hu hu' hv hC hc a q h₀ h₂ ha hq hs B p Y l hy r s hdiam hr hl).1
  let L : R →+* MonoidAlgebra R (Stamp I Empty) := MonoidAlgebra.singleOneRingHom
  let Q := fun i => MonoidAlgebra.single (tag i) (q i)
  have eL (z : R) : ‖L z‖ = ‖z‖ := by
    rw [norm_mass, show L z = MonoidAlgebra.single 1 z by rfl, mass_single,Cost.one,one_mul]
  have eQ (i : I) : ‖Q i‖ = ‖q i‖ := by simp [Q,stamp_norm,tag]
  have hL : rooted A o n (L ∘ a) g₀ := by simpa only [rooted,Function.comp_apply,eL] using ha
  have hQ : rooted A o n Q g₂ := by simpa only [rooted,eQ] using hq
  have h := (conn_regular hu hu' hv hC hc (L ∘ a) Q h₀ h₂ hL hQ hs B (L ∘ p) Y l hy r s
    hdiam (fun i hi hne => hr i hi (by intro he; apply hne; simp [Q,he])) hl).2
  simp only [Function.comp_apply, eL] at h
  exact ⟨ia,(sum_le_sum fun j _ => lift_pairs X a A q (p j) (Y j) hc.live ia).trans h⟩

end XuGap.Sprint23
#print axioms XuGap.Sprint23.gas_map
#print axioms XuGap.Sprint23.pair_map
#print axioms XuGap.Sprint23.tag
#print axioms XuGap.Sprint23.tagged_norm
#print axioms XuGap.Sprint23.lift_pairs
#print axioms XuGap.Sprint23.absolute_pairs
