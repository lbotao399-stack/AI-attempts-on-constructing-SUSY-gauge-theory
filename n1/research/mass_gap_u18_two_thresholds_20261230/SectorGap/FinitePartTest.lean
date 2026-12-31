import SectorGap.FiniteReadings

/-!
# Which scalar discrepancies vanish for every finite part?

On all scalar functions the allowed finite parts are exactly the
complex linear extensions of ordinary limits. If a function is
outside the convergent subspace, the quotient admits a linear
functional that changes its finite part without changing a single
ordinary limit.
-/

noncomputable section
open Filter Topology XuGap
namespace SectorGap.FinitePartTest

theorem separate {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) {v : V} (h : v ∉ S) :
    ∃ p : V →ₗ[ℂ] ℂ, (∀ x ∈ S, p x = 0) ∧ p v ≠ 0 := by
  have n : S.mkQ v ≠ 0 := fun b => h ((Submodule.Quotient.mk_eq_zero S).mp b)
  have e := mt (Module.forall_dual_apply_eq_zero_iff ℂ (S.mkQ v)).mp n
  push_neg at e
  obtain ⟨p,hp⟩ := e
  refine ⟨p.comp S.mkQ,fun x hx => ?_,hp⟩
  change p (S.mkQ x) = 0
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero S).mpr hx,map_zero]

theorem prescribe {f : ℝ → ℂ} (h : f ∉ convergentScalars) (z : ℂ) :
    ∃ L : FinitePart, L.value f = z := by
  obtain ⟨L⟩ := FinitePart.exists_extension
  obtain ⟨p,k,hp⟩ := separate convergentScalars h
  let c := (z - L.value f) / p f
  let R := L.value + c • p
  have b {g : ℝ → ℂ} {w : ℂ} (l : Tendsto g atTop (𝓝 w)) : R g = w := by
    simp [R,k g ⟨w,l⟩,L.limit l]
  refine ⟨⟨R,b⟩,?_⟩
  change L.value f + c * p f = z
  rw [show c * p f = z - L.value f from div_mul_cancel₀ _ hp]
  ring

theorem exact_iff (f : ℝ → ℂ) (z : ℂ) :
    (∀ L : FinitePart, L.value f = z) ↔ Tendsto f atTop (𝓝 z) := by
  constructor
  · intro h
    by_cases k : f ∈ convergentScalars
    · obtain ⟨w,l⟩ := k
      obtain ⟨L⟩ := FinitePart.exists_extension
      rw [← h L,L.limit l]
      exact l
    obtain ⟨L,b⟩ := prescribe k (z+1)
    have n : z + 1 = z + 0 := b.symm.trans ((h L).trans (add_zero _).symm)
    exact (one_ne_zero (add_left_cancel n)).elim
  · exact fun t L => L.limit t

end SectorGap.FinitePartTest

#print axioms SectorGap.FinitePartTest.separate
#print axioms SectorGap.FinitePartTest.prescribe
#print axioms SectorGap.FinitePartTest.exact_iff
