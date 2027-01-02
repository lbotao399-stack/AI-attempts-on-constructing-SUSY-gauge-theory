import FieldShift

/-! # Bounded lattice readings control uniform translations of a fixed ordered test

Sampling spacings and displacements are independent.  In particular the
displacements may be the remainders after subtracting whole lattice steps.
-/
namespace Paper.Reflection
open Filter
open scoped SchwartzMap ContDiff Topology lp
noncomputable section
variable {k : ℕ} {F : 𝓢(Fin k → Space,ℂ)}

theorem orderedMotion_window (hF : TimeOrdered F) (v : Space) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K : Set (Fin k → Space), IsCompact K ∧
      K ⊆ {y | ∀ i j, i < j → y j 3 < y i 3} ∧
      Function.support F ⊆ K ∧
      ∀ s ∈ Set.Icc 0 t, Function.support (fun y => F (y + s • (fun _ => v))) ⊆ K := by
  let J : ℝ × (Fin k → Space) → Fin k → Space := fun p => p.2 - p.1 • (fun _ => v)
  refine ⟨J '' (Set.Icc 0 t ×ˢ tsupport F),
    (isCompact_Icc.prod hF.1).image (by unfold J; fun_prop),?_,?_,?_⟩
  · rintro y ⟨⟨s,x⟩,⟨_,hx⟩,rfl⟩ i j hij
    change x j 3 - s * v 3 < x i 3 - s * v 3
    exact sub_lt_sub_right (hF.2 hx i j hij) _
  · intro y hy
    exact ⟨(0,y),⟨⟨le_rfl,ht⟩,subset_tsupport _ hy⟩,by simp [J]⟩
  · intro s hs y hy
    exact ⟨(s,y + s • (fun _ => v)),⟨hs,subset_tsupport F hy⟩,by simp [J]⟩

theorem orderedMotion_translate (hF : TimeOrdered F) (v : Space) :
    ∃ G : 𝓢(Fin k → Space,ℂ), TimeOrdered G ∧ ⇑G = fun y => F (y + (fun _ => v)) := by
  obtain ⟨K,hK,ho,_,hs⟩ := orderedMotion_window hF v (zero_le_one' ℝ)
  have hsub : tsupport (fun y => F (y + (fun _ => v))) ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    simpa only [one_smul] using hs 1 ⟨zero_le_one,le_rfl⟩
  have hc : HasCompactSupport (fun y => F (y + (fun _ => v))) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hsub
  exact ⟨hc.toSchwartzMap (F.smooth'.comp (contDiff_id.add contDiff_const)),⟨hc,hsub.trans ho⟩,rfl⟩

variable (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) (l : Fin k → Field)
    (h : ∀ φ : 𝓢(Fin k → Space,ℂ), TimeOrdered φ →
      ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C)

include h in
theorem orderedMotion_limit (hF : TimeOrdered F) (v : Space)
    {t : ℝ} (ht : 0 ≤ t) (r : ℕ → ℝ) (hr : ∀ n, r n ∈ Set.Icc 0 t)
    (hz : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + r n • (fun _ => v))) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) atTop (𝓝 0) := by
  let T (n : ℕ) : ℓ¹(ℕ,ℂ) →L[ℂ] ℂ :=
    ∑ x : Fin k → Lattice (N n),
      ((a n:ℂ)^(4*k) * expectation (β n) w (fun U =>
        (List.ofFn fun j => ∑ m, Z n (l j) m • latticeField (x j) U m).prod)) •
        shiftEvaluation F (fun _ => v) r (fun j => position (a n) (x j))
  have he (n : ℕ) (z : ℓ¹(ℕ,ℂ)) : T n z =
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l
        (fun y => shiftEvaluation F (fun _ => v) r y z) := by
    simp only [T,sum_apply,smul_apply,smul_eq_mul,latticeCorrelation]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  obtain ⟨K,hK,ho,h0,hs⟩ := orderedMotion_window hF v ht
  have hb (z : ℓ¹(ℕ,ℂ)) : ∃ C : ℝ, ∀ n, ‖T n z‖ ≤ C := by
    have hsub := shiftEvaluation_tsupport F (fun _ => v) r hK h0 (fun n => hs _ (hr n)) z
    have hc : HasCompactSupport (fun y => shiftEvaluation F (fun _ => v) r y z) :=
      hK.of_isClosed_subset (isClosed_tsupport _) hsub
    simp_rw [he]
    exact h (hc.toSchwartzMap (shiftEvaluation_smooth F (fun _ => v) r z)) ⟨hc,hsub.trans ho⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=T) hb
  refine squeeze_zero_norm (a:=fun n => |r n| * C) ?_ ?_
  · intro n
    by_cases h0 : r n = 0
    · simp [h0]
    have hn := (T n).le_opNorm (lp.single 1 n 1)
    have eq : T n (lp.single 1 n 1) = (r n : ℂ)⁻¹ *
        (latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + r n • (fun _ => v))) -
         latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) := by
      rw [he]
      simp only [shiftEvaluation_single,shiftDifference,latticeCorrelation,smul_eq_mul,
        ← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [eq,lp.norm_single zero_lt_one,norm_one,mul_one,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs] at hn
    exact (inv_mul_le_iff₀ (abs_pos.mpr h0)).mp (hn.trans (hC n))
  · simpa only [abs_zero,zero_mul] using hz.abs.mul_const C

end
end Paper.Reflection
