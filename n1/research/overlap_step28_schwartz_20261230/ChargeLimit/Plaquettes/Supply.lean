import ChargeLimit.Plaquettes.Subsequence

/-! The log-volume regime and index hypotheses can be met for arbitrary prescribed couplings and spacings. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Contact (weight distributionAt Protected)
open Bulk (count)
open scoped SchwartzMap
variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {a β : ι → ℝ} {z : ι → ℂ}
  {R : ℝ} {c : SU2 → ℝ} {i j : Fin 4} {L : Ordered.Regulators}

theorem supply {a β : ℕ → ℝ} (ha : ∀ r, 0 < a r) (h₀ : Tendsto a atTop (𝓝 0))
    (hb : Tendsto β atTop atTop) :
    ∃ (c : SU2 → ℝ) (n : ℕ → ℕ+), Path atTop n a β c 1 ∧
      (∀ r, Finite.IndexWindow (n r) c) ∧
      ∀ r, 0 < Minor.fermionic (n r) (β r) c := by
  let t (r : ℕ) := (r:ℝ) + max 0 (Real.log (β r)) * a r
  have ht (r : ℕ) : (r:ℝ) ≤ t r :=
    le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (ha _).le)
  have he := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨L,ha',hb',_,hs,hp,_,hv,_⟩ := Finite.protected_sequence ha h₀ hb (Z:=fun _ => 1)
    (fun _ => Contact.id_graded) (fun r => (Nat.cast_nonneg r).trans (ht r)) he
  subst a β
  refine ⟨L.c,L.N,⟨⟨⟨Eventually.of_forall hs.positive,hs.spacing,hs.period⟩,hs.cutoff,
    Eventually.of_forall hp⟩,hs.coupling,zero_le_one,Eventually.of_forall ?_⟩,hp,
    fun r => (Minor.comparison _ _ hs.cutoff).1⟩
  intro r
  have hl : Real.log (L.β r) < (L.N r : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (ha r).le
    refine lt_of_le_of_lt ?_ (hv r)
    refine (mul_le_mul_of_nonneg_right (le_max_right 0 _) (ha r).le).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  rw [one_mul,count,Nat.cast_pow]
  have h₁ : 1 ≤ (L.N r : ℝ) := by exact_mod_cast (L.N r).pos
  exact hl.le.trans (le_self_pow₀ h₁ (by decide))

end ChargeLimit.Plaquettes
