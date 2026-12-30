import LatticeDag.Split.Charges.Running
import LatticeDag.SameLimit

/-!
# The variation of an even field under dilations: parity and dimension

`stressEven`: the stress tensor is even. `evenDim`: an even label of dimension at most `7/2` has dimension at most three.
-/

noncomputable section

open Complex Matrix GoT GoT.Theory LatticeGap

namespace LatticeDag.Flow.Stress

variable {T : Theory}

theorem par_bi (X : Fin 4 → T.L) (b b') : T.par (T.bi X b b') = ∑ μ, tm μ b b' • T.par (X μ) := by
  simp only [Theory.bi, map_sum, map_smul]

/-- Derivatives keep the parity. -/
theorem par_der (a0 : (T.a : ℂ) ≠ 0) (la : Charges.LabelAlgebraT T) (sp : Charges.ChargeSpinT T) (μ : Fin 4) (V : T.L) :
    T.par (T.der μ V) = T.der μ (T.par V) := by
  refine WardLabels.comp_eq (X := fun μ => T.par (T.der μ V)) (Y := fun μ => T.der μ (T.par V)) (fun α α' => ?_) μ
  have l : ∀ W, T.dd α α' W = ∑ μ, tm μ α α' • T.der μ W := fun W => by
    simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply]
  have e : T.par (T.dd α α' V) = T.dd α α' (T.par V) := by
    refine smul_right_injective _ a0 ?_
    change (T.a : ℂ) • T.par (T.dd α α' V) = (T.a : ℂ) • T.dd α α' (T.par V)
    rw [← map_smul, ← la.mixed, ← la.mixed, map_add]
    simp only [Charges.par_δ sp, Charges.par_δb sp, map_neg, neg_neg]
  rw [l, l, map_sum] at e
  simpa only [map_smul] using e

theorem par_R (ch : Charges.ChiralLabelsT T) (μ : Fin 4) : T.par (T.R μ) = T.R μ := by
  refine WardLabels.comp_eq (X := fun μ => T.par (T.R μ)) (Y := T.R) (fun α β => ?_) μ
  have := ch.R_vector (-1) (-1) α β
  rw [GoT.inv_neg_one] at this
  rw [← par_bi]
  change T.rot (-1, -1) (T.bi T.R α β) = T.bi T.R α β
  rw [this]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two]

theorem par_J (sp : Charges.ChargeSpinT T) (ch : Charges.ChiralLabelsT T) (cv : Charges.CurrentVariationsT T) (μ : Fin 4) (α : Fin 2) :
    T.par (T.J μ α) = -T.J μ α := by
  refine WardLabels.comp_eq (X := fun μ => T.par (T.J μ α)) (Y := fun μ => -T.J μ α) (fun β β' => ?_) μ
  have b : T.par (T.bi T.R β β') = T.bi T.R β β' := by rw [par_bi]; simp only [par_R ch]; rfl
  have f : T.par T.φb = T.φb := (ch.φ_scalar (-1, -1)).2
  have e : T.bi (fun μ => T.J μ α) β β' = T.δ α (T.bi T.R β β') + (4 * T.r / 3 * eps α β) • T.lamb β' := by rw [cv.δR]; abel
  have : T.par (T.bi (fun μ => T.J μ α) β β') = -T.bi (fun μ => T.J μ α) β β' := by
    rw [e, map_add, map_smul, Charges.par_δ sp, b, Theory.lamb, Charges.par_δb sp, f, smul_neg, neg_add]
  rw [par_bi] at this
  rw [this]
  simp only [Theory.bi, smul_neg, Finset.sum_neg_distrib]

end LatticeDag.Flow.Stress

namespace LatticeDag.Flow.Weight

theorem weight_parity (l : List Factor) : (wordWeight l + l.countP Exchange.isGluino) % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have c : wordWeight (p :: l) = p.1.weight + wordWeight l := by simp [wordWeight]
    rw [c, List.countP_cons]
    obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p <;> simp only [Letter.weight, Exchange.isGluino] <;> simp <;> omega

/-- The even part of a polynomial of weight at most `7` has weight at most `6`. -/
theorem even_part {P : Raw} (h : P ∈ rawDim 7) : P + Symmetry.par P ∈ rawDim 6 := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero, add_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add, add_add_add_comm]; exact add_mem h h'
  | smul c x _ h => rw [map_smul, ← smul_add]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l, h0, hw, rfl⟩ := hx
    rw [Symmetry.par_word]
    have p := weight_parity l
    rcases Nat.even_or_odd (l.countP Exchange.isGluino) with e | e
    · have m : word l ∈ rawDim 6 := Submodule.subset_span ⟨l, h0, by obtain ⟨k, hk⟩ := e; omega, rfl⟩
      exact add_mem m (Submodule.smul_mem _ _ m)
    · rw [e.neg_one_pow, neg_one_smul, add_neg_cancel]; exact zero_mem _

end LatticeDag.Flow.Weight

namespace LatticeDag.Flow

/-- `Θ` is even: by `δ̄ J` it is a sum of `δ̄ J` and derivatives of `R`. A charge changes the parity, a derivative is the anticommutator of two charges, `R` is even, and `J` and `r λ̄` are sums of
the `δ R`. -/
theorem stressEven (T : Theory) (a0 : (T.a : ℂ) ≠ 0) (la : Charges.LabelAlgebraT T) (sp : Charges.ChargeSpinT T) (ch : Charges.ChiralLabelsT T) (cv : Charges.CurrentVariationsT T) :
    ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν := by
  intro μ ν
  have d (ρ σ) : T.par (T.der ρ (T.R σ)) = T.der ρ (T.R σ) := by rw [Stress.par_der a0 la sp, Stress.par_R ch]
  have c1 : T.par (T.C1 μ ν) = T.C1 μ ν := by
    unfold Theory.C1 Theory.divR
    split_ifs <;> simp only [map_sub, map_sum, map_zero, d]
  have c3 : T.par (T.C3 μ ν) = T.C3 μ ν := by simp only [Theory.C3, map_sum, map_smul, d]
  have x := WardLabels.comp_eq (X := fun ν => T.par (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν))
    (Y := fun ν => T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν) (fun α α' => by
      refine smul_right_injective _ a0 ?_
      have e : T.par (T.δb α' (T.J μ α)) = T.δb α' (T.J μ α) := by rw [Charges.par_δb sp, Stress.par_J sp ch cv, map_neg, neg_neg]
      rw [cv.δbJ, map_smul, map_sum] at e
      simpa only [map_smul] using e) ν
  simp only [map_add, map_smul, c1, c3] at x
  exact add_right_cancel (add_right_cancel x)

/-- An even label of dimension at most `7/2` has dimension at most three: a word with an even number of gluinos has integer dimension. -/
theorem evenDim : ∀ V ∈ Label.dim 7, Symmetry.lpar V = V → V ∈ Label.dim 6 := by
  rintro V ⟨P, hP, e⟩ hV
  have q := Symmetry.lpar_mk V P e.symm
  rw [hV] at q
  refine ⟨(1 / 2 : ℂ) • (P + Symmetry.par P), Submodule.smul_mem _ _ ⟨Weight.even_part hP.1, (add_mem hP (Symmetry.par_dim hP)).2⟩, ?_⟩
  rw [map_smul, map_add, ← q, e]
  change (1 / 2 : ℂ) • (V.1 + V.1) = V.1
  rw [← two_smul ℂ, smul_smul]; norm_num

end LatticeDag.Flow
