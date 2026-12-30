import SectorCharge.Family

/-! # The relations of the charges on countably many words, in almost every sector

`Rules F G S`: the adjoint, the algebra and the Lorentz covariance of the charges, for the words of the family `G` and countably many Lorentz maps `S`.
`rules_ae`: they hold in almost every sector. The adjoint relation is integrated over each set `E` of sectors; there it is the adjoint relation of the mixture
between a word and the image of a word under `R E`. The projection `R E` commutes with the charges on words, because the charges kill the invariant vector `R E Ω`. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace SectorCharge

variable {T : Theory}

/-- The relations on words. -/
structure Rules (F : Sector T) (G : Family T) (S : Set SL2) : Prop where
  star : ∀ α, ∀ X ∈ G.A, ∀ Y ∈ G.A, ⟪(vec F Y : F.H), (vec F (db α X) : F.H)⟫_ℂ = -⟪(vec F (dc α Y) : F.H), (vec F X : F.H)⟫_ℂ
  anti : ∀ α β, ∀ X ∈ G.A, vec F (dc α (dc β X) + dc β (dc α X)) = 0
  mixed : ∀ α β, ∀ X ∈ G.A, vec F (dc α (db β X) + db β (dc α X) + (T.a : ℂ) • ∑ μ, pauli μ α β • dp μ X) = 0
  lor : ∀ A ∈ S, ∀ α, ∀ X ∈ G.A, vec F (turnC T A (dc α X) - ∑ β, (A⁻¹).1 α β • dc β (turnC T A X)) = 0

section mix
variable (o : Operators T)
include o

theorem dc_at {u : T.U.smooth} {α} (h : T.Q α u = 0) (X : Combo T) : vecAt (whole T) u (dc α X) = T.Q α (vecAt (whole T) u X) :=
  der_at (F := whole T) (q := T.Q α) h (fun V f => sub_eq_iff_eq_add.mp (o.charges.variation α V f).1) X

theorem db_at {u : T.U.smooth} {α} (h : T.Qb α u = 0) (X : Combo T) : vecAt (whole T) u (db α X) = T.Qb α (vecAt (whole T) u X) :=
  der_at (F := whole T) (q := T.Qb α) h (fun V f => sub_eq_iff_eq_add.mp (o.charges.variation α V f).2) X

theorem dc_vec (α) (X : Combo T) : vec (whole T) (dc α X) = T.Q α (vec (whole T) X) := dc_at o (o.charges.charge_vacuum α).1 X
theorem db_vec (α) (X : Combo T) : vec (whole T) (db α X) = T.Qb α (vec (whole T) X) := db_at o (o.charges.charge_vacuum α).2 X

end mix

/-- `R E` on words. -/
theorem res_vec (C : Central T) {E : Set C.Λ} (hE : MeasurableSet E) (X : Combo T) :
    C.R E (vec (whole T) X : T.H) = vecAt (whole T) (C.res hE T.Ω) X := by
  rw [vec, vecAt, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Submodule.coe_sum, Submodule.coe_sum,
    map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Submodule.coe_smul, Submodule.coe_smul, map_smul]
  exact congrArg _ (res_prod C hE l T.Ω)

/-- A word on the left goes to the right as its adjoint. -/
theorem adj_left {F : Sector T} (hF : Fields F.theory) (l : List (T.L × Test)) (w : F.U.smooth) : ⟪(word F l : F.H), (w : F.H)⟫_ℂ =
    ⟪(F.Ω : F.H), (((adj T l).map fun p => F.field p.1 p.2).prod w : F.H)⟫_ℂ := by
  induction l generalizing w with
  | nil => simp [LatticeDag.Sectors.word, adj]
  | cons p l ih =>
    have := adjoint_left hF p.1 p.2 (Deriv.cj p.2) (fun x => rfl) (word F l) w
    have e : word F (p :: l) = F.field p.1 p.2 (word F l) := by simp [LatticeDag.Sectors.word]
    rw [e]
    refine this.trans ((ih _).trans ?_)
    simp [adj]

/-- The sectors as a decomposition. -/
@[reducible] def dec (C : Central T) (F : C.Λ → Sector T) : Decomposition T := { Λ := C.Λ, μ := C.μ, prob := C.prob, F := F }

theorem averages {C : Central T} {F : C.Λ → Sector T} (h : Fibres C F) : Averages (dec C F) := fun l hl => by
  obtain ⟨i, e⟩ := h.value l hl
  have := e Set.univ MeasurableSet.univ
  rw [setIntegral_univ, C.univ] at this
  exact ⟨i, this⟩

/-- Scalar products of words over a set of sectors. -/
theorem inner_part (hT : Fields T) {C : Central T} {F : C.Λ → Sector T} (hF : Fibres C F) {E : Set C.Λ} (hE : MeasurableSet E) {X Y : Combo T}
    (hX : X ∈ cpt T) (hY : Y ∈ cpt T) : ∫ a in E, ⟪(vec (F a) Y : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ ∂C.μ =
      ⟪(vec (whole T) Y : T.H), C.R E (vec (whole T) X : T.H)⟫_ℂ := by
  have c {l l'} (hl : l ∈ X.support) (hl' : l' ∈ Y.support) : ∀ q ∈ adj T l' ++ l, HasCompactSupport q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    exacts [adj_cpt (fun p hp => hY hl' p hp) q h, hX hl q h]
  have e : ∀ᵐ a ∂C.μ, ⟪(vec (F a) Y : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ =
      ∑ l ∈ X.support, ∑ l' ∈ Y.support, (conj (Y l') * X l) * vev (F a).theory (adj T l' ++ l) := by
    filter_upwards [hF.fields] with a ha
    rw [inner_vec]
    simp only [inner_word (F a) ha]
  have i : ∀ l ∈ X.support, ∀ l' ∈ Y.support, Integrable (fun a =>
      (conj (Y l') * X l) * vev (F a).theory (adj T l' ++ l)) (C.μ.restrict E) := fun l hl l' hl' =>
    ((hF.value _ (c hl hl')).1.const_mul _).integrableOn
  rw [integral_congr_ae (ae_restrict_of_ae e), integral_finset_sum _ fun l hl => integrable_finset_sum _ fun l' hl' => i l hl l' hl']
  have r : ⟪(vec (whole T) Y : T.H), C.R E (vec (whole T) X : T.H)⟫_ℂ =
      ∑ l ∈ X.support, ∑ l' ∈ Y.support, (conj (Y l') * X l) * ⟪(word (whole T) l' : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ := by
    simp only [vec, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      inner_sum, sum_inner, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    ring
  rw [r]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_finset_sum _ (i l hl)]
  refine Finset.sum_congr rfl fun l' hl' => ?_
  rw [integral_const_mul, (hF.value _ (c hl hl')).2 E hE]
  congr 1
  have a1 := res_prod C hE (adj T l' ++ l) T.Ω
  have a2 := res_prod C hE l T.Ω
  have a3 := adj_left (F := whole T) hT l' ((l.map fun p => T.field p.1 p.2).prod (C.res hE T.Ω))
  rw [List.map_append, List.prod_append, Module.End.mul_apply] at a1
  change ⟪(T.Ω : T.H), C.R E (((adj T l' ++ l).map fun p => T.field p.1 p.2).prod T.Ω : T.U.smooth)⟫_ℂ =
    ⟪(word (whole T) l' : T.H), C.R E ((l.map fun p => T.field p.1 p.2).prod T.Ω : T.U.smooth)⟫_ℂ
  rw [a2, List.map_append, List.prod_append, Module.End.mul_apply]
  rw [Module.End.mul_apply] at a1
  exact (congrArg _ a1).trans a3.symm

theorem rules_ae (o : Operators T) (kill : ∀ v : T.U.smooth, (∀ x, T.U.trans x v = v) → ∀ α, T.Q α v = 0 ∧ T.Qb α v = 0)
    {C : Central T} {F : C.Λ → Sector T} (hF : Fibres C F) (G : Family T) {S : Set SL2} (cS : S.Countable) : ∀ᵐ a ∂C.μ, Rules (F a) G S := by
  have := G.countable.to_subtype
  have := cS.to_subtype
  have hT := o.fields
  have av := averages hF
  have cX (X : G.A) := G.cpt X.2
  have h1 : ∀ᵐ a ∂C.μ, ∀ (α : Fin 2) (X Y : G.A),
      ⟪(vec (F a) Y : (F a).H), (vec (F a) (db α X) : (F a).H)⟫_ℂ = -⟪(vec (F a) (dc α Y) : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ := by
    simp only [ae_all_iff]
    intro α X Y
    have i1 := (average (D := dec C F) hT av hF.fields (db_mem α (cX X)) (cX Y)).1
    have i2 := (average (D := dec C F) hT av hF.fields (cX X) (dc_mem α (cX Y))).1.neg
    refine i1.ae_eq_of_forall_setIntegral_eq _ _ i2 fun E hE _ => ?_
    have fx : ∀ x, T.U.trans x (C.res hE T.Ω) = C.res hE T.Ω := fun x => by
      change T.U.trans x (C.R E T.Ω) = C.R E T.Ω
      rw [← C.trans E hE, hT.vacuum_trans]
    have r := inner_part hT hF hE (cX X) (dc_mem α (cX Y))
    refine (inner_part hT hF hE (db_mem α (cX X)) (cX Y)).trans ?_
    refine Eq.trans ?_ (integral_neg _).symm
    rw [r, res_vec C hE, res_vec C hE, db_at o (kill _ fx α).2, dc_vec o]
    exact o.charges.charge_star α _ _
  have h2 : ∀ᵐ a ∂C.μ, ∀ (α β : Fin 2) (X : G.A), vec (F a) (dc α (dc β X.1) + dc β (dc α X.1)) = 0 := by
    simp only [ae_all_iff]
    intro α β X
    refine vanish (D := dec C F) hT av hF.fields (add_mem (dc_mem α (dc_mem β (cX X))) (dc_mem β (dc_mem α (cX X)))) ?_
    rw [map_add, dc_vec o, dc_vec o, dc_vec o, dc_vec o]
    exact LinearMap.congr_fun (o.charges.charge_anti α β) _
  have h3 : ∀ᵐ a ∂C.μ, ∀ (α β : Fin 2) (X : G.A),
      vec (F a) (dc α (db β X.1) + db β (dc α X.1) + (T.a : ℂ) • ∑ μ, pauli μ α β • dp μ X.1) = 0 := by
    simp only [ae_all_iff]
    intro α β X
    refine vanish (D := dec C F) hT av hF.fields (add_mem (add_mem (dc_mem α (db_mem β (cX X))) (db_mem β (dc_mem α (cX X))))
      (Submodule.smul_mem _ _ (sum_mem fun μ _ => Submodule.smul_mem _ _ (dp_mem μ (cX X))))) ?_
    rw [map_add, map_add, dc_vec o, db_vec o, db_vec o, dc_vec o, map_smul, map_sum]
    have := LinearMap.congr_fun (o.charges.charge_mixed α β) (vec (whole T) X.1)
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply] at this
    rw [this, LinearMap.smul_apply, LinearMap.sum_apply, neg_smul]
    simp only [map_smul, dp_vec (F := whole T) hT, LinearMap.smul_apply]
    exact neg_add_cancel _
  have h4 : ∀ᵐ a ∂C.μ, ∀ (A : S) (α : Fin 2) (X : G.A),
      vec (F a) (turnC T A.1 (dc α X.1) - ∑ β, (A.1⁻¹).1 α β • dc β (turnC T A.1 X.1)) = 0 := by
    simp only [ae_all_iff]
    intro A α X
    refine vanish (D := dec C F) hT av hF.fields (sub_mem (turnC_mem _ (dc_mem α (cX X)))
      (sum_mem fun β _ => Submodule.smul_mem _ _ (dc_mem β (turnC_mem _ (cX X))))) ?_
    rw [map_sub, map_sum, turnC_vec (F := whole T) o.relativity, dc_vec o, sub_eq_zero]
    refine Subtype.ext ((o.charges.charge_lor A.1 α (vec (whole T) X.1)).trans ?_)
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, dc_vec o, turnC_vec (F := whole T) o.relativity]
    rfl
  filter_upwards [h1, h2, h3, h4] with a a1 a2 a3 a4
  exact ⟨fun α X hX Y hY => a1 α ⟨X, hX⟩ ⟨Y, hY⟩, fun α β X hX => a2 α β ⟨X, hX⟩, fun α β X hX => a3 α β ⟨X, hX⟩,
    fun A hA α X hX => a4 ⟨A, hA⟩ α ⟨X, hX⟩⟩

end SectorCharge
