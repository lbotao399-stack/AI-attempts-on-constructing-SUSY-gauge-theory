import WardLib.Reducible
import WardLib.Sl2Highest
import XuGap.TensorBasis

/-!
# The basis of spin tensors of a locally finite polynomial representation of `SL(2,ℂ) × SL(2,ℂ)`

In upstream's `BiSpin m n` the undotted index (degree `m`) turns with the second factor and the dotted one with
the first.
-/

noncomputable section

open Complex Matrix

namespace GoT.WardLib.Reducible

open UnitaryMean XuGap Sl2

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : SL2 × SL2 →* Module.End ℂ V}

/-- An embedded spin tensor. -/
def Equi (ρ : SL2 × SL2 →* Module.End ℂ V) (m n : ℕ) (J : BiSpin m n →ₗ[ℂ] V) : Prop :=
  ∀ (A B : SL2) u d, ρ (A, B) (J (spinPairPower m n u d)) = J (spinPairPower m n (B.1 *ᵥ u) (A.1 *ᵥ d))

theorem column {u : WeylPair} (h : u ≠ 0) : ∃ A : SL2, u = fun j => A.1 j 0 := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => h (by ext i; fin_cases i <;> assumption)
    refine ⟨⟨!![u 0, -(u 1)⁻¹; u 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
    ext i; fin_cases i <;> simp
  · refine ⟨⟨!![u 0, 0; u 1, (u 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
    ext i; fin_cases i <;> simp

/-- A pure power is a multiple of one with a nonzero spinor, compatibly with all linear maps. -/
theorem power_column (m : ℕ) (u : WeylPair) : ∃ (c : ℂ) (A : SL2), ∀ B : M2,
    spinPower m (B *ᵥ u) = c • spinPower m (B *ᵥ fun j => A.1 j 0) := by
  by_cases h : u = 0
  · subst h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, 1, fun B => by ext i; simp [spinPower]⟩
    · refine ⟨0, 1, fun B => ?_⟩
      ext i
      have hi := i.2
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · simp [spinPower, h0, hm.ne']
      · simp [spinPower, h0.ne']
  · obtain ⟨A, e⟩ := column h
    exact ⟨1, A, fun B => by rw [one_smul, ← e]⟩

theorem mul_column (A B : SL2) : (B.1 *ᵥ fun j => A.1 j 0) = fun j => (B * A).1 j 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem pol_left (P : PolRep ρ) : Poly (ρ.comp (MonoidHom.inl SL2 SL2)) := fun v ℓ => by
  obtain ⟨p, hp⟩ := P v ℓ
  replace hp : ∀ g, ℓ (ρ g v) = p.eval (entries g.1 g.2) := hp
  refine ⟨p.bind₁ fun i : Bool × Fin 2 × Fin 2 => if i.1 then .X i.2 else .C ((1 : M2) i.2.1 i.2.2), fun A => ?_⟩
  change ℓ (ρ (A, 1) v) = _
  simp only [hp, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 2; funext i
  rcases i with ⟨_ | _, i, j⟩ <;> simp [entries]

theorem pol_right (P : PolRep ρ) : Poly (ρ.comp (MonoidHom.inr SL2 SL2)) := fun v ℓ => by
  obtain ⟨p, hp⟩ := P v ℓ
  replace hp : ∀ g, ℓ (ρ g v) = p.eval (entries g.1 g.2) := hp
  refine ⟨p.bind₁ fun i : Bool × Fin 2 × Fin 2 => if i.1 then .C ((1 : M2) i.2.1 i.2.2) else .X i.2, fun A => ?_⟩
  change ℓ (ρ (1, A) v) = _
  simp only [hp, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 2; funext i
  rcases i with ⟨_ | _, i, j⟩ <;> simp [entries]

/-- Every nonzero invariant subspace of finite dimension contains a spin tensor. -/
theorem exists_block (P : PolRep ρ) (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W)
    (h0 : W ≠ ⊥) : ∃ (m n : ℕ) (J : BiSpin m n →ₗ[ℂ] V), Equi ρ m n J ∧ Function.Injective J ∧ ∀ x, J x ∈ W := by
  let σ := ρ.comp (MonoidHom.inl SL2 SL2)
  let τ := ρ.comp (MonoidHom.inr SL2 SL2)
  have mul (A B : SL2) (v) : ρ (A, B) v = τ B (σ A v) := by
    change _ = (ρ (1, B) * ρ (A, 1)) v; rw [← map_mul]; simp
  have comm (A B : SL2) (v) : τ B (σ A v) = σ A (τ B v) := by
    rw [← mul]; change _ = (ρ (A, 1) * ρ (1, B)) v; rw [← map_mul]; simp
  have Pσ : Poly σ := pol_left P
  have Pτ : Poly τ := pol_right P
  have Wσ : ∀ A, ∀ v ∈ W, σ A v ∈ W := fun A => hW (A, 1)
  have Wτ : ∀ A, ∀ v ∈ W, τ A v ∈ W := fun A => hW (1, A)
  obtain ⟨m, w, hw, w0, hm⟩ := exists_highest Pτ Wτ h0
  let U : Submodule ℂ V :=
    { carrier := {v | v ∈ W ∧ Hw τ m v}
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun t => by rw [map_add, ha.2.1, hb.2.1],
        fun z => by rw [map_add, ha.2.2, hb.2.2, smul_add]⟩
      zero_mem' := ⟨W.zero_mem, fun t => map_zero _, fun z => by rw [map_zero, smul_zero]⟩
      smul_mem' := fun c a ha => ⟨W.smul_mem c ha.1, fun t => by rw [map_smul, ha.2.1],
        fun z => by rw [map_smul, ha.2.2, smul_comm]⟩ }
  have UW : U ≤ W := fun v hv => hv.1
  haveI : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le UW
  have Uσ : ∀ A, ∀ v ∈ U, σ A v ∈ U := fun A v hv => ⟨Wσ _ _ hv.1, fun t => by rw [comm, hv.2.1],
    fun z => by rw [comm, hv.2.2, map_smul]⟩
  obtain ⟨n, v, hv, v0, hn⟩ := exists_highest Pσ Uσ ((Submodule.ne_bot_iff _).mpr ⟨w, ⟨hw, hm⟩, w0⟩)
  obtain ⟨X, hX, eX⟩ := highest_orbit Pσ Uσ hv hn
  choose Y hY eY using fun j => highest_orbit Pτ Wτ (hX j).1 (hX j).2
  let J : BiSpin m n →ₗ[ℂ] V := ∑ i, ∑ j, (LinearMap.proj (i, j) : BiSpin m n →ₗ[ℂ] ℂ).smulRight (Y j i)
  have J1 (x) : J x = ∑ i, ∑ j, x (i, j) • Y j i := by simp [J, LinearMap.sum_apply]
  have Jp (A B : SL2) : J (spinPairPower m n (fun j => B.1 j 0) fun j => A.1 j 0) = ρ (A, B) v := by
    rw [J1, mul, eX, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, eY, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm]; rfl
  refine ⟨m, n, J, fun A B u d => ?_, ?_, fun x => ?_⟩
  · obtain ⟨c, C, hc⟩ := power_column m u
    obtain ⟨e, E, he⟩ := power_column n d
    have k (A B : M2) : spinPairPower m n (B *ᵥ u) (A *ᵥ d) =
        (c * e) • spinPairPower m n (B *ᵥ fun j => C.1 j 0) (A *ᵥ fun j => E.1 j 0) := by
      funext i
      change spinPower m _ i.1 * spinPower n _ i.2 = (c * e) * (spinPower m _ i.1 * spinPower n _ i.2)
      rw [hc, he]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have k1 := k 1 1
    simp only [Matrix.one_mulVec] at k1
    rw [k, k1, map_smul, map_smul, map_smul, mul_column, mul_column, Jp, Jp, ← Module.End.mul_apply, ← map_mul]
    rfl
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [J1] at hx
    have t1 (j) (z : ℂˣ) (i) := orbit_weight (eY j) z i
    have s1 (j) (z : ℂˣ) (i) : σ (dg z) (Y j i) = ((z ^ ((n : ℤ) - 2 * j.val) : ℂˣ) : ℂ) • Y j i := by
      rw [← sub_eq_zero]
      refine power_zero (Y := fun i => σ (dg z) (Y j i) - ((z ^ ((n : ℤ) - 2 * j.val) : ℂˣ) : ℂ) • Y j i) (fun B => ?_) i
      have a := congrArg (τ B) (orbit_weight eX z j)
      rw [comm, eY, map_smul, eY, map_sum, Finset.smul_sum] at a
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      convert a using 2 with i _ i _
      · rw [map_smul]
      · rw [smul_comm]
    have a := weight_sep (σ := τ) (Z := fun i => ∑ j, x (i, j) • Y j i) (fun z i => by
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, t1, smul_comm]) hx
    funext ⟨i, j⟩
    have b := weight_sep (σ := σ) (Z := fun j => x (i, j) • Y j i) (fun z j => by
      rw [map_smul, s1, smul_comm]) (a i) j
    have Xne : X j ≠ 0 := orbit_ne eX v0 j
    exact (smul_eq_zero.mp b).resolve_right (orbit_ne (eY j) Xne i)
  · rw [J1]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => W.smul_mem _ (hY j i)

theorem exists_basis (D : Ward.UnitaryDense) (P : PolRep ρ) (L : Loc ρ) : ∃ B₀ : TensorBasis V,
    (∀ k, Equi ρ (B₀.L.undotted k) (B₀.L.dotted k) (B₀.inject k)) ∧
    ∀ k, B₀.L.odd k = decide (Odd (B₀.L.undotted k + B₀.L.dotted k)) := by
  classical
  haveI := semisimple D P L
  obtain ⟨s, ind, top, simple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (Alg ρ) V
  have blk (k : s) : ∃ (m n : ℕ) (J : BiSpin m n →ₗ[ℂ] V), Equi ρ m n J ∧ Function.Injective J ∧
      LinearMap.range J = k.1.restrictScalars ℂ := by
    haveI := simple k.1 k.2
    obtain ⟨v, hv, v0⟩ := k.1.ne_bot_iff.mp (isSimpleModule_iff_isAtom.mp (simple k.1 k.2)).1
    obtain ⟨W, f, i, hW⟩ := L v
    haveI : FiniteDimensional ℂ ↥(W ⊓ k.1.restrictScalars ℂ) := Submodule.finiteDimensional_inf_left _ _
    obtain ⟨m, n, J, E, inj, mem⟩ := exists_block P (W ⊓ k.1.restrictScalars ℂ)
      (fun g v hv => ⟨i g v hv.1, k.1.smul_mem (el ρ g) hv.2⟩) ((Submodule.ne_bot_iff _).mpr ⟨v, ⟨hW, hv⟩, v0⟩)
    refine ⟨m, n, J, E, inj, ?_⟩
    have stab : ∀ g, ∀ v ∈ LinearMap.range J, ρ g v ∈ LinearMap.range J := by
      rintro ⟨A, B⟩ _ ⟨x, rfl⟩
      have e : x ∈ Submodule.span ℂ (Set.range fun v : WeylPair × WeylPair => spinPairPower m n v.1 v.2) := by
        rw [spinPair_span]; trivial
      induction e using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨_, (E _ _ _ _).symm⟩
      | zero => simp
      | add _ _ _ _ e f => rw [map_add, map_add]; exact Submodule.add_mem _ e f
      | smul _ _ _ e => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ e
    have le : sub (LinearMap.range J) stab ≤ k.1 := by
      rintro _ ⟨x, rfl⟩; exact (mem x).2
    rcases (isSimpleModule_iff_isAtom.mp (simple k.1 k.2)).le_iff.mp le with h | h
    · exfalso
      let x : BiSpin m n := fun _ => 1
      have : J x ∈ sub (ρ := ρ) (LinearMap.range J) stab := ⟨x, rfl⟩
      rw [h, Submodule.mem_bot, ← map_zero J] at this
      have := congrFun (inj this) (0, 0)
      exact one_ne_zero this
    · ext v
      change v ∈ sub (ρ := ρ) (LinearMap.range J) stab ↔ v ∈ k.1
      rw [h]
  choose m n J E inj ran using blk
  let A (k : s) : Submodule ℂ V := k.1.restrictScalars ℂ
  have int : DirectSum.IsInternal A := by
    have : DirectSum.IsInternal fun k : s => k.1 :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ((sSupIndep_iff _).mp ind) (by rw [← sSup_eq_iSup', top])
    exact this
  let e (k : s) : BiSpin (m k) (n k) ≃ₗ[ℂ] A k := (LinearEquiv.ofInjective (J k) (inj k)).trans (LinearEquiv.ofEq _ _ (ran k))
  let B₀ : TensorBasis V := ⟨⟨s, m, n, fun k => decide (Odd (m k + n k))⟩, int.collectedBasis fun k => (Pi.basisFun ℂ _).map (e k)⟩
  have hJ (k : s) : B₀.inject k = J k := by
    apply (Pi.basisFun ℂ (Fin (m k + 1) × Fin (n k + 1))).ext
    intro i
    refine (B₀.inject_unit k i).trans ?_
    change int.collectedBasis _ _ = _
    rw [DirectSum.IsInternal.collectedBasis_coe]; rfl
  refine ⟨B₀, fun k => ?_, fun k => rfl⟩
  rw [hJ]; exact E k

end GoT.WardLib.Reducible
