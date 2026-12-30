import Recon.Stmt.Closed
import WardLib.UnitaryMean
import WardProof.UnitaryDense
import Recon.Proof.VariationSmall

/-! `AverageSmall` with its exact text: the average for labels alone. The first part is `NeutralExp.Avg` and `scalarPart` with weaker premises. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology GoT GoT.Theory GoT.WardLib GoT.WardLib.UnitaryMean LatticeGap LatticeDag.Ring

namespace Recon.Closed.Lab

structure Base (T : Theory) : Prop extends LabelSpaces T, LabelRotations T

variable {T : Theory}

theorem coords (h : Base T) (n : ℕ) : ∃ (d : ℕ) (b : Fin d → T.L) (c : Fin d → T.L →ₗ[ℂ] ℂ), (∀ i, b i ∈ T.dim n) ∧
    ∀ V ∈ T.dim n, V = ∑ i, c i V • b i := by
  haveI := h.dim_finite n
  let b := Module.finBasis ℂ (T.dim n)
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  refine ⟨_, fun i => (b i : T.L), c, fun i => (b i).2, fun V hV => ?_⟩
  have hc' (i) : c i V = b.repr ⟨V, hV⟩ i := by
    rw [← Basis.coord_apply, ← hc i]; rfl
  have k := congrArg (fun x : T.dim n => (x : T.L)) (b.sum_repr ⟨V, hV⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at k
  simp only [hc']; exact k.symm

theorem average (h : Base T) (F : T.L → SL2 × SL2 → T.L) (add : ∀ V W g, F (V + W) g = F V g + F W g)
    (smul : ∀ (c : ℂ) V g, F (c • V) g = c • F V g) (mem : ∀ V, ∃ n, ∀ g, F V g ∈ T.dim n)
    (pol : ∀ V (ℓ : T.L →ₗ[ℂ] ℂ), Pol fun g => ℓ (F V g)) :
    ∃ p : Module.End ℂ T.L, (∀ V (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (p V) = m fun g => ℓ (F V g)) ∧
      ∀ V n, (∀ g, F V g ∈ T.dim n) → p V ∈ T.dim n := by
  have ex (V n) (hV : ∀ g, F V g ∈ T.dim n) : ∃ W ∈ T.dim n, ∀ ℓ : T.L →ₗ[ℂ] ℂ, ℓ W = m fun g => ℓ (F V g) := by
    obtain ⟨d, b, c, hb, hc⟩ := coords h n
    refine ⟨∑ i, m (fun g => c i (F V g)) • b i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i), fun ℓ => ?_⟩
    have e (g) : ℓ (F V g) = ∑ i, c i (F V g) * ℓ (b i) := by
      conv_lhs => rw [hc _ (hV g)]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp only [e, m_sum _ fun i => pol V (c i), map_sum, map_smul, smul_eq_mul]
  choose p hp using fun V => (mem V).elim fun n hn => (ex V n hn).imp fun W hW => hW.2
  have uni {V W} (e : ∀ ℓ : T.L →ₗ[ℂ] ℂ, ℓ W = m fun g => ℓ (F V g)) : p V = W :=
    dual_ext fun ℓ => (hp V ℓ).trans (e ℓ).symm
  refine ⟨{ toFun := p, map_add' := fun V W => uni fun ℓ => ?_, map_smul' := fun c V => uni fun ℓ => ?_ }, hp, fun V n hV => ?_⟩
  · simp only [add, map_add, m_add (pol V ℓ) (pol W ℓ), hp]
  · simp only [smul, map_smul, smul_eq_mul, m_mul, hp, RingHom.id_apply]
  · obtain ⟨W, hW, e⟩ := ex V n hV
    change p V ∈ T.dim n
    rw [uni e]; exact hW

theorem rot_pol (h : Base T) (V) (ℓ : T.L →ₗ[ℂ] ℂ) : Pol fun g => ℓ (T.rot g V) := by
  obtain ⟨p, hp⟩ := h.rot_poly V ℓ
  exact ⟨p, fun g => hp g.1 g.2⟩

/-- The projection to the invariant labels. -/
theorem scalarPart (h : Base T) : ∃ p : Module.End ℂ T.L,
    (∀ V (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (p V) = UnitaryMean.m fun g => ℓ (T.rot g V)) ∧
    (∀ g V, p (T.rot g V) = p V) ∧ (∀ g V, T.rot g (p V) = p V) ∧
    (∀ V, (∀ g, T.rot g V = V) → p V = V) ∧ ∀ n, ∀ V ∈ T.dim n, p V ∈ T.dim n := by
  obtain ⟨p, hp, pd⟩ := average h (fun V g => T.rot g V) (fun V W g => map_add _ _ _) (fun c V g => map_smul _ _ _)
      (fun V => (h.dim_top V).imp fun n hn g => h.rot_dim _ _ _ hn) (rot_pol h)
  have D := WardProof.UnitaryDense
  refine ⟨p, hp, fun g V => dual_ext fun ℓ => ?_, fun g V => dual_ext fun ℓ => ?_, fun V hV => dual_ext fun ℓ => ?_,
      fun n V hV => pd V n fun g => h.rot_dim _ _ _ hV⟩
  · refine UnitaryMean.dense D (f' := fun _ => ℓ (p V)) (rot_pol h V (ℓ ∘ₗ p)) (UnitaryMean.Pol.const _) (fun g a b => ?_) g
    change ℓ (p (T.rot g V)) = ℓ (p V)
    rw [hp, hp]
    simp only [← UnitaryMean.rot_mul]
    exact UnitaryMean.m_right (fun x => ℓ (T.rot x V)) g a b
  · refine UnitaryMean.dense D (f' := fun _ => ℓ (p V)) (rot_pol h (p V) ℓ) (UnitaryMean.Pol.const _) (fun g a b => ?_) g
    change (ℓ ∘ₗ T.rot g) (p V) = ℓ (p V)
    rw [hp, hp]
    simp only [LinearMap.comp_apply, ← UnitaryMean.rot_mul]
    exact UnitaryMean.m_left (fun x => ℓ (T.rot x V)) g a b
  · rw [hp]; simp only [hV, UnitaryMean.m_const]

end Recon.Closed.Lab

theorem Recon.Closed.averageSmall : Recon.Closed.AverageSmall := by
  intro T sp ro _ ru n D A δ r _ inv df sm
  obtain ⟨p, hp, h1, -, h2, -⟩ := Recon.Closed.Lab.scalarPart (T := T) { sp, ro with }
  exact Recon.Closed.averageSmall_of ru hp h1 h2 D A δ r inv df sm

#print axioms Recon.Closed.averageSmall
