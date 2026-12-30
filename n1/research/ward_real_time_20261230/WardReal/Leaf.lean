import WardReal.Dense
import LatticeDag.Energy

/-! # The leaf `WardAtRealTime`

The Euclidean Ward identity of an odd conserved current around one field gives the graded commutator of its smeared charge density with this field at real time,
between any two words. -/

noncomputable section

open scoped SchwartzMap InnerProductSpace
open MeasureTheory Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes

namespace WardReal

theorem vev_ops {T : Theory} (l : Word T.L) : vev T l = ⟪(T.Ω : T.H), (ops T l T.Ω : T.H)⟫_ℂ := rfl

/-- The expectation value is additive in one label. -/
theorem vev_add {T : Theory} (a b : Word T.L) (X Y : T.L) (g : Test) : vev T (a ++ (X + Y, g) :: b) = vev T (a ++ (X, g) :: b) + vev T (a ++ (Y, g) :: b) := by
  simp only [vev_ops, ops_append, ops_cons, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right]

theorem homg_split {T : Theory} (V : T.L) : ∃ X Y : T.L, Homg T X ∧ Homg T Y ∧ V = X + Y := by
  refine ⟨(1 / 2 : ℂ) • (V + T.par V), (1 / 2 : ℂ) • (V - T.par V), .inl ?_, .inr ?_, ?_⟩
  · simp only [Theory.par, map_smul, map_add]
    rw [show T.rot (-1, -1) (T.rot (-1, -1) V) = V from Xi.par_par V, add_comm]
  · simp only [Theory.par, map_smul, map_sub]
    rw [show T.rot (-1, -1) (T.rot (-1, -1) V) = V from Xi.par_par V, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ V, smul_smul]; norm_num

/-- **The leaf `LatticeDag.ChargeWitness.WardAtRealTime`**, with its definition written out. -/
theorem wardAtRealTime : ∀ S G o M, Axioms S G o → ∀ B : Built S G o M, ∀ (J : Fin 4 → M.T.L) (δ : Module.End ℂ M.T.L),
    (∀ μ, M.T.par (J μ) = -J μ) → ∑ μ, M.T.der μ (J μ) = 0 →
    ∀ ω : Word M.T.L → ℂ, Rep (kernelOf G M B.onto) ω → Ward M.T ω J δ →
    ∀ (a b : Word M.T.L), (∀ p ∈ a, HasCompactSupport p.2) → (∀ p ∈ b, HasCompactSupport p.2) →
    ∀ (V : M.T.L) (f h : Test) (ρ τ r : ℝ), InDiamond ρ h → 2 * ρ + τ < r → ChargeProfile τ r f →
      vev M.T (a ++ (J 0, f) :: (V, h) :: b) - vev M.T (a ++ (M.T.par V, h) :: (J 0, f) :: b) = vev M.T (a ++ (δ V, h) :: b) := by
  intro S G o M ax B J δ oJ dJ ω rep w a b ca cb V f h ρ τ r hh hr hf
  have ch : HasCompactSupport h := Energy.compact_of_diamond hh
  obtain ⟨X, Y, hX, hY, rfl⟩ := homg_split V
  have eX := ward_words ax B oJ dJ rep w hX ca cb hh ch hr hf
  have eY := ward_words ax B oJ dJ rep w hY ca cb hh ch hr hf
  have e1 := vev_add (a ++ [(J 0, f)]) b X Y h
  simp only [List.append_assoc, List.singleton_append] at e1
  have ep : M.T.par (X + Y) = M.T.par X + M.T.par Y := map_add (M.T.rot (-1, -1)) X Y
  rw [e1, ep, map_add δ, vev_add, vev_add, ← eX, ← eY]
  ring

end WardReal
