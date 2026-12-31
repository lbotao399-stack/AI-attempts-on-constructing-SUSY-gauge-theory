import SectorGap.PointGram
import SectorGap.Projection
import Recon.Proof.PointPairingHeat
import Recon.Proof.Damping

/-!
# Cluster the reflected pair at fixed separation

No spectral gap is used here. On the forward cone the zero-energy
cut lies in the translation-fixed subspace. Heat flow recovers the
norm of that cut by bounded convergence for the joint measure.
-/

noncomputable section
local instance (priority := 2000) measureHeatLimit : MeasurableSpace GoT.E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Complex GoT LatticeGap LatticeDag.FieldNodes Recon

namespace SectorGap.Point

variable {T : Theory}

theorem zero_cut (o : Operators T) (u : VacuumUnique T) (v : T.H) :
    T.U.cut 0 v = ⟪(T.Ω : T.H), v⟫_ℂ • (T.Ω : T.H) := by
  have h := BandFrame.cut_mem T.U 0 v
  have b := Proof.LowEnergy Proof.SymbolBound T.H T.U o.relativity.spectrum 0 le_rfl
  let w : T.U.smooth := ⟨T.U.cut 0 v,b.2.1 h⟩
  have a : ∀ μ, T.U.P μ w = 0 := by
    intro μ
    refine Subtype.ext (norm_le_zero_iff.mp ?_)
    simpa using (b.2.2.2 μ w h).2
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp
    (u (T.U.cut 0 v) (BandFrame.invariant_of_gen T.U w a))
  have d := BandFrame.cut_perp T.U 0 v _
    (BandFrame.invariant_low T.U le_rfl o.fields.vacuum_trans)
  rw [inner_sub_right, ← e, inner_smul_right, inner_self_eq_norm_sq_to_K,
    o.fields.vacuum_norm] at d
  have k : ⟪(T.Ω : T.H), v⟫_ℂ = c := by simpa using sub_eq_zero.mp d
  rw [k,e]

/-- Norm convergence of the heat flow to the vacuum weight. -/
theorem heat_limit (o : Operators T) (u : VacuumUnique T) {κ : ℝ → Test} (heat : IsHeat κ)
    (v : T.H) {r : ℕ → ℝ} (p : ∀ t, 0 < r t) (q : Tendsto r atTop atTop) :
    Tendsto (fun t => ‖Band.smear T.U (κ (r t)) v‖^2) atTop
      (𝓝 (‖⟪(T.Ω : T.H),v⟫_ℂ‖^2)) := by
  obtain ⟨K⟩ := Proof.JointSpectrum (Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound))
    Proof.CalculusLaws T.H T.U o.relativity.spectrum
  let c : T.U.BorelCalculus := ⟨K.read,K.μ,K.finite,K.support,K.one,K.add,K.smul,
    K.mul,K.star,K.bound,K.measure,K.square,K.trans⟩
  letI := K.finite v
  let a := ({p : E4 | p 0 ∈ Set.Icc (0 : ℝ) 0}.indicator (1 : E4 → ℂ))
  have ba : BddSymbol a := by
    refine ⟨measurable_one.indicator
      (measurableSet_Icc.preimage (show Measurable fun p : E4 => p 0 by fun_prop)),1,?_⟩
    intro p
    by_cases hp : p 0 = 0 <;> simp [a,Set.indicator,hp]
  have z : ‖⟪(T.Ω : T.H),v⟫_ℂ‖^2 = ∫ x, ‖a x‖^2 ∂K.μ v := by
    rw [← K.square _ ba]
    unfold a
    rw [read_closed_cut K, zero_cut o u, norm_smul, o.fields.vacuum_norm, mul_one]
  let f := fun t => PoincareRep.symbol (κ (r t))
  have b (t : ℕ) : BddSymbol (f t) := CalculusLaws.symbol_bdd _
  have s (t : ℕ) : ‖Band.smear T.U (κ (r t)) v‖^2 = ∫ x, ‖f t x‖^2 ∂K.μ v := by
    rw [CalculusLaws.smear_read c, ← K.square _ (b t)]
  simp_rw [s,z]
  have cone : ∀ᵐ x ∂K.μ v, x ∈ forwardCone := by rw [ae_iff]; exact K.support v
  obtain ⟨β,beta,h⟩ := heat
  have e (t : ℕ) (x : E4) (hx : x ∈ forwardCone) :
      ‖f t x‖ = Real.exp (-(r t * x 0)) := by
    unfold f
    rw [h _ (p t), beta _ hx, one_mul, ← ofReal_neg, ← ofReal_exp,
      norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun t => ((b t).1.norm.pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun t => cone.mono fun x hx => ?_) (cone.mono fun x hx => ?_)
  · rw [e t x hx, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (p t).le hx.1)))
  · simp_rw [e _ x hx]
    rcases hx.1.eq_or_lt with h0 | h0
    · simpa [a,← h0] using
        (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
    · have l := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (q.atTop_mul_const h0))).pow 2
      simpa [Function.comp_def,a,Set.indicator,h0.ne'] using l

end SectorGap.Point

#print axioms SectorGap.Point.zero_cut
#print axioms SectorGap.Point.heat_limit
