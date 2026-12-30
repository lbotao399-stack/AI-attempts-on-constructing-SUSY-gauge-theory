import PhysicalSector.SourceMoment
import PhysicalSector.SmearedMoment

/-! For each accuracy a single scalar inequality on cofinal cutoffs at
cofinal periods suffices. Take the trace before testing the sign. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes Module
open scoped Topology
namespace PhysicalSector

variable {tr : Trajectory} {R : Renormalization tr} {S : Schwinger} {P : Points}
    {o : Ops} {n d : ℕ}

def SourceRank (R : Renormalization tr) (o : Ops) : Prop :=
  ∀ n, ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
    finrank ℂ (Label.dim n) ≤ d + finrank ℂ ↥(freeNull ⊓ Label.dim n) ∧ A.det ≠ 0 ∧
    ∀ ε > (0 : ℝ), ∃ (V : Fin d → Label.dim n) (W : Fin d → Label)
      (f : Fin d → Fin 2 → Test), (∀ i, Later (f i)) ∧
      ∃ᶠ r in atTop, ∃ᶠ N in atTop, (∑ p : Fin d × Fin d,
        source_error R o (W p.1) (V p.2) (f p.1) (A p.1 p.2) r N) < ε

theorem sum_source (a : LimitIs R S) (h : PointClauses S P o) (rf : ReflectionClauses S P o)
    (der : DerivativeClause P o) (V : Fin d → Label.dim n) (W : Fin d → Label)
    {f : Fin d → Fin 2 → Test} (hf : ∀ i, Later (f i)) (A : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun m : ℕ × ℕ => ∑ p : Fin d × Fin d,
      source_error R o (W p.1) (V p.2) (f p.1) (A p.1 p.2) m.1 m.2)
      (atTop.curry atTop) (𝓝 (∑ p : Fin d × Fin d,
        mixed_error S o (W p.1) (V p.2) (f p.1) (A p.1 p.2))) :=
  tendsto_finset_sum _ fun p _ => source_limit a h rf der (hf p.1) _ _ _

theorem SmearedRank.source (test : SmearedRank S o) (a : LimitIs R S)
    (h : PointClauses S P o) (rf : ReflectionClauses S P o) (der : DerivativeClause P o) :
    SourceRank R o := by
  intro n
  obtain ⟨d, A, size, det, ex⟩ := test n
  refine ⟨d, A, size, det, fun ε he => ?_⟩
  let k := Fintype.card (Fin d × Fin d)
  let δ := ε / ((k : ℝ) + 1)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨V, W, f, hf, small⟩ := ex δ pos
  refine ⟨V, W, f, hf, ?_⟩
  have e := sum_source a h rf der V W hf A
  have total : (∑ p : Fin d × Fin d,
      mixed_error S o (W p.1) (V p.2) (f p.1) (A p.1 p.2)) < ε := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => δ) (fun p _ =>
      (show mixed_error S o (W p.1) (V p.2) (f p.1) (A p.1 p.2) < δ from small _ _).le)) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change k * δ < ε
    have k1 : ((k : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    nlinarith
  have ev := eventually_curry_iff.mp (e.eventually (gt_mem_nhds total))
  exact (ev.mono fun _ hi => hi.frequently).frequently

variable {M : Mixture} {D : Decomposition M.T}
    {G : D.Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ}

theorem SourceRank.smeared (test : SourceRank R o) (a : LimitIs R S)
    (h : PointClauses S P o) (rf : ReflectionClauses S P o) (der : DerivativeClause P o)
    (b : Built S P o M) (hd : Decomposes D)
    (hc : ∀ᵐ l ∂D.μ, ∀ k (V : Fin k → Label), Continues (D.F l).theory (fun j => M.read (V j)) (G l k V))
    (avg : Averages S (before_rank M D G)) : SmearedRank S o := by
  intro n
  obtain ⟨d, A, size, det, ex⟩ := test n
  refine ⟨d, A, size, det, fun ε he => ?_⟩
  obtain ⟨V, W, f, hf, bound⟩ := ex (ε / 2) (half_pos he)
  refine ⟨V, W, f, hf, fun i j => ?_⟩
  let t (p : Fin d × Fin d) := mixed_error S o (W p.1) (V p.2) (f p.1) (A p.1 p.2)
  have nonneg (p) : 0 ≤ t p :=
    (integral_nonneg (fun _ => sq_nonneg _)).trans
      (smeared_variance b hd hc avg ![W p.1, o.der 0 (V p.2)] (hf p.1) (A p.1 p.2)).2
  have total : (∑ p, t p) ≤ ε / 2 := by
    apply le_of_tendsto_of_frequently (sum_source a h rf der V W hf A)
    rw [frequently_curry_iff]
    exact bound.mono fun _ hr => hr.mono fun _ hN => hN.le
  exact (Finset.single_le_sum (f := t) (fun p _ => nonneg p) (Finset.mem_univ (i,j))).trans_lt
    (total.trans_lt (half_lt_self he))

#print axioms PhysicalSector.SourceRank
#print axioms PhysicalSector.sum_source
#print axioms PhysicalSector.SmearedRank.source
#print axioms PhysicalSector.SourceRank.smeared
end PhysicalSector
