import SectorGap.Scalar

/-!
# A second zero-energy vector before vacuum selection

The full mixture cannot satisfy the gap inequality on the complement
of its single cyclic vacuum. Only the mixture hypotheses are used here.
No disintegration, sector short distances or continuum gap theorem.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter GoT LatticeGap

namespace SectorGap

/-- The scalar with constant one-point function in the mixture must have
zero value. The label is chosen once, before either lattice limit. -/
theorem no_mixture_condensate (P : Programme) (s : Selection P.R) (tie : P.Tie) :
    ¬ Condensate (P.limit s).T := by
  rintro ⟨z, nz, val⟩
  obtain ⟨V, map⟩ := tie.onto s (P.limit s).T.φ
  obtain ⟨g, hg⟩ := exists_shrinks 0
  have hc := LatticeGap.Zero.shr_supp hg 0
  obtain ⟨B, hB⟩ := s.limit
  obtain ⟨a, b⟩ := hB 1 ![V] ![g 0] (one_test hc)
  apply nz
  have e := one_point_zero P s V (g 0) (B := fun i => B i 1 ![V] ![g 0]) a b
  rw [tie.euclidean s 0 ![V] ![g 0] (one_test hc),
    one_value (tie.continues s 1 ![V]) map val hc (hg 0).2.1] at e
  exact e

/-- The ring coefficient detects failure of uniqueness on the mixture.
In particular, applying the pure-sector theorem before splitting is invalid. -/
theorem mixture_not_unique (P : Programme) (s : Selection P.R) (tie : P.Tie)
    (labels : LabelClauses (P.limit s).T) (ops : Operators (P.limit s).T)
    {S : (P.limit s).T.ShortDistance 6 6} {ξ : ℂ}
    (ring : RingAt (P.limit s).T S ξ) (nz : ξ ≠ 0) :
    ¬ VacuumUnique (P.limit s).T :=
  fun u => no_mixture_condensate P s tie (valueSquared _ labels ops u S ξ ring nz)

variable {T : Theory}

/-- The extra invariant vector is exhibited on the smooth domain, is
nonzero, is orthogonal to Ω and has generator zero. -/
def ExtraGround (T : Theory) : Prop :=
  ∃ w : T.U.smooth, (w : T.H) ≠ 0 ∧ ⟪(T.Ω : T.H), (w : T.H)⟫_ℂ = 0 ∧
    (∀ x, T.U.trans x w = w) ∧ T.U.P 0 w = 0

theorem extra_ground (sp : T.U.SpectrumIn forwardCone)
    (inv : ∀ x, T.U.trans x T.Ω = T.Ω) (unit : ‖(T.Ω : T.H)‖ = 1)
    (no : ¬ VacuumUnique T) : ExtraGround T := by
  unfold VacuumUnique at no
  push_neg at no
  obtain ⟨v, hv, out⟩ := no
  let c := ⟪(T.Ω : T.H), v⟫_ℂ
  let u := v - c • (T.Ω : T.H)
  have ne : u ≠ 0 := by
    intro h
    exact out (Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp h).symm⟩)
  have orth : ⟪(T.Ω : T.H), u⟫_ℂ = 0 := by
    simp [u, c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, unit]
  have h : ∀ x, T.U.trans x u = u := by
    intro x
    rw [show u = v - c • (T.Ω : T.H) from rfl, map_sub, map_smul, hv, inv]
  have low := BandFrame.invariant_low T.U (E := 0) le_rfl h
  have le := Proof.LowEnergy Proof.SymbolBound T.H T.U sp 0 le_rfl
  let w : T.U.smooth := ⟨u, le.2.1 low⟩
  have bound := (le.2.2.2 0 w low).2
  exact ⟨w, ne, orth, h, Subtype.ext (norm_le_zero_iff.mp (by simpa using bound))⟩

theorem ExtraGround.no_gap (h : ExtraGround T) : ¬ MassGap T := by
  obtain ⟨w, nw, orth, _, z⟩ := h
  rintro ⟨m, pos, _, lower⟩
  have b := lower w orth
  rw [z, Submodule.coe_zero, inner_zero_right, Complex.zero_re] at b
  exact (not_lt_of_ge b) (mul_pos pos (sq_pos_of_pos (norm_pos_iff.mpr nw)))

theorem mixture_obstruction (P : Programme) (s : Selection P.R) (tie : P.Tie)
    (labels : LabelClauses (P.limit s).T) (ops : Operators (P.limit s).T)
    {S : (P.limit s).T.ShortDistance 6 6} {ξ : ℂ}
    (ring : RingAt (P.limit s).T S ξ) (nz : ξ ≠ 0) :
    ExtraGround (P.limit s).T ∧ ¬ MassGap (P.limit s).T := by
  have h := extra_ground ops.relativity.spectrum ops.fields.vacuum_trans ops.fields.vacuum_norm
    (mixture_not_unique P s tie labels ops ring nz)
  exact ⟨h, h.no_gap⟩

end SectorGap

#print axioms SectorGap.no_mixture_condensate
#print axioms SectorGap.mixture_obstruction
