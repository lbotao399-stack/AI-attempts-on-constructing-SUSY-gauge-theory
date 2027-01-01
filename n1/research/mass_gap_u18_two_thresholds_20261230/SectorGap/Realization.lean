import SectorGap.Mixture
import LatticeDag.Selection

/-!
# Retain the selection, the label and the ring coefficient

The proof follows LatticeGap.existence_with at PR 1713. Its existential
conclusion hides which subsequence, which preimage of φ and which single
coefficient ξ were used. This version keeps them as data in the result.
-/

noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Filter GoT GoT.Theory LatticeGap

namespace SectorGap

/-- The actual iterated selection. The nonempty words are tied directly.
At length zero use the finite normalization and the normalized vacuum. -/
theorem selected_value (P : Programme) (s : Selection P.R) (tie : P.Tie)
    (unit : ‖((P.limit s).T.Ω : (P.limit s).T.H)‖ = 1)
    (k : ℕ) (V : Fin k → Label) (f : Fin k → Test) (hf : TimeOrdered f) :
    s.S k V f = ∫ x, (P.limit s).W k V (euclid x) * ∏ j, f j (x j) := by
  cases k with
  | succ k => exact tie.euclidean s k V f hf
  | zero =>
    obtain ⟨box, hb⟩ := s.limit
    obtain ⟨first, last⟩ := hb 0 V f hf
    have b : ∀ᶠ i in atTop, box i 0 V f = 1 := by
      filter_upwards [first] with i h
      exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun N =>
        (corr_zero _ i N (LatticeMap.vacuumNonzero P (s.p i) (s.c N)) V f).symm)
    have one : s.S 0 V f = 1 :=
      tendsto_nhds_unique last (tendsto_const_nhds.congr' (b.mono fun _ h => h.symm))
    have c := (tie.continues s 0 V).2 f hf.1
    have eq (ε : ℝ) :
        (∫ x : Fin 0 → E4, (P.limit s).W 0 V (fun j μ =>
          (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * Complex.I else 0)) =
          (P.limit s).W 0 V (euclid 0) := by
      rw [LatticeGap.integral_empty]
      congr 1
      funext j
      exact j.elim0
    simp only [List.ofFn_zero, List.prod_nil, Module.End.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, inner_self_eq_norm_sq_to_K, unit, eq] at c
    have h := tendsto_nhds_unique c tendsto_const_nhds
    rw [one, LatticeGap.integral_empty, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simpa using h

/-- Assemble the measure on the given decomposition. Keep the same read
map for every label and every index, including exceptional indices. -/
def family (M : Mixture) (D : Decomposition M.T)
    (G : D.Λ → ∀ k : ℕ, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → ℂ) : Vacua where
  Λ := D.Λ
  meas := D.meas
  μ := D.μ
  prob := D.prob
  T a := (D.F a).theory
  read _ := M.read
  W a k V := G a k fun j => M.read (V j)

theorem realize (P : Programme) (s : Selection P.R) (c4 : SectorContinuation)
    (tie : P.Tie) (null : P.NullFields) (spaces : LabelSpaces (P.limit s).T)
    (ops : Operators (P.limit s).T) (D : Decomposition (P.limit s).T) (hD : Decomposes D) :
    ∃ G, IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) (family (P.limit s) D G) := by
  obtain ⟨G, cg, avg⟩ := c4 _ spaces ops D hD
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨box, hbox⟩ := s.limit
    refine ⟨box, fun k V f hf => ?_⟩
    obtain ⟨a, b⟩ := hbox k V f hf
    obtain ⟨i, e⟩ := avg k _ _ (tie.continues s k V) f hf
    rw [selected_value P s tie ops.fields.vacuum_norm k V f hf, ← e] at b
    exact ⟨a, i, b⟩
  · exact cg.mono fun _ c k _ => c k _
  · exact Eventually.of_forall fun _ => tie.onto s
  · exact Eventually.of_forall fun _ => tie.dim s
  · choose σ hσ using fun V => tie.onto s ((P.limit s).T.star ((P.limit s).read V))
    exact ⟨σ, Eventually.of_forall fun _ V => (hσ V).symm⟩
  · exact fun V => hD.bounded ((P.limit s).read V)
  · exact Eventually.of_forall fun _ => null s

def SignedLimit (P : Programme) (s : Selection P.R) (p : Theory → Prop) : Prop :=
  ∃ (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ), LatticeGap.RingAt (P.limit s).T S ξ ∧ ξ ≠ 0 ∧
    (ExtraGround (P.limit s).T ∧ ¬ MassGap (P.limit s).T) ∧
    ∃ D : Decomposition (P.limit s).T, Decomposes D ∧ ∃ G,
      IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) (family (P.limit s) D G) ∧
        Signed (family (P.limit s) D G) p ξ

/-- Use any admissible selection with the listed inputs. This is conditional
on all the sector and lattice clauses displayed here. -/
theorem fixed {p q : Theory → Prop} (gap : Supply p q) (P : Programme) (s : Selection P.R)
    (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (tie : P.Tie) (null : P.NullFields)
    (labels : LabelClauses (P.limit s).T) (ops : Operators (P.limit s).T)
    (e0 : EnergyZero (P.limit s).T)
    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors)
    (extra : ∀ D : Decomposition (P.limit s).T, Decomposes D → ∀ᵐ a ∂D.μ, p (D.F a).theory) :
    SignedLimit P s q := by
  obtain ⟨D, hD⟩ := c2 _ labels.spaces labels.rotations labels.charges ops
  obtain ⟨G, lim⟩ := realize P s c4 tie null labels.spaces ops D hD
  obtain ⟨S, ξ, hS⟩ := ring s e0
  have nz := xi s e0 S ξ hS
  have dim := labels.multiplet.φ_dim.1
  rw [tie.dim s 6] at dim
  obtain ⟨V, hv, map⟩ := dim
  refine ⟨S, ξ, hS, nz, mixture_obstruction P s tie labels ops hS nz,
    D, hD, G, lim, signed_of_square gap P s lim nz hv ?_⟩
  have ae : ∀ᵐ a ∂D.μ, ∀ n m, Nonempty ((D.F a).theory.ShortDistance n m) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    obtain ⟨q⟩ := exp s e0 n m
    exact (c3 _ labels.spaces labels.rotations ops D hD n m q).mono fun _ ⟨q', _⟩ => ⟨q'⟩
  filter_upwards [hD.operators, hD.unique, all s e0 D hD, extra D hD, ae,
    c3 _ labels.spaces labels.rotations ops D hD 6 6 S] with a o u inj p' ex ⟨q, hc, hd⟩
  have lab := labels.sector (D.F a)
  have r := hS.sector (D.F a) q hc hd
  have h := valueSquared _ lab o u q ξ r nz
  have sym := sym_of_clauses lab o u inj.2 ex ⟨q, r.relation⟩ h
  obtain ⟨z, -, val⟩ := h
  exact ⟨⟨sym, inj.1⟩, p', map, z, val, GoT.VS.value_squared (GoT.VS.pre lab o u) q ξ r z val⟩

theorem SignedLimit.selected {P : Programme} {s : Selection P.R} {p : Theory → Prop}
    (h : SignedLimit P s p) : Selected (fun T => SYM T ∧ p T) := by
  obtain ⟨_, _, _, _, _, D, _, G, lim, _, _, _, σ, A, m, full, b, sec, a, ha, -⟩ := h
  refine ⟨_, _, family _ D G, lim, σ, A, m, full, ⟨a, ha⟩, b, fun l hl => ?_⟩
  exact ⟨(sec l hl).1, (sec l hl).2.1, (sec l hl).2.2.1⟩

end SectorGap

#print axioms SectorGap.realize
#print axioms SectorGap.fixed
#print axioms SectorGap.SignedLimit.selected
