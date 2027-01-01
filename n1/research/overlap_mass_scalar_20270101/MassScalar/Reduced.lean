import MassScalar.Fixed
import LatticeDag.Split.Charges.DilationParity
import LatticeDag.Split.Ring.Expansion

/-! The last four fields of LatticeDag.Action.HalfT, with the same choice of coefficients. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
namespace MassScalar

variable {T : Theory} {P : Programme} {E : Euclid P} {n : Names}

structure LocalT (T : Theory) : Prop where
  chiral : ∀ α, T.δb α T.φ = 0
  δR : ∀ α β β', T.δ α (T.bi T.R β β') = T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' = (2 * T.r * eps α β) • T.lamb β'
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

def LocalMultiplet (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ (a : ℝ) (r : ℂ), LocalT (withNumbers (P.limit s).T a r 0)

theorem restrict (h : HalfMultiplet P) : LocalMultiplet P := by
  intro s e
  obtain ⟨a, r, q⟩ := h s e
  exact ⟨a, r, q.chiral, q.δR, q.J_trace, q.δbJ⟩

/-- The odd projection at level six comes from level five. Adapted from
Flow.Weight.even_part with the opposite parity. -/
theorem odd_part {U : Raw} (h : U ∈ rawDim 6) : U - Symmetry.par U ∈ rawDim 5 := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero, sub_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add, add_sub_add_comm]; exact add_mem h h'
  | smul c x _ h => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l, h0, hw, rfl⟩ := hx
    rw [Symmetry.par_word]
    have p := Flow.Weight.weight_parity l
    rcases Nat.even_or_odd (l.countP Exchange.isGluino) with e | e
    · rw [e.neg_one_pow, one_smul, sub_self]; exact zero_mem _
    · have m : word l ∈ rawDim 5 := Submodule.subset_span ⟨l, h0, by obtain ⟨k,hk⟩ := e; omega, rfl⟩
      exact sub_mem m (Submodule.smul_mem _ _ m)

theorem label_even {V : Label} (h : V ∈ Label.dim 6) : Symmetry.lpar V = V := by
  obtain ⟨U, hU, e⟩ := h
  have v : V - Symmetry.lpar V ∈ Label.dim 5 := by
    refine ⟨U - Symmetry.par U, ⟨odd_part hU.1, (sub_mem hU (Symmetry.par_dim hU)).2⟩, ?_⟩
    rw [map_sub, ← Symmetry.lpar_mk V U e.symm, e]
    rfl
  rw [labelDim_five, Submodule.mem_bot, sub_eq_zero] at v
  exact v.symm

theorem level_even (pa : OneMap.ParityOfLabels P) (s : Selection P.R)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) {V : (P.limit s).T.L}
    (h : V ∈ (P.limit s).T.dim 6) : (P.limit s).T.par V = V := by
  rw [B.dim] at h
  obtain ⟨v, hv, rfl⟩ := h
  rw [← pa s v, label_even hv]

end MassScalar

#print axioms MassScalar.restrict
#print axioms MassScalar.odd_part
#print axioms MassScalar.label_even
#print axioms MassScalar.level_even
