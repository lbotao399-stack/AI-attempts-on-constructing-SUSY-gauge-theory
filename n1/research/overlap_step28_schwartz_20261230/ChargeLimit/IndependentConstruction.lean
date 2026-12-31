import ChargeLimit.IndependentReadings
import ChargeLimit.CountedMoments

/-! An exact version of the article target in which the bare
renormalization data are 26 by 26 and the signed lattice and
absolute mean tests use only the independent components. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Coordinates
open Ordered Physical GNS Tubes

structure Scheme where
  c : SU2 → ℝ
  N : ℕ → ℕ+
  a : ℕ → ℝ
  β : ℕ → ℝ
  Z : ℕ → ArrayZ

def Scheme.full (R : Scheme) : Regulators :=
  ⟨R.c,R.N,R.a,R.β,fun n => expand (R.Z n)⟩

lemma Scheme.canonical (R : Scheme) : shrink R.full = R.full := by
  simp [Scheme.full,shrink,contract_expand]

def normal (L : Regulators) : Scheme :=
  ⟨L.c,L.N,L.a,L.β,fun n => contract (L.Z n)⟩

lemma normal_full (L : Regulators) : (normal L).full = shrink L := rfl

lemma Scheme.parity (R : Scheme) : (∀ n, Grading (R.Z n)) ↔
    ∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → R.full.Z n l m = 0 := by
  refine ⟨fun h n => expand_graded (h n),fun h n => ?_⟩
  have g : Grading (contract (expand (R.Z n))) := contract_graded (h n)
  rwa [contract_expand] at g

variable (B : TestFamily)

def IndependentConstruction : Prop :=
  ∃ (R : Scheme) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    Independent R.full P (fun s => euclidean (M s)) ∧
    (∀ᵐ s ∂P, MomentAxioms (M s) ∧ RunningTwoPoint (M s)) ∧
    (∫ s, dataScore B (euclidean (M s)) ∂P) = 0

theorem independent_criterion : Paper.SuperYangMills ↔ IndependentConstruction B := by
  constructor
  · intro h
    obtain ⟨L,S,ms,P,M,hc,ha,hz⟩ := (sampled_criterion B).mp h
    exact ⟨normal L,S,ms,P,M,independent_of_counted hc,ha,hz⟩
  rintro ⟨R,S,ms,P,M,hi,ha,hz⟩
  have hs := hi.signed (ha.mono fun _ h => h.1.reconstruct.1)
  rw [R.canonical] at hs
  exact (moment_criterion B).mpr ⟨R.full,S,ms,P,M,hs,ha,hz⟩

end ChargeLimit.Coordinates
