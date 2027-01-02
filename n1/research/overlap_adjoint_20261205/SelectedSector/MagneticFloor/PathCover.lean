import Mathlib

/-! Vacuum energy Lemma 1. Project a lifted winding path onto an
oriented axis and translate the initial vertex to zero. Each ball in
a cover projects to at most 2r+1 residues, including repeated visits
and switches between different translates of the same ball. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {n r k m : ℕ}

theorem axis_pass (p : ℕ → ℤ) (start : p 0 = 0)
    (step : ∀ t < m, p (t+1) ≤ p t + 1) {z : ℤ}
    (lo : 0 ≤ z) (hi : z ≤ p m) : ∃ t ≤ m, p t = z := by
  induction m with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ m ih =>
    by_cases h : z ≤ p m
    · obtain ⟨t,ht,e⟩ := ih (fun j hj => step j (by omega)) h
      exact ⟨t,by omega,e⟩
    · exact ⟨m+1,le_rfl,by have := step m (by omega); omega⟩

def windingPath (n r k : ℕ) : Prop :=
  ∃ (p : ℕ → ℤ) (m : ℕ) (center : Fin k → ℤ), p 0 = 0 ∧
    (∀ t < m, p (t+1) ≤ p t + 1) ∧ (n:ℤ) ≤ p m ∧
    ∀ t ≤ m, ∃ i : Fin k, ∃ u : ℤ, |u| ≤ (r:ℤ) ∧
      p t % n = (center i + u) % n

theorem path_cover (w : windingPath n r k) : n ≤ k*(2*r+1) := by
  obtain ⟨p,m,center,h0,hstep,hend,hcover⟩ := w
  have hit (j : Fin n) : ∃ i : Fin k, ∃ d : Fin (2*r+1),
      (j.val:ℤ) = (center i + ((d.val:ℤ) - r)) % n := by
    obtain ⟨t,ht,e⟩ := axis_pass p h0 hstep (Int.natCast_nonneg j.val)
      (le_trans (by exact_mod_cast j.isLt.le : (j.val:ℤ) ≤ n) hend)
    obtain ⟨i,u,hu,h⟩ := hcover t ht
    rw [e,Int.emod_eq_of_lt (by omega) (by omega)] at h
    rw [abs_le] at hu
    refine ⟨i,⟨(u+r).toNat,by omega⟩,?_⟩
    simpa only [show ((u+(r:ℤ)).toNat:ℤ) - r = u by omega] using h
  choose i d e using hit
  have inj : Function.Injective (fun j => (i j,d j)) := by
    intro x y h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply Fin.ext
    have ex := e x
    rw [a,b,←e y] at ex
    exact_mod_cast ex
  simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_le_of_injective _ inj

#print axioms XuGap.SelectedSector.axis_pass
#print axioms XuGap.SelectedSector.windingPath
#print axioms XuGap.SelectedSector.path_cover
end XuGap.SelectedSector
