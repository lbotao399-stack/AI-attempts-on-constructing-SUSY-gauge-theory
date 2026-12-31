import SectorGap.ContactTriple
import SectorGap.ContactSecond

/-!
# Invariant polynomials through engineering dimension 11/2

Work in the color-projected span so that no assertion about a
non-invariant cubic word is needed. For a smear all test derivatives
are retained and cost two units of weight each.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered GoT
namespace SectorGap.LocalOrder

variable {n : ℕ} [NeZero n]

theorem projected (hn : 3 ≤ n) (x : Site n) (d : ℝ)
    (l : List Factor) (h : wordWeight l ≤ 11) :
    Removed (fun U => polyAt d U x (average (LatticeGap.word l))) := by
  rcases l with _|⟨p,_|⟨q,_|⟨r,_|⟨s,l⟩⟩⟩⟩
  · simp only [average_word,map_smul]
    exact (low_word (by omega) x d [] (by simp [wordWeight])).smul _
  · apply unchanged
    intro U
    rw [average_word]
    simp only [map_smul,LatticeGap.word,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,polyAt,FreeAlgebra.lift_ι_apply,fixed]
  · simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] at h
    simp only [average_word,map_smul]
    apply Removed.smul
    simp only [LatticeGap.word,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,map_mul,polyAt,FreeAlgebra.lift_ι_apply,
      smul_mul_assoc,mul_smul_comm]
    exact ((twice_differentiated hn x p q h).smul _).smul _
  · exact triple (by omega) x d p q r (h.trans (by decide))
  have c := (length_cost _).trans h
  simp only [List.length_cons] at c
  omega

theorem high_raw (hn : 3 ≤ n) (x : Site n) (d : ℝ)
    {k : ℕ} (hk : k ≤ 11) {P : Raw} (h : P ∈ rawDim k) :
    Removed (fun U => polyAt d U x (average P)) := by
  unfold rawDim at h
  refine Submodule.span_induction
    (p := fun Q _ => Removed fun U => polyAt d U x (average Q)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨l,_,hl,rfl⟩
    exact projected hn x d l (hl.trans hk)
  · exact unchanged (fun U => by simp)
  · intro P Q _ _ hP hQ
    simp only [map_add]
    exact hP.add hQ
  · intro c P _ hP
    simp only [map_smul]
    exact hP.smul c

theorem high_poly (hn : 3 ≤ n) (x : Site n) (d : ℝ)
    {k : ℕ} (hk : k ≤ 11) {P : Raw} (h : P ∈ polyDim k) :
    Removed (fun U => polyAt d U x P) := by
  simpa only [invariant h] using high_raw hn x d hk h.1

theorem high_smear {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    (hn : 3 ≤ tr.size i N) {V : Label} (h : V ∈ Label.dim 11) (f : Test) :
    Removed (R.smear i N V f) := by
  unfold Renormalization.smear Finsupp.sum
  apply removed_sum
  intro x
  apply Removed.smul
  apply removed_sum
  intro γ
  apply Removed.smul
  exact high_poly hn x (tr.a N) (Nat.sub_le 11 _) (R.ren_dim i N 11 V h γ)

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.projected
#print axioms SectorGap.LocalOrder.high_raw
#print axioms SectorGap.LocalOrder.high_poly
#print axioms SectorGap.LocalOrder.high_smear
