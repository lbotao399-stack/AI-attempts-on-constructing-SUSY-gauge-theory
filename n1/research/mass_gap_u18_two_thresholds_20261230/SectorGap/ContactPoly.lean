import SectorGap.ContactPair

/-!
# The dimension-four cutoff for a local subtraction

Weight is twice engineering dimension. The bound applies in the
raw span, before gauge invariance or quotient relations.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered GoT
namespace SectorGap.LocalOrder

theorem length_cost (l : List Factor) : 3 * l.length ≤ wordWeight l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : 3 ≤ p.1.weight := by
      rcases p with ⟨(_|_),a⟩ <;> simp [Letter.weight] <;> omega
    have e : wordWeight (p :: l) = p.1.weight + wordWeight l := by simp [wordWeight]
    rw [e,List.length_cons]
    omega

variable {n : ℕ} [NeZero n]

theorem low_word (hn : 2 ≤ n) (x : Site n) (a : ℝ)
    (l : List Factor) (hl : wordWeight l ≤ 8) :
    Removed (fun U => polyAt a U x (LatticeGap.word l)) := by
  rcases l with _ | ⟨p,_|⟨q,_|⟨r,l⟩⟩⟩
  · exact unchanged (fun U => by simp [LatticeGap.word,empty])
  · apply unchanged
    intro U
    simp only [LatticeGap.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,map_mul,polyAt,FreeAlgebra.lift_ι_apply,map_smul,fixed]
  · simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] at hl
    simp only [LatticeGap.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,map_mul,polyAt,FreeAlgebra.lift_ι_apply,smul_mul_assoc,mul_smul_comm]
    exact ((factors hn x p q hl).smul _).smul _
  · have h := (length_cost _).trans hl
    simp only [List.length_cons] at h
    omega

theorem low_raw (hn : 2 ≤ n) (x : Site n) (a : ℝ)
    {k : ℕ} (hk : k ≤ 8) {P : Raw} (h : P ∈ rawDim k) :
    Removed (fun U => polyAt a U x P) := by
  unfold rawDim at h
  refine Submodule.span_induction
    (p := fun Q _ => Removed fun U => polyAt a U x Q) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨l,_,hl,rfl⟩
    exact low_word hn x a l (hl.trans hk)
  · exact unchanged (fun U => by simp)
  · intro P Q _ _ hP hQ
    simp only [map_add]
    exact hP.add hQ
  · intro c P _ hP
    simp only [map_smul]
    exact hP.smul c

theorem low_smear {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    {V : Label} (h : V ∈ Label.dim 8) (f : Test) :
    Removed (R.smear i N V f) := by
  unfold Renormalization.smear Finsupp.sum
  apply removed_sum
  intro x
  apply Removed.smul
  apply removed_sum
  intro γ
  apply Removed.smul
  exact low_raw (tr.lattice i N).lower x (tr.a N) (Nat.sub_le 8 _) (R.ren_dim i N 8 V h γ).1

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.length_cost
#print axioms SectorGap.LocalOrder.low_word
#print axioms SectorGap.LocalOrder.low_raw
#print axioms SectorGap.LocalOrder.low_smear
