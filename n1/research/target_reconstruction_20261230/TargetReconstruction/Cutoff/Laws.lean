import TargetReconstruction.Statements.Cutoff
import TargetReconstruction.Periodic.WordNLabels
import TargetReconstruction.Periodic.PointGeometry

/-! # The first laws except translation, and the turn laws, from finite cutoffs -/

namespace TargetReconstruction
open Filter Paper Matrix
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
namespace CutoffProof
open Periodic Periodic.WordN

variable {V : Type} {d : ℝ} {u w w' : Word V}

lemma sep_swap {e e' : V × Test} (h : Separate d (u ++ e :: e' :: w)) :
    Separate d (u ++ e' :: e :: w) := by
  obtain ⟨ε, hε, hc, hp⟩ := h
  have p := (List.Perm.swap e' e w).append_left u
  refine ⟨ε, hε, fun a ha => hc a (p.mem_iff.mpr ha), (p.pairwise_iff ?_).mp hp⟩
  intro a b hab y hy x hx n
  have hn := hab x hx y hy (0 - n)
  change ε ≤ ‖x - y - vec d (0 - n)‖ at hn
  rw [vec_sub, vec_zero, show x - y - (0 - vec d n) = -(y - x - vec d n) by abel,
    norm_neg] at hn
  exact hn

lemma sep_linear {v : V} {f g : Test} (z : ℂ)
    (h : Separate d (u ++ (v,f) :: w)) (h' : Separate d (u ++ (v,g) :: w)) :
    Separate d (u ++ (v,z • f + g) :: w) := by
  have ht : tsupport ⇑(z • f + g) ⊆ tsupport f ∪ tsupport g :=
    (tsupport_add (fun x => z • f x) (⇑g)).trans
      (Set.union_subset_union (tsupport_smul_subset_right (fun _ => z) (⇑f)) Set.Subset.rfl)
  obtain ⟨ε, hε, hc, hp⟩ := h
  obtain ⟨δ, hδ, hc', hp'⟩ := h'
  refine ⟨min ε δ, lt_min hε hδ, ?_, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons] at hc hc' ⊢
    exact ⟨hc.1, (hc.2.1.isCompact.union hc'.2.1.isCompact).of_isClosed_subset
      (isClosed_tsupport _) ht, hc.2.2⟩
  · have p := hp.imp fun {_ _} h x hx y hy n => (min_le_left ε δ).trans (h x hx y hy n)
    simp only [List.pairwise_append, List.pairwise_cons, List.forall_mem_cons] at p hp' ⊢
    refine ⟨p.1, ⟨?_, p.2.1.2⟩, fun e he => ⟨?_, (p.2.2 e he).2⟩⟩
    · intro e he x hx y hy n
      rcases ht hx with hx | hx
      · exact p.2.1.1 e he x hx y hy n
      · exact min_le_of_right_le (hp'.2.1.1 e he x hx y hy n)
    · intro x hx y hy n
      rcases ht hy with hy | hy
      · exact (p.2.2 e he).1 x hx y hy n
      · exact min_le_of_right_le ((hp'.2.2 e he).1 x hx y hy n)

lemma sep_seam {v : V} {f g : Test} (μ : Fin 4) (h : Separate d (u ++ (v,f) :: w))
    (hf : ∀ x : Space, g (x + d • EuclideanSpace.single μ 1) = f x) :
    Separate d (u ++ (v,g) :: w) := by
  have he : vec d (Pi.single μ 1) = d • EuclideanSpace.single μ 1 := by
    ext k
    by_cases hk : k = μ <;> simp [vec_apply, hk]
  have hg : g = shift (vec d (Pi.single μ 1)) f := by
    ext x
    rw [shift_apply, he, ← hf, sub_add_cancel]
  rw [hg]
  exact sep_slot _ h

/-- The inverse acts on lattice vectors by the transpose of the integral matrix. -/
lemma lattice {A B : SL2} (ha : RightAngle A B) (L : Iso)
    (hL : ∀ x y, quaternion y = A.val * quaternion x * B.valᵀ ↔ y = L x)
    (d : ℝ) (n : Index) : ∃ m, L.symm (vec d n) = vec d m := by
  obtain ⟨R, hr, he⟩ := ha.2.2
  have hc (i j : Fin 4) : ∃ z : ℤ, R i j = z := by
    rcases he i j with h | h | h
    · exact ⟨0, by simpa⟩
    · exact ⟨1, by simpa⟩
    · exact ⟨-1, by simpa⟩
  choose Z hZ using hc
  refine ⟨fun j => ∑ i, Z i j * n i, ?_⟩
  ext j
  have hj := (hL (EuclideanSpace.single j 1) _).mp (hr _)
  rw [PiLp.ofLp_single, mulVec_single_one] at hj
  have h := L.inner_map_map (EuclideanSpace.single j 1) (L.symm (vec d n))
  rw [L.apply_symm_apply, ← hj, EuclideanSpace.inner_single_left, PiLp.inner_apply] at h
  simp [col_apply, vec_apply, hZ] at h
  rw [← h, vec_apply, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul]
  ring

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {F : Cutoffs V} {S : Word V → ℂ}

lemma sep_turn {A B : SL2} (ha : RightAngle A B) (hw : Separate d w)
    (ht : Turned o A B w w') : Separate d w' := by
  obtain ⟨L, hL⟩ := Point.turn ha
  let r : V × Test → V × Test := fun e => (o.rot (A,B) e.1, pull L.symm e.2)
  have eq : w' = w.map r := by
    clear hw
    induction ht with
    | nil => rfl
    | @cons e f u v h _ ih =>
      rw [ih, List.map_cons]
      congr 1
      exact Prod.ext h.1 (SchwartzMap.ext fun x =>
        h.2 _ _ ((hL (L.symm x) x).mpr (L.apply_symm_apply x).symm))
  rw [eq]
  obtain ⟨ε, hε, hc, hp⟩ := hw
  refine ⟨ε, hε, ?_, List.pairwise_map.mpr (hp.imp ?_)⟩
  · rw [List.forall_mem_map]
    intro e he
    refine ((hc e he).isCompact.image L.continuous).of_isClosed_subset
      (isClosed_tsupport _) fun x hx => ⟨L.symm x, pull_supp hx, L.apply_symm_apply x⟩
  · intro a b h x hx y hy n
    obtain ⟨m, hm⟩ := lattice ha L hL d n
    have hn := h _ (pull_supp (R := L.symm) hx) _ (pull_supp (R := L.symm) hy) m
    change ε ≤ ‖L.symm x - L.symm y - vec d m‖ at hn
    rwa [← hm, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map] at hn

lemma value_turn (t : CutoffTurns o F) {A B : SL2} (ha : RightAngle A B)
    (ht : Turned o A B w w') (n : ℕ) : F.value n w' = F.value n w := by
  obtain ⟨ρ, hE, hρ⟩ := t.turn n A B ha
  unfold Cutoffs.value
  symm
  rw [← hE, map_list_prod, List.map_map]
  congr 2
  induction ht with
  | nil => rfl
  | @cons e f u v h _ ih =>
    simp only [List.map_cons, Function.comp_apply, h.1, hρ _ _ _ h.2, ih]

lemma null (c : CutoffLaws o d F S) {v : V} (hv : ∀ n f, F.Φ n v f = 0) :
    NullAt d S v := by
  intro u w f h
  refine tendsto_nhds_unique_of_eventuallyEq (c.limit _ h) tendsto_const_nhds
    (.of_forall fun n => ?_)
  simp [Cutoffs.value, hv]

lemma first (c : CutoffLaws o d F S)
    (tr : ∀ a (w w' : Word V), Separate d w → List.Forall₂ (ShiftOf a) w w' → S w' = S w) :
    FirstLaws o d S where
  empty := by
    refine tendsto_nhds_unique_of_eventuallyEq (c.limit [] ⟨1, one_pos, by simp [Apart]⟩)
      tendsto_const_nhds (.of_forall fun n => ?_)
    simpa [Cutoffs.value] using c.one n
  linear_label u w z v v' f h := by
    refine tendsto_nhds_unique_of_eventuallyEq (c.limit _ (sep_label h))
      (((c.limit _ h).const_mul z).add (c.limit _ (sep_label h))) (.of_forall fun n => ?_)
    simp [Cutoffs.value, add_mul, mul_add]
  linear_test u w z v f g h h' := by
    refine tendsto_nhds_unique_of_eventuallyEq (c.limit _ (sep_linear z h h'))
      (((c.limit _ h).const_mul z).add (c.limit _ h')) (.of_forall fun n => ?_)
    simp [Cutoffs.value, add_mul, mul_add]
  even u w e e' h he := by
    refine tendsto_nhds_unique_of_eventuallyEq (c.limit _ (sep_swap h)) (c.limit _ h)
      (.of_forall fun n => ?_)
    simp only [Cutoffs.value, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [← mul_assoc (F.Φ n e.1 e.2), c.even n _ _ _ _ he, mul_assoc]
  odd u w e e' h he he' := by
    refine tendsto_nhds_unique_of_eventuallyEq (c.limit _ (sep_swap h)) (c.limit _ h).neg
      (.of_forall fun n => ?_)
    simp only [Cutoffs.value, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [← mul_assoc (F.Φ n e.1 e.2), c.odd n _ _ _ _ he he', neg_mul, mul_neg, map_neg,
      neg_neg, mul_assoc]
  seam u w μ v f g h hf := by
    refine tendsto_nhds_unique_of_eventuallyEq (c.limit _ (sep_seam μ h hf))
      (c.limit _ (sep_label h)) (.of_forall fun n => ?_)
    simp [Cutoffs.value, c.seam n μ v f g hf]
  translation := tr

end CutoffProof

theorem turnsFromCutoff : TurnsFromCutoff := by
  intro V _ _ o d F S c t
  refine ⟨?_, fun v => CutoffProof.null c (fun n => t.star_star n v),
    fun A B A' B' ha h₁ h₂ v => CutoffProof.null c (fun n =>
      t.star_rot n A B A' B' ha h₁ h₂ v)⟩
  intro A B ha w w' hw ht
  exact tendsto_nhds_unique_of_eventuallyEq (c.limit _ (CutoffProof.sep_turn ha hw ht))
    (c.limit _ hw) (.of_forall (CutoffProof.value_turn t ha ht))

end
end TargetReconstruction
