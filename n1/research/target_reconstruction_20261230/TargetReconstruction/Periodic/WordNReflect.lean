import TargetReconstruction.Periodic.WordNWrap
import TargetReconstruction.Periodic.WordNSchwarz

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


variable {D δ : ℝ} {μ : Fin 4}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {i : ℕ}


theorem mirror_inv (μ : Fin 4) (x : Space) : mirror μ (mirror μ x) = x := by
  ext j; simp only [mirror_apply]; split <;> simp

theorem mirror_supp {f : Test} {x : Space} (hx : x ∈ tsupport (mirrorT μ f)) :
    mirror μ x ∈ tsupport f := by
  have hs : tsupport (mirrorT μ f) ⊆ mirror μ ⁻¹' tsupport f := by
    refine closure_minimal (fun y hy => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (mirror μ).continuous)
    intro he
    exact hy (by rw [mirrorT_apply, he, map_zero])
  exact hs hx

def mir (μ : Fin 4) (e : Label V × Test) : Label V × Test :=
  (theta μ e.1, mirrorT μ e.2)

omit [AddCommGroup V] [Module ℂ V] in
theorem mirror_eq {a a' : Word (Label V)} (hm : List.Forall₂ (MirrorOf (theta μ) μ) a a') :
    a' = a.map (mir μ) := by
  induction hm with
  | nil => rfl
  | @cons e e' _ _ h _ ih =>
    rw [List.map_cons,ih]
    congr 1
    refine Prod.ext h.1 ?_
    ext x
    simpa [mir,mirror_inv,mirrorT_apply] using h.2 (mirror μ x)

def up (o : Ops V) (μ : Fin 4) (e : Label V × Test) : V × Test :=
  (turned o μ e.1, pull (T μ) e.2)

def low (o : Ops V) (μ : Fin 4) (e : Label V × Test) := up o μ (mir μ e)

def adj (o : Ops V) (μ : Fin 4) (e : Label V × Test) : V × Test :=
  (o.star (turned o μ (theta μ e.1)), pull (T μ) e.2)

theorem reflected (o : Ops V) (μ : Fin 4) (w : Word (Label V)) :
    Reflected o (w.map (low o μ)) (w.reverse.map (adj o μ)) := by
  unfold Reflected
  rw [← List.map_reverse, List.reverse_reverse]
  induction w with
  | nil => exact .nil
  | cons e w ih =>
    refine .cons ⟨rfl,fun x => ?_⟩ ih
    simp [adj, low, up, mir, flip_eq_mirror, pull_apply, mirrorT_apply, T_flip]

def Half (D δ : ℝ) (μ : Fin 4) (a : Word (Label V)) :=
  Nice D δ a ∧ ∀ e ∈ a, ∀ x ∈ tsupport e.2, δ ≤ x μ

variable {a b : Word (Label V)}

omit [AddCommGroup V] [Module ℂ V] in
theorem Half.mirrored (ha : Half D δ μ a) : Nice D δ (a.map (mir μ)) ∧
    ∀ e ∈ a.map (mir μ), ∀ x ∈ tsupport e.2, x μ ≤ -δ := by
  refine ⟨nice_iso ha.1 (signedMirror μ) _ (fun _ _ hx => mirror_supp hx), ?_⟩
  simp only [List.forall_mem_map]
  intro e he x hx
  have h := ha.2 e he _ (mirror_supp (μ := μ) hx)
  rw [mirror_apply, if_pos rfl] at h
  linarith

theorem Half.past (ha : Half D δ μ a) (o : Ops V) (hd : 0 < δ) :
    Separate D (a.map (low o μ)) ∧
    ∀ e ∈ a.map (low o μ), ∀ x ∈ tsupport e.2, -(D / 2) < x 3 ∧ x 3 < 0 := by
  have hn : Nice D δ (a.map (low o μ)) := by
    change Nice _ _ (a.map (up o μ ∘ mir μ))
    rw [← List.map_map]
    exact nice_iso ha.mirrored.1 (basis μ).signed _ fun _ _ hx => pull_supp hx
  refine ⟨sep hd hn, ?_⟩
  intro e he x hx
  have h1 := abs_le.mp (hn.inside e he x hx 3)
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  have ht := ha.mirrored.2 (mir μ f) (List.mem_map_of_mem hf) (T μ x) (pull_supp hx)
  rw [T_time] at ht
  constructor <;> linarith

theorem replace_adj (h : PeriodicLaws o d S) (hd : 0 < δ) (w : Word (Label V))
    (p u : Word V) (hw : Nice (d i) δ (p ++ (w.map (up o μ) ++ u))) :
    S i (p ++ (w.map (adj o μ) ++ u)) = S i (p ++ (w.map (up o μ) ++ u)) := by
  induction w generalizing p with
  | nil => rfl
  | cons e w ih =>
    simp only [List.map_cons,List.cons_append] at hw ⊢
    have ht := star_turned h i μ (theta μ e.1)
    rw [invol] at ht
    have hn : Nice (d i) δ (p ++ adj o μ e :: (w.map (up o μ) ++ u)) :=
      nice_slot hw (Set.Subset.refl _)
    refine Eq.trans ?_ (ht p _ _ hd hn)
    simpa using! ih (p ++ [adj o μ e]) (by simpa using hn)

theorem cross (h : PeriodicLaws o d S) (hd : 0 < δ) (ha : Half (d i) δ μ a)
    (hb : Half (d i) δ μ b) :
    corr o (S i) (a.map (mir μ) ++ b) =
      ‖S i (b.reverse.map (adj o μ) ++ a.map (low o μ))‖ := by
  have hn := nice_join hd ha.mirrored.1 hb.1 ha.mirrored.2 hb.2
  have hp : (a.map (mir μ) ++ b).Perm (b.reverse ++ a.map (mir μ)) :=
    List.perm_append_comm.trans ((List.reverse_perm b).symm.append_right _)
  have ht := nice_perm hn hp
  have he := turn_back h (basis μ) hd (nice_read (o := o) ht)
  have hw := nice_iso ht (basis μ).signed (up o μ) (fun _ _ hx => pull_supp hx)
  rw [List.map_append, List.map_map] at hw
  rw [← show corr o (S i) (b.reverse ++ a.map (mir μ)) = corr o (S i) (a.map (mir μ) ++ b) from perm h hp hd [] hn]
  unfold corr
  rw [he, List.map_map,List.map_append,List.map_map]
  exact congrArg norm (replace_adj (μ := μ) h hd b.reverse [] (a.map (low o μ)) hw).symm

theorem reflection (h : PeriodicLaws o d S) (hd : 0 < δ) (ha : Half (d i) δ μ a)
    (hb : Half (d i) δ μ b) :
    corr o (S i) (a.map (mir μ) ++ b) ^ 2 ≤
      corr o (S i) (a.map (mir μ) ++ a) * corr o (S i) (b.map (mir μ) ++ b) := by
  rw [cross h hd ha hb, cross h hd ha ha, cross h hd hb hb, mul_comm]
  refine schwarz (v := S i (a.reverse.map (adj o μ) ++ b.map (low o μ))) fun x y => ?_
  obtain ⟨r,hr,he⟩ := h.positive i 2 ![x,y] ![b.map (low o μ),a.map (low o μ)]
    ![b.reverse.map (adj o μ),a.reverse.map (adj o μ)]
    (by intro k; fin_cases k; exact hb.past o hd; exact ha.past o hd)
    (by intro k; fin_cases k; exact reflected o μ b; exact reflected o μ a)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one, ← add_assoc] at he
  simp only [RCLike.star_def, he, ofReal_re, ofReal_im, hr, and_self]

theorem box (h : PeriodicLaws o d S) (i : ℕ) : BoxLaws (d i) theta (corr o (S i)) where
  nonneg _ := norm_nonneg _
  nil := by simp [corr,h.empty]
  perm _ _ _ hd hw hp := perm h hp hd [] hw
  wrap _ a _ _ hd hw _ hr := wrap h a hd hw hr
  refl δ μ a a' b b' hd ha hb ha' hb' hm hn := by
    rw [mirror_eq hm, mirror_eq hn]
    exact reflection h hd ⟨ha,ha'⟩ ⟨hb,hb'⟩

end WordN
end
end TargetReconstruction.Periodic
