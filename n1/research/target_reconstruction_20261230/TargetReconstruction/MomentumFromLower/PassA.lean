import TargetReconstruction.MomentumFromLower.Nodes

/-! # Finite sums of correlations and separation of supports -/

namespace TargetReconstruction.Lower.Passage
open Filter Paper TargetReconstruction TargetReconstruction.Words
open scoped Topology
noncomputable section

variable {V : Type} {W : Word V → ℂ} {U : Set Space}
  {p s w : Word V} {e : V × Test} {F G : Word V → ℂ}

def evalSum (E : List (ℂ × Word V)) (F : Word V → ℂ) : ℂ :=
  (E.map fun t => t.1 * F t.2).sum

/-- Control by simultaneous approximation in a finite list of contexts. -/
def Controlled (W : Word V → ℂ) (U : Set Space) (F : Word V → ℂ) : Prop :=
  ∃ L : List (Word V × Word V), (∀ q ∈ L, Beside U (q.1 ++ q.2)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (e : V × Test) (E : List (ℂ × Word V)),
      (∀ q ∈ L, ‖W (q.1 ++ e :: q.2) - evalSum E (fun z => W (q.1 ++ z ++ q.2))‖ ≤ δ) →
      ‖F [e] - evalSum E F‖ ≤ ε

theorem atom (h : Beside U (p ++ s)) :
    Controlled W U (fun z => W (p ++ z ++ s)) := by
  refine ⟨[(p,s)], by simpa using h, fun ε hε => ⟨ε,hε,fun e E H => ?_⟩⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using H (p,s) List.mem_cons_self

theorem Controlled.add (hf : Controlled W U F) (hg : Controlled W U G) :
    Controlled W U (fun z => F z + G z) := by
  obtain ⟨l,hl,lf⟩ := hf
  obtain ⟨r,hr,rg⟩ := hg
  refine ⟨l ++ r,List.forall_mem_append.mpr ⟨hl,hr⟩,fun ε hε => ?_⟩
  obtain ⟨a,ha,hf⟩ := lf (ε/2) (half_pos hε)
  obtain ⟨b,hb,hg⟩ := rg (ε/2) (half_pos hε)
  refine ⟨min a b,lt_min ha hb,fun e E H => ?_⟩
  have f := hf e E fun q h => (H q (List.mem_append_left _ h)).trans (min_le_left _ _)
  have g := hg e E fun q h => (H q (List.mem_append_right _ h)).trans (min_le_right _ _)
  have eq : evalSum E (fun z => F z + G z) = evalSum E F + evalSum E G := by
    simp only [evalSum, mul_add, List.sum_map_add]
  rw [eq, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add f g).trans_eq (add_halves ε))

theorem listSum {α : Type} (l : List α) (H : α → Word V → ℂ)
    (h : ∀ i ∈ l, Controlled W U (H i)) :
    Controlled W U (fun z => (l.map fun i => H i z).sum) := by
  induction l with
  | nil =>
    refine ⟨[],by simp,fun ε hε => ⟨ε,hε,fun e E _ => ?_⟩⟩
    simpa [evalSum] using hε.le
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem fourSum (H : Fin 4 → Word V → ℂ) (h : ∀ i, Controlled W U (H i)) :
    Controlled W U (fun z => ∑ i, H i z) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem transfer [AddCommGroup V] [Module ℂ V] {M : Submodule ℂ V}
    (approx : Approximated W M) (hc : HasCompactSupport e.2) (ho : IsOpen U)
    (hu : tsupport e.2 ⊆ U) (hf : Controlled W U F) (hg : Controlled W U G)
    (eq : ∀ z, Inside M U z → F z = G z) : F [e] = G [e] := by
  obtain ⟨l,hl,lf⟩ := hf
  obtain ⟨r,hr,rg⟩ := hg
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a,ha,hf⟩ := lf (ε/2) (half_pos hε)
  obtain ⟨b,hb,hg⟩ := rg (ε/2) (half_pos hε)
  obtain ⟨E,hE,H⟩ := approx e.1 e.2 U hc ho hu (l ++ r)
    (List.forall_mem_append.mpr ⟨hl,hr⟩) _ (lt_min ha hb)
  have f := hf e E fun q h => (H q (List.mem_append_left _ h)).trans (min_le_left _ _)
  have g := hg e E fun q h => (H q (List.mem_append_right _ h)).trans (min_le_right _ _)
  have same : evalSum E F = evalSum E G := by
    unfold evalSum
    congr 1
    exact List.map_congr_left fun t ht => congrArg (t.1 * ·) (eq _ (hE t ht))
  rw [same] at f
  rw [← sub_sub_sub_cancel_right (F [e]) (G [e]) (evalSum E G), zero_add]
  exact (norm_sub_le _ _).trans ((add_le_add f g).trans_eq (add_halves ε))

def Away (K : Set Space) (w : Word V) : Prop :=
  ∀ d ∈ w, Disjoint K (tsupport d.2)

theorem slot : Disjoined (p ++ e :: s) ↔
    Disjoined (p ++ s) ∧ HasCompactSupport e.2 ∧ Away (tsupport e.2) (p ++ s) := by
  simp only [Disjoined, Away, List.forall_mem_append, List.forall_mem_cons,
    List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨⟨a,b,c⟩,d,⟨g,h⟩,k⟩
    exact ⟨⟨⟨a,c⟩,d,h,fun x hx => (k x hx).2⟩,b,fun x hx => (k x hx).1.symm,g⟩
  · rintro ⟨⟨⟨a,c⟩,d,h,k⟩,b,j,g⟩
    exact ⟨⟨a,b,c⟩,d,⟨g,h⟩,fun x hx => ⟨(j x hx).symm,k x hx⟩⟩

theorem insertWord [AddCommGroup V] [Module ℂ V] {M : Submodule ℂ V}
    (h : Beside U (p ++ s)) (hw : Inside M U w) : Disjoined (p ++ w ++ s) := by
  have sep (x) (hx : x ∈ w) := fun y hy =>
    (h.2 y hy).mono_left ((hw.2.2 x hx).trans subset_closure)
  obtain ⟨⟨a,b⟩,c,d,g⟩ := (show Disjoined (p ++ s) from h.1) |>.imp
    List.forall_mem_append.mp List.pairwise_append.mp
  rw [List.append_assoc]
  refine ⟨List.forall_mem_append.mpr ⟨a,List.forall_mem_append.mpr ⟨hw.1.1,b⟩⟩,
    List.pairwise_append.mpr ⟨c,List.pairwise_append.mpr ⟨hw.1.2,d,?_⟩,?_⟩⟩
  · exact fun x hx y hy => sep x hx y (List.mem_append_right _ hy)
  · exact fun x hx => List.forall_mem_append.mpr
      ⟨fun y hy => (sep y hy x (List.mem_append_left _ hx)).symm,g x hx⟩

theorem derSub (μ : Fin 4) (f : Test) : tsupport (der μ f) ⊆ tsupport f :=
  SchwartzMap.tsupport_lineDerivOp_subset _ _

theorem smaller {e' : V × Test} (h : Beside U (p ++ e :: s))
    (hs : tsupport e'.2 ⊆ tsupport e.2) : Beside U (p ++ e' :: s) := by
  obtain ⟨a,b,c⟩ := slot.mp h.1
  refine ⟨slot.mpr ⟨a,IsCompact.of_isClosed_subset b (isClosed_tsupport _) hs,
    fun d hd => (c d hd).mono_left hs⟩,?_⟩
  have k := h.2
  simp only [List.forall_mem_append,List.forall_mem_cons] at k ⊢
  exact ⟨k.1,k.2.1.mono_right hs,k.2.2⟩

theorem movesAppend (σ : Fin 4) (a b : Word V) :
    moves σ (a ++ b) = (moves σ a).map (· ++ b) ++ (moves σ b).map (a ++ ·) := by
  induction a with
  | nil => simp [moves]
  | cons e a ih =>
    rcases e with ⟨v,f⟩
    simp [moves, ih, List.map_map, Function.comp_def]

theorem moved {σ : Fin 4} (h : w ∈ moves σ p) :
    ∃ (a b : Word V) (v : V) (f : Test), p = a ++ (v,f) :: b ∧ w = a ++ (v,der σ f) :: b := by
  induction p generalizing w with
  | nil => simp [moves] at h
  | cons e p ih =>
    rcases e with ⟨v,f⟩
    rw [moves,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨[],p,v,f,rfl,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b,u,g,eq,rfl⟩ := ih hx
    exact ⟨(v,f)::a,b,u,g,by rw [eq]; rfl,rfl⟩


theorem besideSlot (h : Beside U (p ++ s)) (hc : HasCompactSupport e.2)
    (ha : Away (tsupport e.2) (p ++ s)) (hu : Disjoint (closure U) (tsupport e.2)) :
    Beside U (p ++ e :: s) := by
  refine ⟨slot.mpr ⟨h.1,hc,ha⟩,?_⟩
  have k := h.2
  simp only [List.forall_mem_append,List.forall_mem_cons] at k ⊢
  exact ⟨k.1,hu,k.2⟩

theorem shellBeside {χ : Test} (h : Beside U w) (hc : HasCompactSupport χ)
    (ht : Away (tsupport χ) w) (v : V) (μ : Fin 4)
    (hu : Disjoint (closure U) (tsupport (der μ χ))) :
    Beside U ((v,der μ χ) :: w) :=
  besideSlot (p := []) (s := w) (e := (v,der μ χ)) h
    (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (derSub μ χ))
    (fun d hd => (ht d hd).mono_left (derSub μ χ)) hu

def zone (χ : Test) := interior {x | χ x = 1}

theorem zoneSub (χ : Test) : zone χ ⊆ tsupport χ := by
  intro x hx
  apply subset_tsupport
  show χ x ≠ 0
  rw [show χ x = 1 from (interior_subset (s := {x | χ x = 1}) hx)]
  exact one_ne_zero

theorem zoneDer (χ : Test) (μ : Fin 4) : Disjoint (zone χ) (tsupport (der μ χ)) := by
  have h : tsupport (der μ χ) ⊆ (zone χ)ᶜ := by
    refine closure_minimal ?_ isOpen_interior.isClosed_compl
    intro x hx hχ
    have one : ⇑χ =ᶠ[𝓝 x] Function.const Space (1 : ℂ) := mem_interior_iff_mem_nhds.mp hχ
    apply hx
    rw [der, SchwartzMap.lineDerivOp_apply_eq_fderiv, one.fderiv_eq, fderiv_const]
    rfl
  exact Set.disjoint_left.mpr fun _ hx hy => h hy hx

theorem room {χ : Test} (h : Disjoined (p ++ e :: s))
    (ha : Away (tsupport χ) (p ++ e :: s)) :
    ∃ U : Set Space, IsOpen U ∧ tsupport e.2 ⊆ U ∧
      Beside U (p ++ s) ∧ Disjoint (closure U) (tsupport χ) := by
  obtain ⟨d,_,off⟩ := slot.mp h
  classical
  let K := ⋃ a ∈ (↑(p ++ s).toFinset : Set (V × Test)), tsupport a.2
  have hk : IsClosed K := (Finset.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_tsupport _
  have hk' : tsupport e.2 ⊆ (tsupport χ ∪ K)ᶜ := by
    intro x hx hmem
    rcases hmem with hχ|hK
    · exact Set.disjoint_left.mp (ha e (by simp)) hχ hx
    obtain ⟨a,ha',hax⟩ := Set.mem_iUnion₂.mp hK
    exact Set.disjoint_left.mp (off a (by simpa using ha')) hx hax
  obtain ⟨U,ho,hu,hc⟩ := normal_exists_closure_subset (isClosed_tsupport _)
    ((isClosed_tsupport _).union hk).isOpen_compl hk'
  refine ⟨U,ho,hu,⟨d,fun a ha' => Set.disjoint_left.mpr fun x hx hy => ?_⟩,
    Set.disjoint_left.mpr fun x hx hy => hc hx (.inl hy)⟩
  exact hc hx (.inr (Set.mem_iUnion₂.mpr ⟨a,by simpa using ha',hy⟩))

theorem moveEq {Θ : Fin 4 → Fin 4 → V} (m : MoveLaw W) (σ : Fin 4) (χ : Test)
    (hd : Disjoined (p ++ w ++ s)) :
    flux W Θ σ χ (p ++ w ++ s) = ((moves σ w).map fun x => W (p ++ x ++ s)).sum ↔
      flux W Θ σ χ (p ++ w ++ s) + ((moves σ p).map fun x => W (x ++ w ++ s)).sum +
        ((moves σ s).map fun x => W (p ++ w ++ x)).sum = 0 := by
  have h := m σ _ hd
  simp only [movesAppend,List.map_append,List.sum_append,List.map_map,Function.comp_def] at h
  constructor
  · intro he
    rw [he,add_comm _ ((moves σ p).map _).sum]
    exact h
  · intro he
    rw [add_comm _ ((moves σ p).map _).sum] at he
    exact add_left_cancel (add_right_cancel (he.trans h.symm))

theorem outside {σ : Fin 4} {χ : Test} {Θ : Fin 4 → Fin 4 → V}
    (hb : Beside U (p ++ s)) (hc : HasCompactSupport χ)
    (ht : Away (tsupport χ) (p ++ s)) (hu : closure U ⊆ zone χ) :
    Controlled W U (fun z => flux W Θ σ χ (p ++ z ++ s) +
      ((moves σ p).map fun x => W (x ++ z ++ s)).sum +
      ((moves σ s).map fun x => W (p ++ z ++ x)).sum) := by
  apply Controlled.add
  · apply Controlled.add
    · apply fourSum (fun μ z => W ((Θ μ σ,der μ χ) :: (p ++ z ++ s)))
      intro μ
      exact atom (p := (Θ μ σ,der μ χ)::p) (s := s)
        (shellBeside hb hc ht _ _ ((zoneDer χ μ).mono_left hu))
    · apply listSum _ (fun x z => W (x ++ z ++ s))
      intro x hx
      obtain ⟨a,b,v,f,rfl,rfl⟩ := moved hx
      apply atom
      simp only [List.append_assoc,List.cons_append] at hb ⊢
      exact smaller hb (derSub _ _)
  · apply listSum _ (fun x z => W (p ++ z ++ x))
    intro x hx
    obtain ⟨a,b,v,f,rfl,rfl⟩ := moved hx
    apply atom
    rw [← List.append_assoc] at hb ⊢
    exact smaller hb (derSub _ _)

end
end TargetReconstruction.Lower.Passage
