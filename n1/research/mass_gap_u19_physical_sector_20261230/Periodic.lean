import PhysicalSector.Positive
import LatticeDag.Xi

/-! Normalization of P and construction of its limiting functional without
any lower bound on the marked pair. Specialization of LatticeDag.Xi.rulesP
and periodicFunctional_of_leaves at dd4dce77e. The empty word now uses
magnetic_normalized at every lattice. The remaining word identities and
compactness argument are those of LatticeDag.Xi. -/
noncomputable section
open scoped Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.FieldNodes
namespace PhysicalSector
variable {P : Programme}

section
variable {X : Auxiliary P} {s : Selection P.R} {q e : ℕ → ℕ}
theorem periodic_rules {E : Euclid P} (B : Built s.S (E.G s) (E.o s) (P.limit s)) (e0 : EnergyZero (P.limit s).T) (hq : StrictMono q)
    (he : StrictMono e) (al : LatticeParity X) (bd : PeriodicBound X) (lo : PeriodicLocal X E) (sw : SeparatedWords P E) (dv : FieldNodes.Derivatives P E) (mz : MassZero X) (np : NullInP X)
    (cv : Converges X s q e) {ν : Word (P.limit s).T.L → ℂ} (h : IsLimitP X s q e ν) :
    Rules (P.limit s).T (SepP X.d) ν ∧ Periodic (P.limit s).T X.d ν := by
  have h' : ∀ l, SepP X.d (tests l) → IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) l) (ν (rd s l)) := h
  have lw := lift_word (s := s) B.onto
  have ti : Tendsto (fun i => s.p (q i)) atTop atTop := s.hp.tendsto_atTop.comp hq.tendsto_atTop
  have tn : Tendsto (fun i => s.c (e i)) atTop atTop := s.hc.tendsto_atTop.comp he.tendsto_atTop
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 := h' [] ⟨by simp [tests], by simp [tests]⟩
    refine h1.unique ((iterLim_const 1).congr_ev ?_)
    exact Eventually.of_forall fun i => Eventually.of_forall fun N =>
      (magnetic_normalized (X.lattice (s.c (e N))) (P.tr.β (s.p (q i)) (s.c (e N)))).2.symm
  · intro w₁ w₂ V W c f hd
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    obtain ⟨W, rfl⟩ := B.onto W
    rw [← map_smul, ← map_add, ← rd_cons, ← rd_cons, ← rd_cons, ← rd_append, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at hd
    have a := h' (l₁ ++ (c • V + W, f) :: l₂) (sepP_shrink subset_rfl hd)
    have b := h' (l₁ ++ (W, f) :: l₂) (sepP_shrink subset_rfl hd)
    exact a.unique ((((h' _ hd).mul_left c).add b).congr_ev
      (Eventually.of_forall fun i => Eventually.of_forall fun N => (Periodic.corr_label X _ _ l₁ l₂ V W c f).symm))
  · intro w₁ w₂ V c f g hf hg
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    rw [← rd_cons, ← rd_cons, ← rd_cons, ← rd_append, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at hf hg
    exact (h' _ (sepP_comb hf hg)).unique ((((h' _ hf).mul_left c).add (h' _ hg)).congr_ev
      (Eventually.of_forall fun i => Eventually.of_forall fun N => (Periodic.corr_test X _ _ l₁ l₂ V c f g).symm))
  · exact fun _ _ _ _ _ _ hd hV => rules_even B.onto e0 al h' hd hV
  · exact fun _ _ _ _ _ _ hd hV hW => rules_odd B.onto e0 al h' hd hV hW
  · intro w₁ w₂ V μ f hd
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    rw [B.der, ← rd_cons, ← rd_cons, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at hd
    have a := (h' (l₁ ++ ((E.o s).der μ V, f) :: l₂) (sepP_shrink subset_rfl hd)).add
      (h' (l₁ ++ (V, partialT μ f) :: l₂) (sepP_shrink (tsupport_partialT μ f) hd))
    exact eq_neg_of_add_eq_zero_left (a.unique (iterLim_of_tiny (lo.der sw dv mz np s q e e0 hq he cv l₁ l₂ V μ f hd) a))
  · intro v w w' hw d1 d2
    obtain ⟨l, rfl⟩ := lw w
    obtain ⟨l', rfl, hl⟩ := lift_forall l v w' hw
    rw [tests_rd] at d1 d2
    exact eq_of_tiny (h' _ d2) (h' _ d1) (lo.translate s q e e0 hq he cv v l l' hl d1 d2)
  · intro k V K hK hd
    choose V' hV using fun j => B.onto (V j)
    obtain ⟨C, t, hb⟩ := bd k V' K hK hd
    refine ⟨C, t, fun f hf => ?_⟩
    have e1 : (List.ofFn fun j => (V j, f j)) = rd s (List.ofFn fun j => (V' j, f j)) := by
      rw [rd, List.map_ofFn]; congr 1; funext j; simp [hV]
    have e2 : tests (List.ofFn fun j => (V' j, f j)) = List.ofFn f := by rw [tests, List.map_ofFn]; rfl
    rw [e1]
    exact (h' _ (by rw [e2]; exact hd f hf)).norm_le
      (ti.eventually (hb.mono fun i hi => tn.eventually (hi f hf)))
  · intro w₁ w₂ V f f' k v hv hf d1 d2
    obtain ⟨l₁, rfl⟩ := lw w₁
    obtain ⟨l₂, rfl⟩ := lw w₂
    obtain ⟨V, rfl⟩ := B.onto V
    rw [← rd_cons, ← rd_cons, ← rd_append, ← rd_append]
    rw [← rd_cons, ← rd_append, tests_rd] at d1 d2
    exact eq_of_tiny (h' _ d2) (h' _ d1) (lo.period s q e e0 hq he cv l₁ l₂ V f f' k v hv hf d1 d2)

end

theorem periodic_functional {X : Auxiliary P} {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (mass : MassZero X) (parity : LatticeParity X) (bound : PeriodicBound X)
    (limits : PeriodicLimits X) (loc : PeriodicLocal X E) (null : NullInP X) (same : SameExpansion X) :
    PeriodicFunctionalTiny X := by
  intro s e0
  have B := built l c chosen s
  obtain ⟨q, e, hq, he, cv⟩ := limits s e0
  obtain ⟨ν, hν⟩ := exists_nu B.onto cv fun l₁ l₂ V f hV hd =>
    iterLim_of_tiny (null s q e e0 hq he cv l₁ l₂ V f hV hd) (cv.words _ hd).choose_spec
  have hω := limitA words s B hq he cv.wordsA
  have h0 : IsLimit0 X s q e (omegaOf (kernelOf (E.G s) (P.limit s) B.onto)) := fun l hl => by
    have := ((mass s l hl).sub hq he).add (tiny_of_iterLim (hω l hl))
    simpa only [sub_add_sub_cancel] using this
  obtain ⟨r, r0, r1, r2⟩ := same s q e _ ν e0 B.onto hq he h0 hν
  obtain ⟨h1, h2⟩ := periodic_rules B e0 hq he parity bound loc words l.der mass null cv hν
  exact ⟨q, e, _, ν, r, hq, he, hω, hν, h1, h2, r0, r1, r2⟩

#print axioms PhysicalSector.periodic_rules
#print axioms PhysicalSector.periodic_functional
end PhysicalSector
