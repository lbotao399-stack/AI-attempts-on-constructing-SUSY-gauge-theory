import SelectedSector.OrderedWard

/-! The same common scalar measurements suffice for the selected
stress normalization. The countably many radii and words are fixed
before the exceptional set is discarded. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution (Bool × W)}
    {R : Roster C T G}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
variable (A : Catalogue W) (b : Tags F Q bar)

include b in
/-- An alternative with weak convergence for each individual word
pair. No joint rate is required. -/
theorem Roster.singleRadius.of_limit (j : HookIdx) (p : Bool) (w : W)
    (f : OriginalRealCompactTest)
    (hc : ∀ i, ∃ n : ℕ, tsupport f.val ⊆ localCone n ∧ R.triple J j n p w f (C.r i))
    (hl : ∀ i t, Tendsto (fun n => ⟪value F (C.r t),
      (J.defect F j n (p,w) f.val (F.word (words F (C.r i))):H)⟫_ℂ) atTop (𝓝 0)) :
    R.singleRadius J j p w f := by
  intro i
  obtain ⟨n,hn,hr⟩ := hc i
  refine ⟨n,hn,hr,fun t => ?_⟩
  apply tendsto_nhds_unique _ (hl i t)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [J.stable b j _ _ f.property.1 hn hm]

include b in
theorem Roster.singleRadius.fiber {j : HookIdx} {p : Bool} {w : W} {f : OriginalRealCompactTest}
    (h : R.singleRadius J j p w f) :
    ∀ᵐ k ∂C.ν, Eligible C (T k) (G k) → (∀ i, CoreAdjoint ((G k).raisedP i)
      ((G k).raisedP i)) → ∀ _ : Tags (G k) Q bar, J.once (G k) j (p,w) f.val := by
  filter_upwards [ae_all_iff.2 (h.column b)] with k hk
  intro he hp B
  obtain ⟨m,hm⟩ := (cover f.val f.property.1).exists
  refine ⟨m,hm.trans cone_inside,?_⟩
  obtain ⟨U,hU⟩ := J.back j m (hp j)
  obtain ⟨D,hD⟩ := (show CoreAdjoint _ _ from ((G k).smear (p,w) f.val).formal).probe hU
  exact dense_adjoint hD (fun i => (G k).word (words (G k) (C.r i))) he.dense
    (fun i => hk i B m (hm.trans cone_inside))

def Roster.stress (R : Roster C T G) (J : Current Q bar s) (A : Catalogue W) : Prop :=
  ∀ j p i m k, R.singleRadius J j p (A.label i) (center (A.q m) k)

include b in
theorem Roster.stress.selected (h : R.stress J A) :
    ∀ᵐ k ∂C.ν, Eligible C (T k) (G k) → (∀ i, CoreAdjoint ((G k).raisedP i)
      ((G k).raisedP i)) → ∀ B : Tags (G k) Q bar, A.covers B → J.calibrated (G k) := by
  have he := ae_all_iff.2 (fun j => ae_all_iff.2 (fun p => ae_all_iff.2 (fun i =>
    ae_all_iff.2 (fun m => ae_all_iff.2 (fun r => (h j p i m r).fiber b)))))
  filter_upwards [he] with k hk
  intro e hp B hb
  exact A.calibrate J B hb (fun j p i m r => hk j p i m r e hp B) hp

#print axioms XuGap.SelectedSector.Roster.singleRadius.of_limit
#print axioms XuGap.SelectedSector.Roster.singleRadius.fiber
#print axioms XuGap.SelectedSector.Roster.stress
#print axioms XuGap.SelectedSector.Roster.stress.selected
end XuGap.SelectedSector
