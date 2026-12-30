import SelectedSector.RequiredWords
import SelectedSector.Anchor

/-! Cofinal weak tests are taken only in the common state, separately
for each original bra and ket. Stability fixes the value at one
integer wall before passing to any selected sector. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2600000


variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {J : Current Q bar s} {D : Catalogue W} {a : OriginalRealCompactTest}
    {extra : ℕ → List (ActualGroundAtom F)}
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution (Bool × W)} {A : Cells Λ}

def WeakWall (C : Common S F Λ) (J : Current Q bar s) (D : Catalogue W) : Prop :=
  ∀ j p i m k t b, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
    ‖⟪value F (C.r b),(J.defect F j n (p,D.label i) (center (D.q m) k).val
      (F.word (words F (C.r t))):H)⟫_ℂ‖ < ε

theorem WeakWall.exact (h : WeakWall C J D) (B : Tags F Q bar)
    (j : HookIdx) (p : Bool) (i m k t b : ℕ) :
    let f := center (D.q m) k
    ⟪value F (C.r b),(J.defect F j (wallNumber f) (p,D.label i) f.val
      (F.word (words F (C.r t))):H)⟫_ℂ = 0 := by
  intro f
  by_contra e
  obtain ⟨n,hn,hl⟩ := h j p i m k t b _ (norm_pos_iff.mpr e) (wallNumber f)
  rw [←J.stable B j _ f.val f.property.1 (wallNumber_spec f) hn] at hl
  exact (lt_irrefl _) hl

theorem WordTests.supply (h : WordTests C G A J D a extra)
    (hw : WeakWall C J D) (B : Tags F Q bar) :
    ∃ R : Roster C T G, Sample R ∧
      R.carries (single F (false,s) a) (fun l => single (G l) (false,s) a) ∧
      R.stress J D := by
  obtain ⟨R,hr⟩ := h.register
  refine ⟨R,⟨fun i => hr (.inr (.inr (.inl i))),fun i n j k => ?_⟩,?_,?_⟩
  · exact hr (.inr (.inr (.inr (.inr (.inl ⟨n,i,j,k⟩)))))
  · have hs : R.contains ([⟨(false,s),a.val,a.property.1⟩] : List (ActualGroundAtom F)) :=
      hr (.inr (.inl ()))
    simpa only [Roster.contains,single_word] using hs
  · intro j p i m k t
    let f := center (D.q m) k
    refine ⟨wallNumber f,wallNumber_spec f,?_,fun b => hw.exact B j p i m k t b⟩
    have hh (o : Fin 3) := hr (.inr (.inr (.inr (.inr (.inr (j,p,i,m,k,t,o))))))
    exact ⟨hh 0,hh 1,hh 2⟩

#print axioms XuGap.SelectedSector.WeakWall
#print axioms XuGap.SelectedSector.WeakWall.exact
#print axioms XuGap.SelectedSector.WordTests.supply
end XuGap.SelectedSector
