import SelectedSector.Calibration
import SelectedSector.Three

/-! The actual three compact words. A common one-radius relation
transfers without normalizing by the probability of a singleton. -/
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
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

def wallAtom (F : ContinuumFields S.resolution (Bool × W)) (j : HookIdx) (n : ℕ) :
    ActualGroundAtom F :=
  ⟨J.source j,realSpaceTest _ (fixedProfile_compact (by simp : 1 ≤ (n:ℝ)+1)),
    realSpaceTest_compact _ _⟩

def realAtom (F : ContinuumFields S.resolution (Bool × W)) (p : Bool)
    (w : W) (f : OriginalRealCompactTest) : ActualGroundAtom F :=
  ⟨(p,w),f.val,f.property.1⟩

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {V : JointSpectrum Y} (D : ContinuumFields V.resolution (Bool × W))

theorem ordered_read (B : Tags D Q bar) (j : HookIdx) (n : ℕ)
    (p : Bool) (w : W) (f : OriginalRealCompactTest) (l : List (ActualGroundAtom F)) :
    (J.defect D j n (p,w) f.val (D.word (words D l)):Y) =
      Complex.I • (value D (wallAtom J F j n :: realAtom F p w f :: l) -
        value D (realAtom F p w f :: wallAtom J F j n :: l)) -
        value D (realAtom F p (upper Q bar j w) f :: l) := by
  rw [B.ordered J,J.wall_read]
  rfl

def Roster.contains (R : Roster C T G) (l : List (ActualGroundAtom F)) : Prop :=
  R.carries (value F l) (fun k => value (G k) l)

def Roster.triple (R : Roster C T G) (j : HookIdx) (n : ℕ)
    (p : Bool) (w : W) (f : OriginalRealCompactTest) (l : List (ActualGroundAtom F)) : Prop :=
  R.contains (wallAtom J F j n :: realAtom F p w f :: l) ∧
  R.contains (realAtom F p w f :: wallAtom J F j n :: l) ∧
  R.contains (realAtom F p (upper Q bar j w) f :: l)

variable {J}

theorem Roster.triple.transfer {j : HookIdx} {n : ℕ}
    {p : Bool} {w : W} {f : OriginalRealCompactTest} {l : List (ActualGroundAtom F)}
    (h : R.triple J j n p w f l) (b : Tags F Q bar)
    (e : J.defect F j n (p,w) f.val (F.word (words F l)) = 0) :
    ∀ᵐ k ∂C.ν, ∀ _ : Tags (G k) Q bar,
      J.defect (G k) j n (p,w) f.val ((G k).word (words (G k) l)) = 0 := by
  have a := congrArg Subtype.val e
  rw [ordered_read J F b,Submodule.coe_zero] at a
  obtain ⟨r,t,u⟩ := h
  unfold Roster.contains at r t u
  filter_upwards [r.three t u Complex.I a] with k hk
  intro B
  apply Subtype.ext
  rw [ordered_read J (G k) B,Submodule.coe_zero]
  exact hk

/-- A scalar test against each original compact bra. The chosen
integer may depend on the full ket and compact probe. -/
def Roster.singleRadius (R : Roster C T G) (J : Current Q bar s) (j : HookIdx)
    (p : Bool) (w : W) (f : OriginalRealCompactTest) : Prop :=
  ∀ i, ∃ n : ℕ, tsupport f.val ⊆ localCone n ∧ R.triple J j n p w f (C.r i) ∧
    ∀ t, ⟪value F (C.r t),(J.defect F j n (p,w) f.val (F.word (words F (C.r i))):H)⟫_ℂ = 0

theorem Roster.singleRadius.column {j : HookIdx} {p : Bool} {w : W} {f : OriginalRealCompactTest}
    (h : R.singleRadius J j p w f) (b : Tags F Q bar) (i : ℕ) :
    ∀ᵐ k ∂C.ν, ∀ _ : Tags (G k) Q bar, ∀ m : ℕ, tsupport f.val ⊆ localCone m →
      J.defect (G k) j m (p,w) f.val ((G k).word (words (G k) (C.r i))) = 0 := by
  obtain ⟨n,hn,hr,hz⟩ := h i
  have e := dense_detect _ C.dense _ hz
  filter_upwards [hr.transfer b (Subtype.ext e)] with k hk
  intro B m hm
  rcases le_total n m with a|a
  · rw [←J.stable B j _ f.val f.property.1 hn a]
    exact hk B
  · rw [J.stable B j _ f.val f.property.1 hm a]
    exact hk B

#print axioms XuGap.SelectedSector.wallAtom
#print axioms XuGap.SelectedSector.realAtom
#print axioms XuGap.SelectedSector.ordered_read
#print axioms XuGap.SelectedSector.Roster.contains
#print axioms XuGap.SelectedSector.Roster.triple
#print axioms XuGap.SelectedSector.Roster.triple.transfer
#print axioms XuGap.SelectedSector.Roster.singleRadius
#print axioms XuGap.SelectedSector.Roster.singleRadius.column
end XuGap.SelectedSector
