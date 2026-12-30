import SelectedSector.VacuumTests
import SelectedSector.CommonWard
import SelectedSector.Selection

/-! An explicit countable list before selection. It includes the
empty word, one scalar, the compact and fundamental families, the
actual grid differences and exactly three wall words per test. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2000000


variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {J : Current Q bar s} {D : Catalogue W} {a : OriginalRealCompactTest}
    {extra : ℕ → List (ActualGroundAtom F)}

def wallNumber (f : OriginalRealCompactTest) : ℕ :=
  (cover f.val f.property.1).exists.choose

theorem wallNumber_spec (f : OriginalRealCompactTest) :
    tsupport f.val ⊆ localCone (wallNumber f) :=
  (cover f.val f.property.1).exists.choose_spec.trans cone_inside

abbrev InputWord :=
  Unit ⊕ Unit ⊕ ℕ ⊕ ℕ ⊕ (Σ n : ℕ, ℕ × ActualGridIndex n × ActualGridIndex n) ⊕
    HookIdx × Bool × ℕ × ℕ × ℕ × ℕ × Fin 3

def required (C : Common S F Λ) (J : Current Q bar s) (D : Catalogue W)
    (a : OriginalRealCompactTest) (extra : ℕ → List (ActualGroundAtom F)) :
    InputWord → List (ActualGroundAtom F)
  | .inl _ => []
  | .inr (.inl _) => [realAtom F false s a]
  | .inr (.inr (.inl i)) => C.r i
  | .inr (.inr (.inr (.inl i))) => extra i
  | .inr (.inr (.inr (.inr (.inl ⟨n,i,j,k⟩)))) =>
    (C.r i).map fun e => e.shift (jointVector (difference n j k))
  | .inr (.inr (.inr (.inr (.inr (j,p,i,m,k,t,o))))) =>
    let f := center (D.q m) k
    let wall := wallAtom J F j (wallNumber f)
    let x := realAtom F p (D.label i) f
    if o = 0 then wall :: x :: C.r t
    else if o = 1 then x :: wall :: C.r t
    else realAtom F p (upper Q bar j (D.label i)) f :: C.r t

theorem input_countable : ∃ e : ℕ → InputWord, e 0 = .inl () ∧ Function.Surjective e := by
  obtain ⟨f,hf⟩ := exists_surjective_nat InputWord
  refine ⟨fun n => Nat.casesOn n (.inl ()) f,rfl,fun x => ?_⟩
  obtain ⟨n,rfl⟩ := hf x
  exact ⟨n+1,rfl⟩

variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution (Bool × W)} {A : Cells Λ}

structure WordTests (C : Common S F Λ) (G : ∀ l, ContinuumFields (T l).resolution (Bool × W))
    (A : Cells Λ) (J : Current Q bar s) (D : Catalogue W)
    (a : OriginalRealCompactTest) (extra : ℕ → List (ActualGroundAtom F)) : Prop where
  star : ∀ᵐ l ∂C.ν, (G l).conjugate = F.conjugate
  dense : ∀ᵐ l ∂C.ν, Dense (↑(Submodule.span ℂ
    (range (fun i => value (G l) (extra i)))) : Set (K l))
  probes : ∀ i j, VacuumTests C G A (required C J D a extra i) (required C J D a extra j)

theorem WordTests.register (h : WordTests C G A J D a extra) :
    ∃ R : Roster C T G, ∀ i, R.contains (required C J D a extra i) := by
  obtain ⟨e,h0,hf⟩ := input_countable
  let p := required C J D a extra ∘ e
  have ht : ∀ᵐ l ∂C.ν, Dense (↑(Submodule.span ℂ
      (range (fun i => value (G l) (p i)))) : Set (K l)) := by
    filter_upwards [h.dense] with l hl
    apply hl.mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hf (.inr (.inr (.inr (.inl i))))
    exact ⟨j,congrArg (value (G l)) (show p j = extra i by unfold p; rw [Function.comp_apply,hj]; rfl)⟩
  refine ⟨testedRoster C G A p (by unfold p; rw [Function.comp_apply,h0]; rfl)
    h.star (fun i j => h.probes (e i) (e j)) ht,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := hf i
  exact ⟨n,rfl,Eventually.of_forall fun _ => rfl⟩

#print axioms XuGap.SelectedSector.wallNumber
#print axioms XuGap.SelectedSector.wallNumber_spec
#print axioms XuGap.SelectedSector.InputWord
#print axioms XuGap.SelectedSector.required
#print axioms XuGap.SelectedSector.input_countable
#print axioms XuGap.SelectedSector.WordTests
#print axioms XuGap.SelectedSector.WordTests.register
end XuGap.SelectedSector
