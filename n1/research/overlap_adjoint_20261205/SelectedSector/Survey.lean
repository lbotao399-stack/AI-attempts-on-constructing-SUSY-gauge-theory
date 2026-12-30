import SelectedSector.HeatRoster
import SelectedSector.WeakWall

/-! The original common heat law yields all required compact words.
The central measure and the particular scalar test remain fixed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}

variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

structure Survey (R : Bundle D X C) (J₀ : Current Q bar s) (Z : Catalogue W)
    (a : OriginalRealCompactTest) (extra : ℕ → List (ActualGroundAtom F)) : Prop where
  sample : Sample R.roster
  scalar : R.roster.carries (single F (false,s) a) (fun l => single (R.raw l).fields (false,s) a)
  stress : R.roster.stress J₀ Z
  further : ∀ i, R.roster.contains (extra i)

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

theorem Heat.survey (D : Heat F L I J) (B : Tags F Q bar) (w : WeakWall C J₀ Z)
    (a : OriginalRealCompactTest) (extra : ℕ → List (ActualGroundAtom F)) :
    ∃ X : ℕ → ActualGroundAtom F, ∃ R : Bundle D X C, Survey R J₀ Z a extra := by
  obtain ⟨e,_,hf⟩ := input_countable
  obtain ⟨X,R,hR⟩ := D.register C B.K (required C J₀ Z a extra ∘ e) (realAtom F false s a)
  have hr (i : InputWord) : R.roster.contains (required C J₀ Z a extra i) := by
    obtain ⟨n,rfl⟩ := hf i
    exact hR n
  refine ⟨X,R,⟨fun i => hr (.inr (.inr (.inl i))),fun i n j k => ?_⟩,?_,?_,
    fun i => hr (.inr (.inr (.inr (.inl i))))⟩
  · exact hr (.inr (.inr (.inr (.inr (.inl ⟨n,i,j,k⟩)))))
  · have hs : R.roster.contains ([⟨(false,s),a.val,a.property.1⟩] : List (ActualGroundAtom F)) :=
      hr (.inr (.inl ()))
    simpa only [Roster.contains,single_word] using hs
  · intro j p i m k t
    let f := center (Z.q m) k
    refine ⟨wallNumber f,wallNumber_spec f,?_,fun b => w.exact B j p i m k t b⟩
    have hh (o : Fin 3) := hr (.inr (.inr (.inr (.inr (.inr (j,p,i,m,k,t,o))))))
    exact ⟨hh 0,hh 1,hh 2⟩

#print axioms XuGap.SelectedSector.Survey
#print axioms XuGap.SelectedSector.Heat.survey
end XuGap.SelectedSector
