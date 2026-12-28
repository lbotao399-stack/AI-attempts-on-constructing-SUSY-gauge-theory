import XuGap.DottedTensor

/-!
# Applying dotted covariance to the exceptional curl and the high spins
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {p : Bool} {v w : V}

variable [MeasurableSpace Λ] {A₀ : SpinKinematics Z.action} {u y' : WeylPair}
    {n : ℕ} {D : SpinSlots 1 (n+1) →ₗ[ℂ] V}

theorem DottedTensor.exceptional {G : SpinSlots 1 (4+1) →ₗ[ℂ] V}
    (h : DottedTensor C A₀ false G) (a : A₀.alignedRays) (t : SpinSlots 1 (4+1)) :
    G t ∈ C.evenTypes 2 := by
  refine Submodule.subset_span ⟨h.parity t,1,4+1,G,?_,⟨t,rfl⟩⟩
  intro z
  have t := h.frames a z
  rw [show ((↑(4 : ℕ) : ℝ) / 2) = 2 by norm_num] at t
  exact t

theorem DottedTensor.term {k : ℕ} {G : SpinSlots 1 (2*k+3+1) →ₗ[ℂ] V}
    (h : DottedTensor C A₀ true G) (a : A₀.alignedRays) (e : v ∈ LinearMap.range G) :
    C.dottedTerm k v := by
  refine ⟨G,univ,isOpen_univ,univ_nonempty,e,fun z _ => ?_⟩
  obtain ⟨u,w,T,f,_,hf,ht⟩ := h.frames a z
  have he : ((↑(2*k+3) : ℝ) / 2) = k + 3/2 := by push_cast; ring
  rw [he] at ht
  exact ⟨u,w,T,f,hf,ht⟩

/-- Every projected weight space has a copy of the ordinary
symmetric dotted representation, with the multiplicity vector
allowed to depend on the input field. -/
def DottedFrame.copies {S : DottedSpin V WeylPair} {q : Module.End ℂ V}
    (g : DottedFrame S u q) (C : MultipletChart Z F) (A₀ : SpinKinematics Z.action) :=
  ∀ k v, ∃ G : SpinSlots 1 (2*k+3+1) →ₗ[ℂ] V,
    DottedTensor C A₀ true G ∧ g.act (S.component k v) ∈ LinearMap.range G

theorem DottedFrame.copies.terms {S : DottedSpin V WeylPair} {q : Module.End ℂ V}
    {g : DottedFrame S u q} (h : g.copies C A₀) (a : A₀.alignedRays) (v : V) :
    ∀ j, C.dottedTerm j (g.act (S.component j v)) := by
  intro j
  obtain ⟨G,c,e⟩ := h j v
  exact c.term a e

#print axioms XuGap.DottedTensor.exceptional
#print axioms XuGap.DottedTensor.term
#print axioms XuGap.DottedFrame.copies.terms

end XuGap
