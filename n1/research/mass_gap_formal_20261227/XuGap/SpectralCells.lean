import XuGap.MomentumMesh
import XuGap.ScaledWaves

/-!
# Step translations on a spectral band

Use a measurable disjoint partition before testing any operator.
The finite sums are contractions, even with arbitrarily many cells.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem BoundedSymbol.plus {f g : FourMomentum → ℂ} (h : BoundedSymbol f)
    (k : BoundedSymbol g) : BoundedSymbol (fun p => f p + g p) := by
  obtain ⟨a,ha⟩ := h.2
  obtain ⟨b,hb⟩ := k.2
  exact ⟨h.1.add k.1,a+b,fun p => (norm_add_le _ _).trans (add_le_add (ha p) (hb p))⟩

theorem JointSpectrum.sum_read (s : Finset ι) (f : ι → FourMomentum → ℂ)
    (h : ∀ i, BoundedSymbol (f i)) :
    BoundedSymbol (fun p => ∑ i ∈ s, f i p) ∧
      S.read (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, S.read (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨measurable_const,0,fun _ => norm_zero.le⟩,S.zero⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hh := (h i).plus ih.1
    refine ⟨hh,?_⟩
    have hs := S.sub hh ih.1
    simp only [add_sub_cancel_right] at hs
    rw [← ih.2,← sub_eq_iff_eq_add]
    exact hs.symm

variable (q : SimpleFunc FourMomentum FourMomentum) (E : ℝ) (x : Momentum)
def cellSymbol (p : FourMomentum) (t : FourMomentum) :=
  spectralEvent (q ⁻¹' {p}) t * energySymbol E t

theorem cell_bounded (p : FourMomentum) : BoundedSymbol (cellSymbol q E p) :=
  (spectralEvent_bounded (q.measurableSet_fiber p)).product (energySymbol_bounded E)

def stepSymbol (p : FourMomentum) :=
  translationWave (splitPosition x) (q p) * energySymbol E p

theorem step_norm (p : FourMomentum) : ‖stepSymbol q E x p‖ ≤ 1 := by
  rw [stepSymbol,norm_mul,translationWave_norm,one_mul]
  exact energySymbol_unit _ _

theorem step_bounded : BoundedSymbol (stepSymbol q E x) :=
  ⟨((translationWave_bounded _).1.comp q.measurable).mul (energySymbol_bounded E).1,
    1, step_norm q E x⟩

def JointSpectrum.stepWave := S.read (stepSymbol q E x)

theorem JointSpectrum.step_contract : ‖S.stepWave q E x‖ ≤ 1 :=
  S.cost (step_bounded q E x) _ (step_norm q E x)

theorem JointSpectrum.step_expand : S.stepWave q E x =
    ∑ i : q.range, translationWave (splitPosition x) i • S.read (cellSymbol q E i) := by
  classical
  let z := translationWave (splitPosition x)
  let u (i : q.range) (p : FourMomentum) := z i * cellSymbol q E i p
  have hu (i : q.range) : BoundedSymbol (u i) :=
    BoundedSymbol.product (f := fun _ => z i) ⟨measurable_const,1,fun _ =>
      (translationWave_norm _ _).le⟩ (cell_bounded _ _ _)
  have he : stepSymbol q E x = fun p => ∑ i : q.range, u i p := by
    funext p
    let i : q.range := ⟨q p,q.mem_range_self p⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [i,u,z,cellSymbol,spectralEvent,stepSymbol]
    · intro j _ hj
      have h : q p ≠ j.val := fun h => hj (Subtype.ext h.symm)
      simp [u,cellSymbol,spectralEvent,h]
  rw [JointSpectrum.stepWave,he,(S.sum_read _ _ hu).2]
  exact Finset.sum_congr rfl (fun i _ => S.scale (z i) (cell_bounded q E i))

#print axioms XuGap.BoundedSymbol.plus
#print axioms XuGap.JointSpectrum.sum_read
#print axioms XuGap.cell_bounded
#print axioms XuGap.step_norm
#print axioms XuGap.step_bounded
#print axioms XuGap.JointSpectrum.step_contract
#print axioms XuGap.JointSpectrum.step_expand

end XuGap
