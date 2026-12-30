import MassLift.SlotTransfer

/-! Equivalence of the two iterated-limit assertions with no named plus hypothesis. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
variable {E : FieldNodes.Euclid P} {u : ℕ → ℕ → ℝ}
variable {s : Selection P.R} {V : Label}

theorem ScaledTop.fit (h : ScaledTop X u) (hu : Unity u)
    (fit : Fits (atZero X) X s) : Fits P.R X s := by
  obtain ⟨x,B,hx⟩ := fit
  have hv : Tendsto (selectedUnit s u) stages (𝓝 1) :=
    Filter.Tendsto.curry (f := fun i N => selectedUnit s u (i,N)) (hu.selected s)
  obtain ⟨C,hC⟩ := eventually_bounded (hv.inv₀ one_ne_zero)
  refine ⟨fun t => (selectedUnit s u t)⁻¹ • x t,C*B,?_⟩
  filter_upwards [hx,hC,h.transfer s,hv.eventually (eventually_ne_nhds one_ne_zero)]
    with t ht hc e ne
  constructor
  · rw [norm_smul]
    exact mul_le_mul hc ht.1 (norm_nonneg _) ((norm_nonneg _).trans hc)
  · rw [← e,smul_inv_smul₀ ne]
    exact ht.2

/-- The stronger zero-mass statement parallels PlusInA, including an
actual cutoff limit of each difference at each sufficiently late period. -/
def StrongZero (X : Auxiliary P) (s : Selection P.R) (V : Label) : Prop :=
  ∀ (f : Test) (w : Word), SepA (f :: tests w) →
    IterLim (fun i N => insert0 X f w (s.p i) (s.c N) -
      corr0 X (s.p i) (s.c N) ((V,f) :: w)) 0

theorem StrongZero.weak (h : StrongZero X s V) : PlusIn0 X s V := by
  intro f w a
  have k := tiny_of_iterLim (h f w a)
  simp only [sub_zero] at k
  exact k

theorem Aligned.plus_iff (a : Aligned X D) (b : FixedReadings P)
    (top : ScaledTop X u) (hu : Unity u) (fr : FieldNodes.FreeLimit P E) :
    PlusInA X s V ↔ StrongZero X s V := by
  refine ⟨a.slot_plus b top hu fr s V,?_⟩
  intro hv f w h
  have fit := top.fit hu (fits_zero b fr (a.words s) hv.weak)
  have i := a.slot_insert b top hu s fit f w h
  have v := (a.late (l := (V,f) :: w) h).select s.hp s.hc
  change IterLim (fun j N => insertA X f w (s.p j) (s.c N) -
    corrA P.R (s.p j) (s.c N) ((V,f) :: w)) 0
  apply lift_limit _ (hv f w h)
  apply (v.sub i).congr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by ring

theorem Aligned.scaled_mass (a : Aligned X D) (b : FixedReadings P)
    (top : ScaledTop X u) (hu : Unity u) (fr : FieldNodes.FreeLimit P E) :
    MassZero X where
  words := a.words
  plus _ _ hV := ((a.plus_iff b top hu fr).mp hV).weak

#print axioms MassLift.ScaledTop.fit
#print axioms MassLift.StrongZero
#print axioms MassLift.StrongZero.weak
#print axioms MassLift.Aligned.plus_iff
#print axioms MassLift.Aligned.scaled_mass

end MassLift
end
