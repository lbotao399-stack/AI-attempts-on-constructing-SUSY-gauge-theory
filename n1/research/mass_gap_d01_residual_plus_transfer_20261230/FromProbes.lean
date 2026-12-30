import MassLift.Scaled

/-! Bound the six running coefficients from a proposed witness at either mass. -/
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

def Fits (R : Renormalization tr) (X : Auxiliary P) (s : Selection P.R) : Prop :=
  ∃ (x : Indices → Coords) (B : ℝ), ∀ᶠ t in stages,
    ‖x t‖ ≤ B ∧ table R s.p s.c t (chart (x t)) = desired X s.p s.c t

theorem fits_by_probes (R : Renormalization tr) (fr : FieldNodes.FreeLimit P E)
    (h : ∀ (j : Probe) (V : Third),
      Tendsto (fun t : Indices => back R (s.p t.1) (s.c t.2) j V.val) stages (𝓝 (detector s j V)))
    (Y : ℕ → ℕ → Probe → ℂ)
    (b : ∀ j, boundedArray (fun i N => Y (s.p i) (s.c N) j))
    (e : ∀ i N (V : Third), leading R i N V = goal X i N →
      ∀ j, back R i N j V.val = Y i N j) : Fits R X s := by
  let A (t : Indices) (j : Probe) := back R (s.p t.1) (s.c t.2) j ∘ₗ (Label.dim 6).subtype
  obtain ⟨x,B,-,hx⟩ := match_by_probes basis A (detector s) h (separates fr s)
    (b := fun t => Y (s.p t.1) (s.c t.2)) b (table R s.p s.c) (desired X s.p s.c)
    (fun t V hv j => back_kernel R _ _ V hv j) (fun t V hv j => e _ _ V hv j)
  exact ⟨x,B,hx.mono fun _ ht => ⟨ht.2.2,ht.2.1⟩⟩

theorem boundedArray.of_tiny {F G : ℕ → ℕ → ℂ}
    (b : boundedArray G) (h : Tiny fun i N => F i N - G i N) : boundedArray F := by
  obtain ⟨C,hC⟩ := b
  refine ⟨1+C,?_⟩
  filter_upwards [h 1 one_pos,hC] with i hi a
  filter_upwards [hi,a] with N hn k
  simpa only [sub_add_cancel] using
    (norm_add_le (F i N - G i N) (G i N)).trans (add_le_add hn.le k)

theorem fits_positive (b : FixedReadings P) (fr : FieldNodes.FreeLimit P E)
    (hV : PlusInA X s V) : Fits P.R X s := by
  refine fits_by_probes P.R fr (fun j W => tested s j W.val) (source X) ?_ back_goal
  intro j
  have h : IterLim (fun i N => insertA X j.g [(j.W,j.f)] (s.p i) (s.c N) -
      corrA P.R (s.p i) (s.c N) [(V,j.g),(j.W,j.f)]) 0 :=
    hV j.g [(j.W,j.f)] (probe_reverse j)
  have k := tiny_of_iterLim h
  simp only [swapA,sub_zero] at k
  exact (b s [(V,j.g),(j.W,j.f)] (probe_reverse j)).of_tiny k

theorem fits_zero (b : FixedReadings P) (fr : FieldNodes.FreeLimit P E)
    (o : Ordinary X s) (hV : PlusIn0 X s V) : Fits (atZero X) X s := by
  refine fits_by_probes (atZero X) fr (measured0 o) (source0 X) ?_
    (fun i N W e j => zero_back i N j W e)
  intro j
  have h : Tiny fun i N => insert0 X j.g [(j.W,j.f)] (s.p i) (s.c N) -
      corr0 X (s.p i) (s.c N) [(V,j.g),(j.W,j.f)] :=
    hV j.g [(j.W,j.f)] (probe_reverse j)
  simp only [swap0] at h
  have k := (b s [(V,j.g),(j.W,j.f)] (probe_reverse j)).of_tiny
    (o [(V,j.g),(j.W,j.f)] (probe_reverse j))
  exact k.of_tiny h

#print axioms MassLift.Fits
#print axioms MassLift.fits_by_probes
#print axioms MassLift.boundedArray.of_tiny
#print axioms MassLift.fits_positive
#print axioms MassLift.fits_zero

end MassLift
end
