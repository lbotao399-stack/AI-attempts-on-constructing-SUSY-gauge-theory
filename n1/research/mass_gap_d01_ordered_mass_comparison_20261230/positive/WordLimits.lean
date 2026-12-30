import PositiveMass.Reconstruction
import LatticeDag.Ordered.Large

/-! The complete separated-word limits agree, including further selections and both current orders. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {L : Selection S → Mixture} {R' : Renormalization tr} {S' : Renormalization tr'}
variable {q e : ℕ → ℕ}

theorem Uniform.iter (u : Uniform F H) (w : Word) (s : Selection R)
    (q : ℕ → ℕ) (he : StrictMono e) (c : ℂ) :
    Xi.IterLim (fun i N => F (s.p (q i)) (s.c (e N)) w) c ↔
      Xi.IterLim (fun i N => H (s.p (q i)) (s.c (e N)) w) c :=
  iterLim_iff (Eventually.of_forall fun i =>
    (u.limit w (s.p (q i))).comp (s.hc.comp he).tendsto_atTop)

theorem aligned (u : Uniform (Xi.corrA R) (Xi.corrA S)) (L : Selection S → Mixture)
    (s : Selection R) (q : ℕ → ℕ) (he : StrictMono e)
    (ω : Xi.Word ((rebuild u L).limit s).T.L → ℂ) :
    Xi.IsLimitA (P := rebuild u L) s q e ω ↔
      Xi.IsLimitA (P := keep S L) (selections u.corr s) q e ω :=
  forall₂_congr fun w _ => u.iter w s q he _

theorem aligned_ordered (u : Uniform (Xi.corrA R) (Xi.corrA S))
    (ho : Uniform (corrAO R') (corrAO S')) (L : Selection S → Mixture)
    (s : Selection R) (q : ℕ → ℕ) (he : StrictMono e)
    (ω : Xi.Word ((rebuild u L).limit s).T.L → ℂ) :
    IsLimitAO (P := rebuild u L) s R' q e ω ↔
      IsLimitAO (P := keep S L) (selections u.corr s) S' q e ω :=
  forall₂_congr fun w _ => ho.iter w s q he _

theorem symmetry (u : Uniform (Xi.corrA R) (Xi.corrA S)) (h : Xi.EuclideanSymmetry (keep S L)) :
    Xi.EuclideanSymmetry (rebuild u L) := by
  intro s hE
  obtain ⟨ch,hch⟩ := h (selections u.corr s) hE
  exact ⟨ch,fun q e ω hq he hω => hch q e ω hq he ((aligned u L s q he ω).mp hω)⟩

#print axioms PositiveMass.Uniform.iter
#print axioms PositiveMass.aligned
#print axioms PositiveMass.aligned_ordered
#print axioms PositiveMass.symmetry

end PositiveMass
end
