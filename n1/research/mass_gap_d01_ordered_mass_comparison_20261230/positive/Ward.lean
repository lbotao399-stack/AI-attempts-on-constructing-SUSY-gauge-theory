import PositiveMass.WordLimits

/-! Transport the original Ward and separation leaves without a second reconstruction. -/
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

theorem ward (u : Uniform (Xi.corrA R) (Xi.corrA S)) (h : Xi.EuclideanWard (keep S L)) :
    Xi.EuclideanWard (rebuild u L) :=
  fun s hon hE q e ω hq he hω =>
    h (selections u.corr s) hon hE q e ω hq he ((aligned u L s q he ω).mp hω)

theorem ordered_ward (u : Uniform (Xi.corrA R) (Xi.corrA S))
    (ho : Uniform (corrAO R') (corrAO S')) (h : EuclideanWardO (keep S L) S') :
    EuclideanWardO (rebuild u L) R' :=
  fun s hon hE q e ω hq he hω =>
    h (selections u.corr s) hon hE q e ω hq he ((aligned_ordered u ho L s q he ω).mp hω)

def euclid (u : Uniform (Xi.corrA R) (Xi.corrA S)) (E : FieldNodes.Euclid (keep S L)) :
    FieldNodes.Euclid (rebuild u L) :=
  ⟨fun s => E.o (selections u.corr s),fun s => E.G (selections u.corr s)⟩

theorem Uniform.tiny (u : Uniform F H) (s : Selection R) (w : Word) :
    Xi.Tiny (fun i N => F (s.p i) (s.c N) w - H (s.p i) (s.c N) w) :=
  tiny_of_tendsto (Eventually.of_forall fun i => (u.limit w (s.p i)).comp s.hc.tendsto_atTop)

theorem separated (u : Uniform (Xi.corrA R) (Xi.corrA S)) {E : FieldNodes.Euclid (keep S L)}
    (h : Xi.SeparatedWords (keep S L) E) :
    Xi.SeparatedWords (rebuild u L) (euclid u E) := by
  intro s k V f hf
  have he := u.tiny s (List.ofFn fun j => (V j,f j))
  simp only [LatticeDag.Xi.corrA_ofFn] at he
  refine (he.add (h (selections u.corr s) k V f hf)).congr fun i N => ?_
  exact sub_add_sub_cancel _ _ _

theorem ordered_separated (u : Uniform (Xi.corrA R) (Xi.corrA S))
    (ho : Uniform (corrAO R') (corrAO S')) {E : FieldNodes.Euclid (keep S L)}
    (h : SeparatedWordsO (keep S L) S' E) :
    SeparatedWordsO (rebuild u L) R' (euclid u E) := by
  intro s k V f hf
  have he := ho.tiny s (List.ofFn fun j => (V j,f j))
  refine (he.add (h (selections u.corr s) k V f hf)).congr fun i N => ?_
  exact sub_add_sub_cancel _ _ _

#print axioms PositiveMass.ward
#print axioms PositiveMass.ordered_ward
#print axioms PositiveMass.euclid
#print axioms PositiveMass.Uniform.tiny
#print axioms PositiveMass.separated
#print axioms PositiveMass.ordered_separated

end PositiveMass
end
