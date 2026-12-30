import MassLift.Diagonal
import MassLift.Neighborhoods

/-! Subsequences for spatially separated tests at arbitrary times. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function XuGap.CommonOS
variable {L : Type} [AddCommGroup L] [Module ℂ L] {k : ℕ}

def GoodRegion (U : Set Point) (R : Set (Point × Point)) (K : Region k) : Prop :=
  (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U) ∧ ∀ i j, i < j → K i ×ˢ K j ⊆ R

def supported (f : Tests k) : Region k := fun j => tsupport (f j)

def RegionControl (X : ArrayOf L) (G : Set L) (U : Set Point) (R : Set (Point × Point)) :
    Prop :=
  ∀ (k : ℕ) (V : Fin k → L), (∀ j, V j ∈ G) →
    ∀ K, GoodRegion (k := k) U R K → TestBounds K (fun i N => X i N k V)

def Taken (X : ArrayOf L) (p c : ℕ → ℕ) (U : Set Point) (R : Set (Point × Point)) : Prop :=
  ∀ (k : ℕ) (V : Fin k → L) (f : Tests k), GoodRegion U R (supported f) →
    Iterates (fun i N => X (p i) (c N) k V f)

variable {X : ArrayOf L} {G : Set L} {U : Set Point} {R : Set (Point × Point)}

theorem pick_regions (sep : Separate X) (hc : G.Countable) (hs : Submodule.span ℂ G = ⊤)
    (hu : IsOpen U) (hr : IsOpen R) (hb : RegionControl X G U R) :
    ∃ p c, StrictMono p ∧ StrictMono c ∧ Taken X p c U R := by
  classical
  obtain ⟨B,hB⟩ := cofinal_supports Point
  letI := hB.1.to_subtype
  letI := hc.to_subtype
  let J := Σ m : ℕ, (Fin m → G) × (Fin m → B)
  let K := fun j : J => (fun i => (j.2.2 i).val : Region j.1)
  let F := fun (j : J) i N => X i N _ (fun a => (j.2.1 a).val)
  obtain ⟨p,c,hp,hc,deal⟩ := choose_twice (fun j : J => j.1) K
    (fun j a => hB.2.1 _ (j.2.2 a).property) F
  refine ⟨p,c,hp,hc,?_⟩
  intro m V f hf
  obtain ⟨T,hT,tu,tr⟩ := thicken_finite hB hu hr _ hf.1 hf.2.1 hf.2.2
  refine by_labels (sep.both p c m f) iterates_stable hs ?_ V
  intro W
  let j : J := ⟨m,W,T⟩
  have good : GoodRegion U R (K j) :=
    ⟨fun a => hB.2.1 _ (T a).property,tu,tr⟩
  exact deal j (hb m _ (fun a => (W a).property) (K j) good)
    (fun i N g _ a t _ => sep.tests i N _ _ g a t) f hT

def thinner (X : ArrayOf L) (p c : ℕ → ℕ) : ArrayOf L :=
  fun i N => X (p i) (c N)

theorem thinner_separate (h : Separate X) (p c : ℕ → ℕ) : Separate (thinner X p c) :=
  ⟨fun i N => h.labels (p i) (c N), fun i N => h.tests (p i) (c N)⟩

omit [AddCommGroup L] [Module ℂ L] in
theorem RegionControl.thin (b : RegionControl X G U R) {p c : ℕ → ℕ}
    (hp : StrictMono p) (hc : StrictMono c) : RegionControl (thinner X p c) G U R :=
  fun k V hV K hK => (b k V hV K hK).along hp hc

omit [AddCommGroup L] [Module ℂ L] in
theorem Taken.thin {p c u v : ℕ → ℕ} (h : Taken X p c U R)
    (hu : StrictMono u) (hv : StrictMono v) : Taken X (p ∘ u) (c ∘ v) U R := by
  intro m V f hf
  obtain ⟨a,ha,b,hb⟩ := h m V f hf
  exact ⟨a ∘ u, (hu.tendsto_atTop.eventually ha).mono fun _ hi =>
    hi.comp hv.tendsto_atTop, b, hb.comp hu.tendsto_atTop⟩

#print axioms MassLift.GoodRegion
#print axioms MassLift.supported
#print axioms MassLift.RegionControl
#print axioms MassLift.Taken
#print axioms MassLift.pick_regions
#print axioms MassLift.thinner
#print axioms MassLift.thinner_separate
#print axioms MassLift.RegionControl.thin
#print axioms MassLift.Taken.thin

end MassLift
end
