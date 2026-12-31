import ChargeLimit.Radii
import ChargeLimit.CompactTests

/-! Every individual local Ward identity can be tested at one
specified pair of finite radii. All spacetime tests are still continuum
ones. This says nothing about exact symmetry at finite lattice spacing. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {V : Kinematics T} {z y w : ℂ} {J K : Current T}
  {k : Fin 4 → ℂ}

def singleAt (T : QuantumTheory) (z y : ℂ) (α : Fin 2) (n : ℕ) (u : Bool) (f : Test) :=
  δ (leftTest T z y α (innerIndex n)) (T.field (.bilinear u) f) 1

def FiniteDouble (V : Kinematics T) (J K : ℕ → Op T) (k : Fin 4 → ℂ) : Prop :=
  ∀ (n : ℕ) (l : Paper.Field) (f : Test), f ∈ supported n →
    ∀ u v, CompactWord u → CompactWord v →
      ⟪(vec V u:T.H),(doubleAt J K n l f (vec V v):T.H)⟫_ℂ =
        drift k (T.field l f) (dagger T l f) (vec V u) (vec V v)

def FiniteSingle (V : Kinematics T) (z y w : ℂ) : Prop :=
  ∀ (n : ℕ) (α : Fin 2) (u : Bool) (f : Test), f ∈ supported n →
    ∀ b d, CompactWord b → CompactWord d →
      ⟪(vec V b:T.H),(singleAt T z y α n u f (vec V d):T.H)⟫_ℂ =
        variation T w α u f (vec V b) (vec V d)

theorem finite_double_iff (V : Kinematics T) (J K : Current T) (k : Fin 4 → ℂ) :
    FiniteDouble V (J.J standard) (K.J standard) k ↔
      DoubleTest V (J.J standard) (K.J standard) k := by
  constructor
  · intro h l f hf u v hu hv
    obtain ⟨n,hn⟩ := supported.exists hf
    filter_upwards [twice_at V J K l hn] with i hi
    filter_upwards [hi] with j hj
    rw [hj]
    exact h n l f hn u v hu hv
  · intro h n l f hf u v hu hv
    obtain ⟨i,hi,ki⟩ := ((twice_at V J K l hf).and
      (h l f (supported.compact hf) u v hu hv)).exists
    obtain ⟨j,hj,kj⟩ := (hi.and ki).exists
    rw [doubleAt,← hj]
    exact kj

theorem finite_single_iff (V : Kinematics T) (c : conserved T z y) (w : ℂ) :
    FiniteSingle V z y w ↔ SingleTest V z y w := by
  have hs (n : ℕ) (α : Fin 2) (u : Bool) (f : Test) (hf : f ∈ supported n) :
      ∀ᶠ i in atTop, singleAt T z y α n u f =
        δ (leftTest T z y α i) (T.field (.bilinear u) f) 1 :=
    field_at V (direct c α) (.bilinear u) hf
  constructor
  · intro h α u f hf b d hb hd
    obtain ⟨n,hn⟩ := supported.exists hf
    filter_upwards [hs n α u f hn] with i hi
    rw [← hi]
    exact h n α u f hn b d hb hd
  · intro h n α u f hf b d hb hd
    obtain ⟨i,hi,ki⟩ := ((hs n α u f hf).and (h α u f (supported.compact hf) b d hb hd)).exists
    rw [hi]
    exact ki

structure FiniteWard (V : Kinematics T) (z y w : ℂ) : Prop where
  w_ne : w ≠ 0
  conserved : DivergenceTest V z y
  trace : Cells.trace V z y = 0
  bilinear : FiniteSingle V z y w
  mixed : ∀ α β, FiniteDouble V (leftTest T z y α) (rightTest T z y β) (mixedWeight α β)
  zero : ∀ α β, FiniteDouble V (leftTest T z y α) (leftTest T z y β) 0

lemma finite_cross_iff (V : Kinematics T) (c : conserved T z y) (α β : Fin 2) :
    FiniteDouble V (leftTest T z y α) (rightTest T z y β) (mixedWeight α β) ↔
      DoubleTest V (leftTest T z y α) (rightTest T z y β) (mixedWeight α β) := by
  have he := finite_double_iff V (direct c α) (opposite V c β) (mixedWeight α β)
  rwa [left_eq,right_eq] at he

lemma finite_pure_iff (V : Kinematics T) (c : conserved T z y) (α β : Fin 2) :
    FiniteDouble V (leftTest T z y α) (leftTest T z y β) 0 ↔
      DoubleTest V (leftTest T z y α) (leftTest T z y β) 0 := by
  have he := finite_double_iff V (direct c α) (direct c β) 0
  rwa [left_eq,left_eq] at he

theorem finite_ward_iff {W : SectorBase T} (D : WordCore W) :
    FiniteWard (kinBase W) z y w ↔ WardData (kinBase W) z y w := by
  constructor
  · intro h
    let c := (divergence_iff D).mp h.conserved
    exact ⟨h.w_ne,h.conserved,h.trace,(finite_single_iff _ c _).mp h.bilinear,
      fun α β => (finite_cross_iff (kinBase W) c α β).mp (h.mixed α β),
      fun α β => (finite_pure_iff (kinBase W) c α β).mp (h.zero α β)⟩
  · intro h
    let c := (divergence_iff D).mp h.conserved
    exact ⟨h.w_ne,h.conserved,h.trace,(finite_single_iff _ c _).mpr h.bilinear,
      fun α β => (finite_cross_iff (kinBase W) c α β).mpr (h.mixed α β),
      fun α β => (finite_pure_iff (kinBase W) c α β).mpr (h.zero α β)⟩

end ChargeLimit.Physical
