import OrderedMass.Span

/-! A uniform period-independent renormalization obtained by delaying whole linear maps. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap Filter Topology
variable {tr : Trajectory} {i j n : ℕ} {ε σ : ℝ} {γ : List (Fin 4)} {l : List Factor}
variable {F : Correction} {V W : Label}
variable {T : ℕ → ℕ} {S : Renormalization tr}

def delay (T : ℕ → ℕ) (S : Renormalization tr) (F : Correction) : Correction :=
  fun i N => if T i ≤ N then F i N else S.ren i N

theorem late_size (h : LocalBounds tr F) (hT : ∀ i, cutoff h i ≤ T i)
    (hV : V ∈ basisSet n) (hi : n ≤ i) (hg : γ.length ≤ i) (hl : wordWeight l ≤ i)
    (he : tolerance i ≤ ε) (N : ℕ) (hN : T i ≤ N) :
    size F i N V γ l ≤ cost tr n γ l ε N := by
  have hA := beyond h i N ((hT i).trans hN)
  exact (hA.2.2 n hi V hV γ hg l hl).trans (cost_mono N hA.1 he)

theorem delay_basis (h : LocalBounds tr F) (hT : ∀ i, cutoff h i ≤ T i)
    (S : Renormalization tr) (hV : V ∈ basisSet n) (γ : List (Fin 4))
    (l : List Factor) (he : 0 < ε) : uniform tr (delay T S F) n V γ l ε := by
  obtain ⟨c,hc⟩ := S.ren_bound n V (basis_mem hV) γ l ε he
  obtain ⟨j,hj⟩ := tolerance_small he
  let K := max (max n j) (max γ.length (wordWeight l))
  choose d hd using fun i => h.finite i (basis_mem hV) γ l he
  obtain ⟨b,hb⟩ := ((Set.finite_Iio K).image d).bddAbove
  let C := max c (max 1 b)
  refine ⟨C, fun i N => ?_⟩
  have ha : 0 < cost tr n γ l ε N := cost_pos N
  by_cases hN : T i ≤ N
  · have e : size (delay T S F) i N V γ l = size F i N V γ l := by
      simp only [size, delay, if_pos hN]
    rw [e]
    rcases lt_or_ge i K with hi | hi
    · have hi' : d i ≤ b := hb (Set.mem_image_of_mem d hi)
      exact (hd i N).trans <| mul_le_mul_of_nonneg_right
        ((hi'.trans (le_max_right 1 b)).trans (le_max_right c _)) ha.le
    · have ⟨⟨hn,hij⟩,hg,hl⟩ := (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hi)
      exact (late_size h hT hV hn hg hl ((tolerance_le hij).trans hj) N hN).trans
        (le_mul_of_one_le_left ha.le ((le_max_left 1 b).trans (le_max_right c _)))
  · have e : size (delay T S F) i N V γ l = size S.ren i N V γ l := by
      simp only [size, delay, if_neg hN]
    rw [e]
    exact (hc i N).trans (mul_le_mul_of_nonneg_right (le_max_left c _) ha.le)

#print axioms OrderedMass.delay
#print axioms OrderedMass.late_size
#print axioms OrderedMass.delay_basis

end OrderedMass
end
