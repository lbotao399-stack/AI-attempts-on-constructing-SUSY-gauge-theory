import OrderedMass.Classes

/-! The singleton comparison and a uniform word estimate at one pair of lattice parameters. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}
variable {a b c : ℝ}

variable {yD : Notes tr}

theorem singleton_gap (hv : vac tr i N ≠ 0)
    (h₁ : ∀ w, Plain tr i 𝓥 k r δ M w →
      ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ a)
    (h₂ : ∀ w, Plain tr i 𝓥 k r δ M w →
      ‖wordO R' z' i N w - wordO yD.R yD.z i N w‖ ≤ b)
    (h₃ : ∀ w, Plain (massless tr) i 𝓥 k r δ M w →
      ‖wordVal D.R D.z i N w - wordO yD.R yD.z i N w‖ ≤ c)
    (hw : Plain tr i 𝓥 k r δ M w) {p : Mark} (hp : p ∈ w) :
    ‖delta (tiedScalar R D) z i N p‖ ≤ a+b+c :=
  have h := one_in_class hw hp
  delta_bound hv (h₁ [p] h) (h₂ [p] h) (h₃ [p] (omit_mass h))

theorem shorten (h₁ : ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ 1)
    (h₂ : ‖wordO R' z' i N w - wordO yD.R yD.z i N w‖ ≤ 1)
    (h₃ : ‖wordO yD.R yD.z i N w‖ ≤ K) :
    ‖wordVal R z i N w‖ ≤ K+2 := by
  linarith [norm_sub_norm_le (wordVal R z i N w) (wordO R' z' i N w),
    norm_sub_norm_le (wordO R' z' i N w) (wordO yD.R yD.z i N w)]

theorem tie_class (hv : vac tr i N ≠ 0) (hK : 0 ≤ K) (ha : 0 < a) (ha' : a ≤ 1)
    (h₁ : ∀ w, Plain tr i 𝓥 k r δ M w →
      ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ a)
    (h₂ : ∀ w, Plain tr i 𝓥 k r δ M w →
      ‖wordO R' z' i N w - wordO yD.R yD.z i N w‖ ≤ a)
    (h₃ : ∀ w, Plain (massless tr) i 𝓥 k r δ M w →
      ‖wordVal D.R D.z i N w - wordO yD.R yD.z i N w‖ ≤ a)
    (hb : ∀ w, Plain tr i 𝓥 k r δ M w → w.length < k → ‖wordO yD.R yD.z i N w‖ ≤ K)
    (hw : Plain tr i 𝓥 k r δ M w) :
    ‖wordVal R (tiedScalar R D) i N w - wordO R' z' i N w‖ ≤
      price k (K+2) (a+a+a) + a := by
  have hd : 0 ≤ a+a+a := by positivity
  refine (norm_sub_le_norm_sub_add_norm_sub _ (wordVal R z i N w) _).trans
    (add_le_add ?_ (h₁ w hw))
  refine le_trans (scalar_change hd (fun _ hp => singleton_gap hv h₁ h₂ h₃ hw hp) ?_)
    (price_le (by positivity) hd hw.len)
  intro t ht hl
  have hu := subword hw ht
  exact shorten ((h₁ t hu).trans ha') ((h₂ t hu).trans ha') (hb t hu (hl.trans_le hw.len))

#print axioms OrderedMass.singleton_gap
#print axioms OrderedMass.shorten
#print axioms OrderedMass.tie_class

end OrderedMass
end
