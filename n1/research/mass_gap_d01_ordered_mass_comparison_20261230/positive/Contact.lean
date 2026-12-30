import PositiveMass.Leaves

/-! If massless contact is lower, it remains lower for every selected mass. -/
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
variable {R' : Renormalization tr} {y : Subtraction} {G : Set Label}

theorem inherit_contact
    (hp : Uniform (wordVal R z) (wordVal D.R D.z))
    (ho : Uniform (wordO R' y) (wordO X.R X.z))
    (hz : ContactIsLower (tr := massless tr) G D.R D.z X.R X.z) :
    ContactIsLower G R z R' y := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,ho⟩ := ho
  obtain ⟨r,hz⟩ := hz
  refine ⟨fun A => max (p A) (max (q A) (r A)),?_⟩
  filter_upwards [hz] with i h
  intro A k δ M η hA hd he
  have h₃ : 0 < η/3 := by positivity
  filter_upwards [hp A k M,ho A k M,h A k δ M _ hA hd h₃,eventually_ge_atTop i,
    tolerance_eventually h₃] with N a b c hi ht w hw
  have h₁ := (a i hi w hw.len hw.label (decrease hw (le_max_left _ _)).norm).trans ht
  have h₂ := (b i hi w hw.len hw.label
    (decrease hw (le_max_of_le_right (le_max_left _ _))).norm).trans ht
  have hc := c w (omit_mass (decrease hw (le_max_of_le_right (le_max_right _ _))))
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (wordVal D.R D.z i N w) _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (wordO X.R X.z i N w) _).trans
      (add_le_add hc h₂))).trans (by linarith))

theorem massive_contact (hp : passes D X)
    (h : ContactIsLower (tr := massless tr) G D.R D.z X.R X.z) :
    ContactIsLower G (carry D) (tiedScalar (carry D) D) (carry X) X.z ∧
    ContactIsLower G (carry D) (tiedScalar (carry D) D) (carry X) (follow X) :=
  ⟨inherit_contact hp.tied hp.ordered h,inherit_contact hp.tied hp.adjusted h⟩

#print axioms PositiveMass.inherit_contact
#print axioms PositiveMass.massive_contact

end PositiveMass
end
