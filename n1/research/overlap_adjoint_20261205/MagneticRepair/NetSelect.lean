import NetCover

/-!
# The repaired links in the literal fixed list, with both original links and inherited boundary
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {d : ℕ} {w : Fin d → ℕ}
open scoped Classical
variable {W : Field w} {r s : ℝ} {F : Frames w} {L : List (Frames w)}
    {z t : Vertex w → ZMod 2}
variable {C : ℕ} {K : ℝ} {O : Field w}

def patchLinks (O W : Field w) (C : ℕ) (K : ℝ) : Field w :=
  if ∃ F, fits O ((C:ℝ)⁻¹) F then O else
    pureLink (first W ((K+2)/C) (ordered (reference w C)))

def feasible (O W : Field w) (C : ℕ) (K : ℝ) :=
  (¬∃ F, fits O ((C:ℝ)⁻¹) F) → ∃ G, boundary W (K/C) G

theorem patch_keep (p : ∃ F, fits O ((C:ℝ)⁻¹) F) : patchLinks O W C K = O :=
  if_pos p

theorem patch_pass (p : ¬∃ F, fits O ((C:ℝ)⁻¹) F) (c : 0 < C)
    (b : feasible O W C K) :
    ∃ F ∈ ordered (reference w C), boundary W ((K+2)/C) F ∧ patchLinks O W C K = pureLink F := by
  obtain ⟨u,v⟩ := first_pass (actual_hit c (b p))
  exact ⟨_,u,v,if_neg p⟩

theorem patch_edge (q : parallel z) (c : 0 < C) (small : K+2 < C)
    (b : feasible O W C K) {i : Fin d} {x y : Vertex w} (e : forward i x y) :
    patchLinks (flip z O) (flip z W) C K x y = flip z (patchLinks O W C K) x y := by
  rw [patchLinks,retain_turn,patchLinks]
  by_cases h : ∃ F, fits O ((C:ℝ)⁻¹) F
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  have k : 2 ≤ d := le_of_not_gt fun a => h (interval_fit a O (by positivity))
  exact chosen_covariant (actual_hit c (b h)) k
    ((div_lt_one (Nat.cast_pos.mpr c)).mpr small) q e

theorem inherited_fit {X : Field w} (p : ¬∃ F, fits O ((C:ℝ)⁻¹) F) (c : 0 < C)
    (b : feasible O W C K) (r : 0 ≤ K+2)
    (old : ∀ i x y, forward i x y → wall i x → X x y = W x y)
    (fresh : ∀ i x y, forward i x y → ¬wall i x → X x y = patchLinks O W C K x y) :
    ∃ F, fits X ((K+2)/C) F := by
  obtain ⟨F,_,h,g⟩ := patch_pass p c b
  refine ⟨F,?_⟩
  intro i x y a
  by_cases t : wall i x
  · rw [old i x y a t]
    exact h i x y a t
  rw [fresh i x y a t,g,chord,sub_self,norm_zero]
  exact div_nonneg r (by positivity)

theorem feasible_turn (q : Vertex w → ZMod 2) (b : feasible O W C K) :
    feasible (flip q O) (flip q W) C K := by
  intro a
  obtain ⟨G,k⟩ := b (fun p => a ((retain_turn q O _).mpr p))
  exact ⟨turn q G,(test_turn q W _ G).mpr k⟩

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.patch_keep
#print axioms XuGap.MagneticGrid.FixedNet.patch_pass
#print axioms XuGap.MagneticGrid.FixedNet.patch_edge
#print axioms XuGap.MagneticGrid.FixedNet.inherited_fit
#print axioms XuGap.MagneticGrid.FixedNet.feasible_turn
