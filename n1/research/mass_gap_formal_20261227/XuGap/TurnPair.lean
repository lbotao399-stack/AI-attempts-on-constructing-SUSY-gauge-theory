import XuGap.TiltedLimit
import XuGap.TurnLimit

/-!
# Tensor product law for the physical separated product

Only the two individual factors need a transformation law. The
order and the physical external states are retained throughout.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
    {U V : CoreField S.resolution.smooth} {x y : Spatial} {g : L}
    {φ : ContDiffBump (0:ℝ)} {m : ℕ} {C : ℝ}
variable {A B : ℕ → CoreField S.resolution.smooth} {Y W : ℝ → H →L[ℂ] H}
    {z w : ℂ}
variable (a : FieldApprox X e r p D) (b : FieldApprox X e r q F)

include a in
theorem FieldApprox.turn_matrix (hd : CoherentSlice S e D) (hy : CoherentSlice S e Y)
    (hz : z ≠ 0) (t : SliceTurn X.action g e z (S.atSite e x D) Y) :
    MatrixLimit (fun n => ((X.action.symmetry g).map ((a.A n).placed e x)).corner e)
      (z⁻¹ • Y) atTop := by
  obtain ⟨K,hk,h⟩ := X.action.bounded g⁻¹
  intro j
  exact t.limit hk h hz hy (fun n => (a.A n).placed e x)
    (fun _ hc => a.site_limit hd x hc) (by positivity)

omit [CompleteSpace H] in
theorem PairSummable.inverse_scale (s : PairSummable S e Y W) (z w : ℂ) :
    pairSlice S e (z⁻¹ • Y) (w⁻¹ • W) = (z*w)⁻¹ • pairSlice S e Y W := by
  have ht := s.scale_left z⁻¹
  rw [(ht.1.scale_right w⁻¹).2,ht.2,smul_smul,mul_inv_rev]

include a b in
theorem FieldApprox.turn_pair (hr : 0 < r) (hs : 6*(r+r) < ‖y-x‖)
    (hd : CoherentSlice S e D) (hf : CoherentSlice S e F)
    (hy : CoherentSlice S e Y) (hw : CoherentSlice S e W)
    (hz : z ≠ 0) (hv : w ≠ 0)
    (t : SliceTurn X.action g e z (S.atSite e x D) Y)
    (u : SliceTurn X.action g e w (S.atSite e y F) W)
    (s : PairSummable S e Y W) :
    SliceTurn X.action g e (z*w) (S.atPair e x y D F) (pairSlice S e Y W) := by
  let φ : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  let m := max a.k b.k
  let C := max a.K b.K
  intro t₁ t₂ i j h₁ h₂ i₁ j₁ i₂ j₂
  refine SliceTurn.of_limit (Y := pairSlice S e Y W) (g := g) (A := X.action) (fun n => ((a.A n).placed e x).product ((b.A n).placed e y))
    (fun d _ => a.pair_limit b (b := φ) hs d) ?_ (mul_ne_zero hz hv) h₁ h₂ i₁ j₁ i₂ j₂
  intro c _
  rw [← s.inverse_scale]
  refine X.tilted_limit (m := m) (C := C) g hr hs
    (fun n => X.placed_local e (a.A n) x (a.radius n))
    (fun n => X.placed_local e (b.A n) y (b.radius n))
    ?_ ?_ (a.turn_matrix hd hy hz t) (b.turn_matrix hf hw hv u) c
  · intro n
    rw [CoreField.placed_corner]
    exact ((a.growth n).enlarge (le_max_left _ _) (le_max_left _ _)).place e x
  intro n
  rw [CoreField.placed_corner]
  exact ((b.growth n).enlarge (le_max_right _ _) (le_max_right _ _)).place e y

#print axioms XuGap.FieldApprox.turn_matrix
#print axioms XuGap.PairSummable.inverse_scale
#print axioms XuGap.FieldApprox.turn_pair

end XuGap
