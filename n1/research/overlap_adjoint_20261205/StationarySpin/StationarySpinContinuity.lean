import StationarySpinStep

/-!
# Continuity of based curvature slots and the full color products
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualMagneticGraphProjector (graphC)
variable {Ω : Type} [TopologicalSpace Ω]

theorem square_continuous (x : OffsetSite n) (i j : Fin 4) :
    Continuous (fun A : Config n => periodicSquare A x i j) := by
  have e (y : OffsetSite n) (s : Fin 4) : Continuous (fun A : Config n => A (y,s)) :=
    continuous_apply (y,s)
  unfold periodicSquare
  exact (((e x i).mul (e (ActualFiniteSU2OverlapU01.advance x i) j)).mul
    (e (ActualFiniteSU2OverlapU01.advance x j) i).inv).mul (e x j).inv

theorem periodic_path_continuous (p : List Step) (x : OffsetSite n) :
    Continuous (fun A : Config n => periodicPath A p x) := by
  induction p generalizing x with
  | nil => exact continuous_const
  | cons s p ih =>
    simp only [periodicPath]
    apply Continuous.mul _ (ih _)
    unfold MagneticGrid.carry
    split
    · exact continuous_apply _
    · exact (continuous_apply _).inv

theorem lie_continuous (k : Fin 3) : Continuous (fun u : SU2 => lieSlot u k) := by
  have h : Continuous (fun u : SU2 => fundamental u) :=
    continuous_subtype_val.comp continuous_subtype_val
  fin_cases k
  · exact Complex.continuous_im.comp (h.matrix_elem 0 1)
  · exact Complex.continuous_re.comp (h.matrix_elem 0 1)
  · exact Complex.continuous_im.comp (h.matrix_elem 0 0)

theorem slot_continuous (p : LoopSlot n) :
    Continuous (fun A : Config n => p.periodic A) := by
  cases p with
  | localSquare x p i j h k =>
    have e := periodic_path_continuous p x
    exact Complex.continuous_ofReal.comp ((lie_continuous k).comp
      ((e.mul (square_continuous _ _ _)).mul e.inv))
  | winding x p s k =>
    have e := periodic_path_continuous p x
    exact Complex.continuous_ofReal.comp ((lie_continuous k).comp
      ((e.mul (periodic_path_continuous _ _)).mul e.inv))

theorem color_product_continuous (l : List (ColorEntry n)) :
    Continuous (fun A : Config n => (l.map (ColorEntry.periodic A)).prod) := by
  induction l with
  | nil => exact continuous_const
  | cons t l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact ((adjoint_continuous.comp (periodic_path_continuous t.p t.x)).matrix_elem t.i t.j).mul ih

theorem ordered_value_continuous (t : OrderedRow n k) :
    Continuous (fun A : Config n => t.value A) :=
  (continuous_const.mul (color_product_continuous t.transport)).mul
    (continuous_finset_prod _ (fun i _ => slot_continuous (t.mark i)))

theorem signedRows_continuous (r : RowLifts n Λ) (hχ : ∀ i, ‖χ i‖ = 1)
    (h : rowBudget T α M) (ha : 0 ≤ α) :
    Continuous (fun A : Config n => signedRows r χ T A) := by
  apply continuous_matrix
  intro i j
  refine continuous_tsum (fun l => continuous_const.mul (ordered_value_continuous (T i j l)))
    (h.1 i j) ?_
  intro l A
  rw [signedTerm_norm r hχ]
  have e (p : LoopSlot n) : ‖((1:ℝ):ℂ)⁻¹ * p.periodic A‖ ≤ (1:ℝ) := by
    simpa using periodic_absolute A p
  simpa using (T i j l).bound i j ha 1 A e

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.square_continuous
#print axioms XuGap.MagneticGrid.SignedCell.periodic_path_continuous
#print axioms XuGap.MagneticGrid.SignedCell.lie_continuous
#print axioms XuGap.MagneticGrid.SignedCell.slot_continuous
#print axioms XuGap.MagneticGrid.SignedCell.color_product_continuous
#print axioms XuGap.MagneticGrid.SignedCell.ordered_value_continuous
#print axioms XuGap.MagneticGrid.SignedCell.signedRows_continuous

/-!
# Continuity through the true spin average, projection and determinant
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignMatrix (FullIndex fullWeight)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.NativeStationaryInheritanceWeight947 (rootedWeight)
open XuGap.ActualStationaryDeckCharacter948 (phase phase_norm)
variable {n k : ℕ} [NeZero n] {A : Config n} {α ε M : ℝ} {Λ : Type*}
variable {χ χ' : Fin 4 → ℂ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualMagneticGraphProjector (graphC)
variable {Ω : Type} [TopologicalSpace Ω]

variable {p : RowInput n} {U : Ω → Config n}

omit [NeZero n] in
theorem average_continuous {X : Ω → Matrix (FullIndex n) (FullIndex n) ℂ} (h : Continuous X) :
    Continuous (fun t => spinAverage (X t)) := by
  apply continuous_matrix
  intro i j
  exact ((h.matrix_elem i j).add ((continuous_const.mul
    (h.matrix_elem (ActualNativePhysicalSignJ.jRev i) (ActualNativePhysicalSignJ.jRev j)).star).mul
    continuous_const)).div_const _

theorem RowInput.paid.continuous (h : p.paid α M) (hp : 0 ≤ α) (ap : Fin 4 → Bool) :
    Continuous (fun A : Config n => spinAverage (p.read A (signs ap))) := by
  obtain ⟨s,t,h₁,h₂,_⟩ := h
  exact average_continuous ((signedRows_continuous p.linear (signs_unit ap) h₁ hp).add
    (signedRows_continuous p.quadratic (signs_unit ap) h₂ hp))

theorem RowInput.paid.graph_continuous (h : p.paid α M) (hp : 0 ≤ α)
    (hu : Continuous U) (hd : 0 ≤ δ) (hU : ∀ t, loops (U t) δ) (hs : loss δ ≤ 1/2)
    (ap : Fin 4 → Bool) (k : ℕ) : Continuous (fun t => p.graph (U t) ap k) := by
  have h1 := occupied_continuous hu (signs_unit ap) k hd hU hs
  exact ((continuous_const.sub h1).matrix_mul ((h.continuous hp ap).comp hu)).matrix_mul h1

variable [NeZero m] [NeZero L]

theorem stepRoot_continuous {p : RowInput (m*L)} (h : p.paid α M) (hp : 0 ≤ α)
    {V : Ω → Config (m*L)} {B : Ω → Config m} {z : Ω → ℂ}
    (hu : Continuous V) (hb : Continuous B) (hz : Continuous z)
    (hd : 0 ≤ δ) (hV : ∀ t, loops (V t) δ) (hB : ∀ t, loops (B t) δ) (hs : loss δ ≤ 1/2)
    (ap : Fin 4 → Bool) (k : ℕ) :
    Continuous (fun t => stepRoot p (V t) (B t) k (z t) ap) :=
  occupiedRoot_continuous (m:=m) (L:=L) hu hb hz
    ((h.graph_continuous hp hu hd hV hs ap k).matrix_submatrix (regrid m L) (regrid m L))
    (signs_unit ap) _ _ hd hV hB hs

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.average_continuous
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid.continuous
#print axioms XuGap.MagneticGrid.SignedCell.RowInput.paid.graph_continuous
#print axioms XuGap.MagneticGrid.SignedCell.stepRoot_continuous
