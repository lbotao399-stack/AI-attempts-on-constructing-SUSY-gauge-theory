import TwnPrefix

/-!
# The unitary determined by all vacuum readings
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {F G : Sector T}

def packetMap (F : Sector T) : Combo T →ₗ[ℂ] F.H :=
  F.U.smooth.subtype.comp (vec F)

theorem packet_dense (h : LabelSpaces T) (f : Fields F.theory) :
    DenseRange (packetMap F) := by
  obtain ⟨A,_,_,d⟩ := countableWords T h
  refine Metric.denseRange_iff.mpr fun v s s0 => ?_
  obtain ⟨w,hw⟩ := Recon.AlgProof.smooth_dense (T := F.theory) v (half_pos s0)
  obtain ⟨X,_,hx⟩ := d F f w 0 _ (half_pos s0)
  have u : ‖(w : F.H) - packetMap F X‖ < s/2 := by
    simpa [PoincareRep.energy,packetMap] using hx
  refine ⟨X,?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub v (w : F.H) (packetMap F X)).trans_lt
    ((add_lt_add hw u).trans_eq (add_halves s))

def Sends (F G : Sector T) (U : F.H ≃ₗᵢ[ℂ] G.H) : Prop :=
  ∀ X : Combo T, U (pkt F X) = pkt G X

theorem unitary_of_readings (h : LabelSpaces T) (f : Fields F.theory) (g : Fields G.theory)
    (e : ∀ l, vev F.theory l = vev G.theory l) : ∃! U, Sends F G U := by
  refine SectorIntegral.identify (packetMap F) (packetMap G) (packet_dense h f) (packet_dense h g) ?_
  intro X Y
  change ⟪(vec F X : F.H),(vec F Y : F.H)⟫_ℂ = ⟪(vec G X : G.H),(vec G Y : G.H)⟫_ℂ
  simp only [inner_vec,inner_word F f,inner_word G g,e]

theorem sends_word {U : F.H ≃ₗᵢ[ℂ] G.H} (s : Sends F G U) (l : List (T.L × Test)) :
    U (LatticeDag.Sectors.word F l) = LatticeDag.Sectors.word G l := by
  simpa [pkt,vec_single] using s (Finsupp.single l 1)

theorem sends_vacuum {U : F.H ≃ₗᵢ[ℂ] G.H} (s : Sends F G U) :
    U F.Ω = G.Ω := sends_word s []

theorem sends_ext (h : LabelSpaces T) (f : Fields F.theory) {U W : F.H ≃ₗᵢ[ℂ] G.H}
    (u : Sends F G U) (w : Sends F G W) : U = W := by
  have e : (U : F.H → G.H) = W := (packet_dense h f).equalizer
    U.continuous W.continuous (funext fun X => (u X).trans (w X).symm)
  exact LinearIsometryEquiv.ext (congrFun e)

#print axioms ReconstructedSectors.packetMap
#print axioms ReconstructedSectors.packet_dense
#print axioms ReconstructedSectors.Sends
#print axioms ReconstructedSectors.unitary_of_readings
#print axioms ReconstructedSectors.sends_word
#print axioms ReconstructedSectors.sends_vacuum
#print axioms ReconstructedSectors.sends_ext
end ReconstructedSectors
