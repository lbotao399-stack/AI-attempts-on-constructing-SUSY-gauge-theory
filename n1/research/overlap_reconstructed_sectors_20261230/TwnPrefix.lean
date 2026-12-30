import SmrBound
import GnUnitary
import Recon.Proof.AlgLaws

/-!
# Moving an arbitrary word prefix past the scalar product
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

theorem move_prefix (h : Fields F.theory) (p : List (T.L × Test)) (w : F.U.smooth) :
    ∃ z : F.U.smooth, ∀ l, ⟪(w : F.H),(LatticeDag.Sectors.word F (p ++ l) : F.H)⟫_ℂ =
      ⟪(z : F.H),(LatticeDag.Sectors.word F l : F.H)⟫_ℂ := by
  induction p generalizing w with
  | nil => exact ⟨w,fun _ => rfl⟩
  | cons b p ih =>
    obtain ⟨z,hz⟩ := ih (F.field (T.star b.1) (Deriv.cj b.2) w)
    refine ⟨z,fun l => Eq.trans ?_ (hz l)⟩
    have e : LatticeDag.Sectors.word F ((b :: p) ++ l) =
        F.field b.1 b.2 (LatticeDag.Sectors.word F (p ++ l)) := by
      simp [LatticeDag.Sectors.word]
    rw [e]
    exact h.field_star b.1 b.2 (Deriv.cj b.2) (fun _ => rfl) _ w

theorem insert_reading (h : Fields F.theory) (p l : List (T.L × Test)) :
    ∃ z : F.U.smooth, ∀ V g, vev F.theory (p ++ (V,g) :: l) =
      ⟪(z : F.H),(F.field V g (LatticeDag.Sectors.word F l) : F.H)⟫_ℂ := by
  obtain ⟨z,e⟩ := move_prefix h p F.Ω
  refine ⟨z,fun V g => Eq.trans (e ((V,g) :: l)) ?_⟩
  simp [LatticeDag.Sectors.word]

theorem test_dense {A : Set Test} (d : {f : Test | HasCompactSupport f} ⊆ closure A) :
    Dense A := by
  intro f
  obtain ⟨u,cu,_,tu⟩ := LatticeDag.Sectors.exists_cut f
  exact isClosed_closure.mem_of_tendsto tu (Eventually.of_forall fun n => d (cu n))

theorem insert_extend (f : Fields F.theory) (g : Fields G.theory)
    {A : Set Test} {B : Set T.L} (d : Dense A) (b : Submodule.span ℂ B = ⊤)
    (p l : List (T.L × Test))
    (e : ∀ V ∈ B, ∀ u ∈ A, vev F.theory (p ++ (V,u) :: l) = vev G.theory (p ++ (V,u) :: l))
    (V : T.L) (u : Test) :
    vev F.theory (p ++ (V,u) :: l) = vev G.theory (p ++ (V,u) :: l) := by
  obtain ⟨v,hv⟩ := insert_reading f p l
  obtain ⟨w,hw⟩ := insert_reading g p l
  simp only [hv,hw] at e ⊢
  have hV : V ∈ Submodule.span ℂ B := b ▸ Submodule.mem_top
  induction hV using Submodule.span_induction with
  | mem a ha =>
    have c (K : Sector T) (h : Fields K.theory) (z : K.U.smooth) :
        Continuous (fun t => ⟪(z : K.H),(K.field a t (LatticeDag.Sectors.word K l) : K.H)⟫_ℂ) := by
      have c' : Continuous fun t => (K.field a t (LatticeDag.Sectors.word K l) : K.H) := by
        simpa [PoincareRep.energy] using field_cont h a 0 (LatticeDag.Sectors.word K l)
      exact continuous_const.inner c'
    exact congrFun (Continuous.ext_on d (c F f v) (c G g w) (e a ha)) u
  | zero => simp
  | add a a' _ _ i j =>
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right,i,j]
  | smul c a _ i =>
    simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,i]

#print axioms ReconstructedSectors.move_prefix
#print axioms ReconstructedSectors.insert_reading
#print axioms ReconstructedSectors.test_dense
#print axioms ReconstructedSectors.insert_extend
end ReconstructedSectors
