import Recon.Compose.Lorentz
import Recon.Stmt.Swap

/-! # `Swap` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem swap_of_nodes (hκ : ∃ κ, IsHeat κ) (hP : PointVectors) (hV : VacuumFixed Label) (hE : EnergyPositive Label) (hC : ConeOfHalf) (hO : OneField Label)
    (hT : TubeContinuation Label) (hS : SwapPoints Label) (hA : SwapAll) : Swap Label := by
  intro S G o ax K U Ω φ a q l
  obtain ⟨κ, hκ⟩ := hκ
  have c := core_of ax K hV hE hC a q l
  obtain ⟨A, pA, _⟩ := hP _ c κ hκ
  have av := average ax K hO a q c hκ pA
  obtain ⟨W, hW, hG⟩ := hT S G o ax K U Ω φ a q l
  have main (P Q : Label) (s : ℂ) (st : Statistics o P Q s) (h g : Test) (sp : Spacelike h g) (v : U.smooth) :
      φ P h (φ Q g v) = s • φ Q g (φ P h v) := by
    refine hA (raw K U Ω φ) c {v | ∃ k V, ∃ z ∈ tubeP k, v = A k V z} ?_ P Q s ?_ h g sp v
    · exact points_total K av _ fun k V z hz => Submodule.subset_span ⟨_, ⟨k, V, z, hz, rfl⟩, rfl⟩
    · rintro e he h g ch cg w _ ⟨k, V, z, hz, rfl⟩ _ ⟨m, V', z', hz', rfl⟩
      exact hS S G o ax K U Ω φ c κ hκ A pA W hW hG P Q s st e he h g ch cg w k m V V' z hz z' hz'
  intro l l' p q _ _ sp
  have e (s : ℂ) (st : Statistics o p.1 q.1 s) : vev (raw K U Ω φ) (l ++ p :: q :: l') = s * vev (raw K U Ω φ) (l ++ q :: p :: l') := by
    simp only [vev, List.map_append, List.map_cons, List.prod_append, List.prod_cons, Module.End.mul_apply]
    have m := main p.1 q.1 s st p.2 q.2 sp ((l'.map fun p => (raw K U Ω φ).field p.1 p.2).prod Ω)
    change ⟪(Ω : K.H), ((l.map fun p => (raw K U Ω φ).field p.1 p.2).prod (φ p.1 p.2 (φ q.1 q.2 _)) : K.H)⟫_ℂ = _
    refine (congrArg (fun v : U.smooth => ⟪(Ω : K.H), ((l.map fun p => (raw K U Ω φ).field p.1 p.2).prod v : K.H)⟫_ℂ) m).trans ?_
    simp only [map_smul, Submodule.coe_smul, inner_smul_right]
  exact ⟨fun h => by simpa using e 1 (.inl ⟨h, rfl⟩), fun h h' => by simpa using e (-1) (.inr ⟨h, h', rfl⟩)⟩

theorem swapAll_of (h1 : SwapSmooth) (h2 : SwapCompact) (h3 : SwapLimit) : SwapAll := fun T c D dD P Q s H =>
  h3 T c P Q s (h2 T P Q s fun e he h g ch cg w => h1 T c D dD P Q s h g (H e he h g ch cg w))

end Recon
