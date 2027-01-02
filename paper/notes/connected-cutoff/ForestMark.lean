import RoofMark
import YM.CF.Scree.Locus

/-! # The native forest average with an arbitrary vector in the fine slot -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (v : Orbit (mid b B) → Phys (mid b B))

def forestTransfer (j : ℕ) (s : Orbit (mid a B)) (u : Orbit (mid b B)) : Phys (mid a B) :=
  (Fintype.card (Forest (ratio G)) : ℝ)⁻¹ • ∑ F : Forest (ratio G),
    T.density β u.1 s.1 • scaleZ Q
      (fire (Vault.Thread j) G M (unionP (seine G F q d (D u) (A s),A s))
        (cartsL (switchG G).symm (v u)))

theorem forest_native (R : GramM (mid b B)) :
    forestTransfer G T A D q d Q R.beta R.J.M (denZ R P D) j =
      integrated P A R D G T q d Q := rfl

theorem forest_stove (R : GramM (mid b B)) (s : Orbit (mid a B)) :
    (∫ u, forestTransfer G T A D q d Q R.beta R.J.M (denZ R P D) j s u ∂city (mid b B)) =
      stove P A R D G T q d Q s := rfl

variable (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
variable (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
    JointB G (seine G F q d Z (A s),A s) e)
variable (he : e ≤ δ) (hd : 0 < δ) (hp : T.IsKernel β SU.group)

private theorem forest_eligible
    (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
      JointB G (seine G F q d Z (A s),A s) e) (he : e ≤ δ)
    (F : Forest (ratio G)) (s : Orbit (mid a B)) (u : Orbit (mid b B)) :
    JointB G (seine G F q d (D u) (A s),A s) δ := by
  have p := g F (D u) s
  exact ⟨p.fg.shrink he,p.cg.shrink he,fun x => (p.follow x).trans he⟩

include h k g he hd hp
theorem forest_scalar (hv : Integrable (fun u => beamZ _ (v u)) (city (mid b B))) :
    (∫ s, (∫ u, beamZ _ (forestTransfer G T A D q d Q β M v j s u)
        ∂city (mid b B)) ∂city (mid a B)) =
      ∫ u, beamZ _ (v u) ∂city (mid b B) := by
  letI : Nonempty (Forest (ratio G)) := Tree.select _ (show Odd G.count.val from h.symm ▸ o)
  exact contracted_integral P G T β M Q
    (fun F s u => (seine G F q d (D u) (A s),A s)) v
    h k (forest_eligible G A D q d g he) hd hp hv

theorem forest_vector
    (hf : Integrable (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      forestTransfer G T A D q d Q β M v j z.1 z.2)
      ((city (mid a B)).prod (city (mid b B)))) :
    (∫ s, beamZ _ (∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B))
        ∂city (mid a B)) =
      ∫ u, beamZ _ (v u) ∂city (mid b B) := by
  letI : Nonempty (Forest (ratio G)) := Tree.select _ (show Odd G.count.val from h.symm ▸ o)
  exact transfer_integral P G T β M Q
    (fun F s u => (seine G F q d (D u) (A s),A s)) v
    h k (forest_eligible G A D q d g he) hd hp hf

end
end Paper.Occupied
