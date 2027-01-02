import WickJets.Degree
import WickJets.Velocity
import InteriorJets.LocalPrice

/-! Construct the exact input to the signed integral theorem from varying individual paths, incoming coefficients and held displacement offsets. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {X I Y : Type} {N n k : ℕ} {α s q h : ℝ}

open PhysicalKeys OccupiedCover ConnectedGas ActualNativeFaceSelectorBall851
variable {ι : Type} [Fintype ι] [DecidableEq ι] {chart : Set (ι → ℝ)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K p : ℕ} {u : E} {D : ℝ}
variable {m l b : ℕ} [NeZero m] [NeZero l]
    (A : Paths chart α (Fin N) Y) (C : Paths chart α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
    (old : I → Finset (Site (l*m))) (base : ∀ i, (old i).Nonempty)
    (G : letter A C k → chains (l*m))
    (t : orders (PhysicalKeys.roster A C k key s q h))

variable [Fintype Y] [LinearOrder Y]
    (c : chart → I → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X₀ : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Y₀ : Y → ActualFiniteSU2OverlapU01.Site (l*m)}
    (g : assigned A C k U X₀ Y₀ b G)
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s) (op : A.cap s) (sq : squareRows C.price q)
    (hd : 0 ≤ D)
variable (V : family A K u (D*((∑ i, (ConnectedGas.size A C k key old b G (t.2 i):ℝ))+1)^p))
    (P : family C K u (D*((∑ i, (ConnectedGas.size A C k key old b G (t.2 i):ℝ))+1)^p))
    (F : Coefficients c K u (D*((∑ i, (ConnectedGas.size A C k key old b G (t.2 i):ℝ))+1)^p) w)

open Filter Topology InteriorJets
variable {g₀ R D₁ : ℝ} (hg : 0 < g₀) (hr : 0 ≤ R) (hd₁ : 0 ≤ D₁)
    (Z : Displacement chart K u g₀ R (D₁*((∑ i, (ConnectedGas.size A C k key old b G (t.2 i):ℝ))+1)^p))

def build :
    let size := (∑ i, (ConnectedGas.size A C k key old b G (t.2 i):ℝ))
    Extension K u R (D₁*(size+1)^p) (D*(size+1)^(p+1))
      (Guarded.fee A C k key w G t) (fun y z => ConnectedGas.ordered A C k key c t.2 z y) := by
  intro size
  have h := degree A C k key old base G t.2 c w hw g ha hh hs op sq hd V P F
  exact {
    argument := Z.argument
    value := unsplit A C k V P key t.2 c w F
    center := Z.original hg
    original := fun y z => original A C k V P z hh key t.2 c w F y
    smooth := Z.diff
    measured := Z.measurable
    smoothValue := h.1
    measuredValue := fun y a => measured A C k V P ha a hh key t.2 c w F y
    bounds := (Z.control hg hr (by positivity)).mono fun a bound =>
      ⟨bound,fun z => h.2 z a⟩
  }

theorem argument_eq :
    (build A C k key old base G t c w hw g ha hh hs op sq hd V P F hg hr hd₁ Z).argument = Z.argument := rfl

theorem value_eq :
    (build A C k key old base G t c w hw g ha hh hs op sq hd V P F hg hr hd₁ Z).value = unsplit A C k V P key t.2 c w F := rfl

end
end XuGap.WickJets
#print axioms XuGap.WickJets.build
#print axioms XuGap.WickJets.argument_eq
#print axioms XuGap.WickJets.value_eq
