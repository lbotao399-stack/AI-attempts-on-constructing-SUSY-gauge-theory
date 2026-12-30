import SeaGeometry.Distance

/-! Coding periodic boxes without a no-wrap condition. Opposite displacements that tie are assigned a single code. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ}

def forward (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else n + j.val - i.val

def shiftCode (i : Fin n) (r : ℕ) (j : Fin n) (h : arc i j ≤ r) : Fin (2*r+1) :=
  ⟨if forward i j ≤ r then forward i j else r + forward j i, by
    unfold arc delta at h
    unfold forward
    split_ifs <;> omega⟩

theorem shiftCode_inj {i j k : Fin n} {r : ℕ}
    {hj : arc i j ≤ r} {hk : arc i k ≤ r}
    (h : shiftCode i r j hj = shiftCode i r k hk) : j = k := by
  have e := congrArg Fin.val h
  simp only [shiftCode, forward] at e
  apply Fin.ext
  split_ifs at e <;> omega

def boxCode (x : Site n) (r : ℕ) (y : {z // tube r x z}) (μ : Fin 4) : Fin (2*r+1) :=
  shiftCode (coord x μ) r (coord y.1 μ) (y.2 μ)

theorem boxCode_inj (x : Site n) (r : ℕ) : Function.Injective (boxCode x r) := by
  intro y z h
  have e (μ : Fin 4) : coord y.1 μ = coord z.1 μ :=
    shiftCode_inj (congrFun h μ)
  exact Subtype.ext (Prod.ext (e 0) (Prod.ext (e 1) (Prod.ext (e 2) (e 3))))

theorem box_card {ι : Type*} (I : Finset ι) (y : ι → Site n)
    (hi : Set.InjOn y I) (x : Site n) (r : ℕ) :
    (I.filter fun i => tube r x (y i)).card ≤ (2*r+1)^4 := by
  let S := I.filter fun i => tube r x (y i)
  let f : S → {z // tube r x z} :=
    fun i => ⟨y i.1,(Finset.mem_filter.mp i.2).2⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Subtype.ext (hi (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1
      (congrArg Subtype.val h))
  have h := Fintype.card_le_of_injective _ ((boxCode_inj x r).comp hf)
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  exact h

#print axioms XuGap.SeaGeometry.forward
#print axioms XuGap.SeaGeometry.shiftCode
#print axioms XuGap.SeaGeometry.shiftCode_inj
#print axioms XuGap.SeaGeometry.boxCode
#print axioms XuGap.SeaGeometry.boxCode_inj
#print axioms XuGap.SeaGeometry.box_card

end XuGap.SeaGeometry
