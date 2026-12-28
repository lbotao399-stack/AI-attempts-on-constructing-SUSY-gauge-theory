import XuGap.RegionWords

/-!
# Weak closure on a single ket and its adjoint column

Tests are complex linear in the first output and conjugate linear in
the adjoint output. Locality can be passed through the two closures
in succession, even when the approximants have no common norm bound.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H}
    {F : ContinuumFields R ι} {O V : Set Momentum}
    {A B : Module.End ℂ R.smooth} {p q : Bool}

variable {v : R.smooth} {x y x' y' : H}

def RegionPair (F : ContinuumFields R ι) (O : Set Momentum) (p : Bool)
    (v : R.smooth) (x y : H) : Prop :=
  ∀ u w : H, (∀ a : CoreField R.smooth, a.inRegion F O p →
    ⟪u,(a.act v : H)⟫_ℂ + ⟪(a.back v : H),w⟫_ℂ = 0) →
      ⟪u,x⟫_ℂ + ⟪y,w⟫_ℂ = 0

theorem RegionPair.word {a : CoreField R.smooth} (ha : a.inRegion F O p) (v : R.smooth) :
    RegionPair F O p v (a.act v) (a.back v) :=
  fun _ _ h => h a ha

theorem RegionPair.add (h : RegionPair F O p v x y) (k : RegionPair F O p v x' y') :
    RegionPair F O p v (x+x') (y+y') := by
  intro u w a
  rw [inner_add_right,inner_add_left,add_add_add_comm,h u w a,k u w a,add_zero]

theorem RegionPair.scale (h : RegionPair F O p v x y) (c : ℂ) :
    RegionPair F O p v (c • x) (conj c • y) := by
  intro u w a
  rw [inner_smul_right,inner_smul_left,starRingEnd_self_apply,← mul_add,h u w a,mul_zero]

theorem RegionPair.weak {α : Type*} {l : Filter α} [NeBot l] {a b : α → H}
    (h : ∀ᶠ j in l, RegionPair F O p v (a j) (b j))
    (hx : ∀ u : H, Tendsto (fun j => ⟪u,a j⟫_ℂ) l (𝓝 ⟪u,x⟫_ℂ))
    (hy : ∀ w : H, Tendsto (fun j => ⟪b j,w⟫_ℂ) l (𝓝 ⟪y,w⟫_ℂ)) :
    RegionPair F O p v x y := by
  intro u w t
  apply tendsto_nhds_unique ((hx u).add (hy w))
  exact tendsto_const_nhds.congr' (h.mono (fun j hj => (hj u w t).symm))

theorem RegionPair.strong {α : Type*} {l : Filter α} [NeBot l] {a b : α → H}
    (h : ∀ᶠ j in l, RegionPair F O p v (a j) (b j))
    (hx : Tendsto a l (𝓝 x)) (hy : Tendsto b l (𝓝 y)) :
    RegionPair F O p v x y :=
  RegionPair.weak h (fun _ => tendsto_const_nhds.inner hx)
    (fun _ => hy.inner tendsto_const_nhds)

theorem RegionPair.exchange (h : apart O V) (a : RegionPair F O true v x y)
    (b : RegionPair F V true v x' y') :
    ⟪x,x'⟫_ℂ + ⟪y',y⟫_ℂ = 0 := by
  apply b
  intro B hB
  have e := a (B.act v) (B.back v) (by
    intro A hA
    simpa only [map_add,map_zero,inner_conj_symm] using
      congrArg (starRingEnd ℂ) (hA.locality h hB v))
  simpa only [map_add,map_zero,inner_conj_symm] using congrArg (starRingEnd ℂ) e

#print axioms XuGap.RegionPair.word
#print axioms XuGap.RegionPair.add
#print axioms XuGap.RegionPair.scale
#print axioms XuGap.RegionPair.weak
#print axioms XuGap.RegionPair.strong
#print axioms XuGap.RegionPair.exchange

end XuGap
