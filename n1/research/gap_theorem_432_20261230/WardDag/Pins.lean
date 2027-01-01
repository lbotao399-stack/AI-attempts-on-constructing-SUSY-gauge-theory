import WardDag.Model

/-! The data of `T` that the pieces of T3 have to match (reader E). -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

namespace Ward

variable {T : Theory}

/-- A Lorentz action of upstream made of the maps of `T`. -/
structure ActionPins (b : Base T) (A : XuGap.LorentzAction b.J SL2) : Prop where
  lor : ∀ g v, (A.motion g).W v = T.U.lor g v
  position : ∀ g x, A.position g x = lorentz g x

/-- Fields of upstream made of the fields and charges of `T`. The name `(p, lab V z)` is the `p`-part of `V + z · 1`. -/
structure FieldPins (b : Base T) (Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T)) : Prop where
  vacuum : (Φ.vacuum : T.H) = T.Ω
  grade : ∀ v, Φ.grade.sign v = T.U.lor (-1) v
  parity : ∀ i, Φ.parity i = i.1
  Q : ∀ i (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
    (Φ.susy.Q i v : T.H) = ((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • (T.Qb j u : T.H)
  bar : ∀ i (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
    (Φ.susy.bar i v : T.H) = -((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • (T.Q j u : T.H)
  P : ∀ j (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
    (Φ.susy.P j v : T.H) = (if j = 0 then 1 else -1 : ℂ) • (T.U.P j u : T.H)
  smear : ∀ (f : Test), HasCompactSupport ⇑f → ∀ p V z (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
    ((Φ.smear (p, lab T V z) f).act v : T.H) = ext T (part T p V, if p then 0 else z) f u
  continuous : ∀ i u v, Continuous fun x => (Φ.form i).read x u v
  translate : ∀ i x y u v, (Φ.form i).read (x + y) (b.J.translate y u) (b.J.translate y v) = (Φ.form i).read x u v

end Ward

end GoT
