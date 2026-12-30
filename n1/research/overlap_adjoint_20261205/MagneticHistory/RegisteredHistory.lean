import ColorRestoration

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open XuGap.ActualNativeTorusWeight (Site torusShift torusShift_onto torusShift_add torusShift_zero)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeTorusWeight (indexNatLength indexNatLength_cast)
open XuGap.ActualStationaryAxialChain948 (Corner Chain edge path)
open XuGap.ActualStationaryAxialChain948 (path_append edge_reverse same_endpoint_corners reachable)
open XuGap.NativeStationaryInheritanceWeight947

/-!
## A step specified before the winding expansion and endpoint restoration
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {σ : HistoryScale} {d : HistoryBlock m n} {p₀ : FineRows m}

structure PrimitiveStep (m n : ℕ) where
  block : HistoryBlock m n
  response : historyLink n → LinkValues m

def PrimitiveStep.finish (s : PrimitiveStep m n) (L : ℕ) : HistoryBlock m n where
  Q := expandedChoices n s.block.Q
  first := s.block.first.complete L s.response (fun _ _ _ _ _ _ => [])
  restore := fun _ _ _ _ _ _ => []
  linear := s.block.linear
  quadratic := s.block.quadratic

def PrimitiveStep.run (s : PrimitiveStep m n) (L : ℕ) := (s.finish L).withColor

structure InputEstimates (s : PrimitiveStep m n) (σ : HistoryScale) (p : FineRows m) : Prop where
  side : m = σ.L*n
  large : σ.N ≤ n
  particle : EndEnvelope σ.positive s.block.first.shift s.block.first.Ep σ.f.c σ.f.B
  hole : EndEnvelope σ.positive s.block.first.shift s.block.first.Eh σ.f.c σ.f.B
  curl : s.block.first.expCurls σ.L σ.f.c σ.f.C
  link : ∃ D : ℝ, 0 ≤ D ∧ periodPrice σ.L D ≤ σ.D ∧ ∀ y x i j, ‖s.response y x i j‖ ≤ D
  one : linkBound s.block.linear.jets (21*σ.g.c) σ.g.before
  two : fullRows p.first σ σ.g → fullRows ((s.run σ.L).coarse p.first) σ σ.g →
    linkBound (s.block.quadratic p.first ((s.run σ.L).coarse p.first)).jets (21*σ.h.c) σ.h.before

structure InputEquations (s : PrimitiveStep m n) (L : ℕ) (p : FineRows m) : Prop where
  diagonal : endDiagonal s.block.first.Eh
  response : linkCovariant s.response
  ordinary : ∀ i z B, z.long = false →
    ∑ q, s.block.first.Ψ z q * (s.block.first.output i z q).principal B =
      z.principal (applyLinks s.response B)
  one : gaugeBlind s.block.linear.jets
  two : gaugeBlind (s.block.quadratic p.first ((s.run L).coarse p.first)).jets

theorem InputEquations.resolves {s : PrimitiveStep m n} (e : InputEquations s L p₀) :
    (s.finish L).first.resolves s.response ∧ (s.finish L).second.resolves s.response := by
  have g := s.block.first.all_resolved e.response e.ordinary L (fun _ _ _ _ _ _ => [])
  exact ⟨g,g⟩
end

/-!
## Derive the complete primitive transfer from the original four bounds
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {σ : HistoryScale} {d : HistoryBlock m n} {p₀ : FineRows m}

variable {d₀ : PrimitiveStep m n}

theorem InputEstimates.accepts (h : InputEstimates d₀ σ p₀) :
    CompatibleStep σ (d₀.run σ.L) p₀ := by
  obtain ⟨D,w,b,e⟩ := h.link
  have f : BlockInputs σ.positive (d₀.finish σ.L).first σ.f.c σ.f.B σ.f.C (periodPrice σ.L D) :=
    d₀.block.first.complete_inputs _ h.side h.particle h.hole h.curl w e
  refine ⟨h.large,(d₀.finish σ.L).first.inputs_attach ?_,
    d₀.block.linear.pay σ.g h.one,fun a u => LinkPart.pay _ σ.h (h.two a u)⟩
  refine ⟨f.side,f.particle,f.hole,f.curl,?_⟩
  exact fun p t => (f.winding p t).trans (mul_le_mul_of_nonneg_right b (by positivity))

theorem InputEstimates.estimate (h : InputEstimates d₀ σ p₀) (q : p₀.valid σ) :
    let v := (d₀.run σ.L).act p₀
    v.valid σ ∧ v.mass₁ σ ≤ σ.g.price 1+(1/2:ℝ)*p₀.mass₁ σ ∧
      v.mass₂ σ ≤ σ.h.price 2+(1/2:ℝ)*p₀.mass₂ σ :=
  h.accepts.propagate q

def PrimitiveStep.inherited (s : PrimitiveStep m n) (r : GraphPart m k)
    (B : LinkValues n) :=
  s.block.first.Epᴴ * leading r.terms (applyLinks s.response B) * s.block.first.Eh

theorem InputEquations.leading_one (e : InputEquations d₀ σ.L p₀)
    (h : InputEstimates d₀ σ p₀) (q : p₀.valid σ) (B : LinkValues n) :
    leading ((d₀.run σ.L).act p₀).first.terms B =
      linkPolynomial d₀.block.linear.jets B + d₀.inherited p₀.first B :=
  (d₀.finish σ.L).first.taylor e.diagonal e.resolves.1 p₀.first d₀.block.linear
    (h.accepts.linear_step q) (σ.g.pos σ.f).le e.one B

theorem InputEquations.leading_two (e : InputEquations d₀ σ.L p₀)
    (h : InputEstimates d₀ σ p₀) (q : p₀.valid σ) (B : LinkValues n) :
    let v := (d₀.run σ.L).act p₀
    leading v.second.terms B =
      linkPolynomial (d₀.block.quadratic p₀.first v.first).jets B + d₀.inherited p₀.second B :=
  (d₀.finish σ.L).second.taylor e.diagonal e.resolves.2 p₀.second
    (d₀.block.quadratic p₀.first ((d₀.run σ.L).coarse p₀.first))
    (h.accepts.quadratic_step q) (σ.h.pos σ.f).le e.two B
end

/-!
## The two nested Taylor equations along all prefixes of the same primary history
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {σ : HistoryScale} {d : HistoryBlock m n} {p₀ : FineRows m}

variable {d₀ : PrimitiveStep m n}

structure PrimaryHistory where
  depth : ℕ
  side : ℕ → ℕ
  pos : ∀ i, 0 < side i
  data : ∀ i, i < depth → PrimitiveStep (side i) (side (i+1))

instance PrimaryHistory.nonzero (t : PrimaryHistory) (i : ℕ) : NeZero (t.side i) :=
  ⟨(t.pos i).ne'⟩

def PrimaryHistory.build (t : PrimaryHistory) (L : ℕ) : Blocking where
  depth := t.depth
  side := t.side
  pos := t.pos
  step i v := (t.data i v).run L

def PrimaryHistory.applies (t : PrimaryHistory) (σ : HistoryScale) :=
  ∀ i, ∀ v : i < t.depth, InputEstimates (t.data i v) σ ((t.build σ.L).atLevel i)

def PrimaryHistory.equations (t : PrimaryHistory) (L : ℕ) :=
  ∀ i, ∀ v : i < t.depth, InputEquations (t.data i v) L ((t.build L).atLevel i)

theorem PrimaryHistory.bound {t : PrimaryHistory} (h : t.applies σ) :
    (t.build σ.L).accepts σ := fun i v => (h i v).accepts

theorem PrimaryHistory.both {t : PrimaryHistory} (h : t.applies σ) (e : t.equations σ.L)
    (i : ℕ) (v : i < t.depth) (B : LinkValues (t.side (i+1))) :
    let u := t.data i v
    let p := (t.build σ.L).atLevel i
    let q := (t.build σ.L).atLevel (i+1)
    leading q.first.terms B =
      linkPolynomial u.block.linear.jets B + u.inherited p.first B ∧
    leading q.second.terms B =
      linkPolynomial (u.block.quadratic p.first q.first).jets B + u.inherited p.second B := by
  have z := (t.build σ.L).valid (t.bound h) i v.le
  have k := (t.build σ.L).next v
  dsimp only
  rw [k]
  exact ⟨(e i v).leading_one (h i v) z B,(e i v).leading_two (h i v) z B⟩

theorem PrimaryHistory.travel {t : PrimaryHistory} (h : t.applies σ) :
    t.side 0 = σ.L^t.depth * t.side t.depth :=
  (t.build σ.L).sides (t.bound h) t.depth le_rfl
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.InputEquations.resolves
#print axioms XuGap.MagneticGrid.InputEstimates.accepts
#print axioms XuGap.MagneticGrid.InputEstimates.estimate
#print axioms XuGap.MagneticGrid.InputEquations.leading_one
#print axioms XuGap.MagneticGrid.InputEquations.leading_two
#print axioms XuGap.MagneticGrid.PrimaryHistory.bound
#print axioms XuGap.MagneticGrid.PrimaryHistory.both
#print axioms XuGap.MagneticGrid.PrimaryHistory.travel
