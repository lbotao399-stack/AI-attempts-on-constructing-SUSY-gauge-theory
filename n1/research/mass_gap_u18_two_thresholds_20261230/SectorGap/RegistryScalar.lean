import SectorGap.MomentTest
import SectorGap.MatchBox
import SectorGap.PhysicalSource
import SectorGap.FourCharges
import SectorGap.Particles

/-!
# The measured scalar belongs to the selected U18 registry

The input profiles, period, vacuum and inserted integral below are fixed
before the selected sector. A finite-moment subtraction supplies both
vacuum bounds. Any other prescription satisfying them on the same
path is also accepted.
-/

noncomputable section
open GoT GoT.Ward LatticeGap LatticeGap.Xi LatticeDag XuGap Filter
open scoped Topology

namespace SectorGap

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R}
    {V : Label} {δ t : ℝ} {T : Theory}
    {H W L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] {S : JointSpectrum H}

theorem PairPath.nonzero (p : PairPath) (h : p.Reads X s V δ t)
    (G : ActualRNU18Registry S W L) (i : Bool × W) (eq : (G.scalar i)^2 = (t:ℂ))
    {w : ℕ → ℕ → ℝ} {C : ℝ}
    (hw : Prices.Vacuum boxes (p.along s (partition X)) (p.along s w) C) :
    G.scalar i ≠ 0 := by
  letI := boxes_nonempty
  obtain ⟨b,hb,Hb⟩ := (p.prices h w C).mp hw
  have hc : 0 < C := by
    obtain ⟨_,h₀,h₁,_⟩ := Hb.exists
    exact h₀.trans_le h₁
  let Z := p.along s (partition X)
  let N := p.along s (inserted X)
  let u := p.along s w
  have bound : ∀ᶠ j in boxes, 0 < Real.exp (-(u j))*Z j ∧
      Real.exp (-(u j))*Z j ≤ C ∧ b ≤ ∑ _a : Unit, Real.exp (-(u j))*N j := by
    simpa only [Fintype.sum_unique] using Hb
  refine G.nonzero i boxes Z u (fun _ : Unit => N) C b X.d hc hb X.d_pos bound
    (fun _ => p.u/X.d^4) (fun _ => p.v/X.d^4)
    (fun _ => div_nonneg p.hu.le (by positivity)) (fun _ => div_nonneg p.hv.le (by positivity))
    t t rfl ?_ eq
  intro a
  rw [p.matches_volume X.d_pos,← mul_assoc]
  exact h.2.2.2.2.2.1

open MatchBox LatticeDag.Energy

set_option maxHeartbeats 3000000 in
/-- Replay the original client with the compensated magnetic integral
and the very same profile limits. Both sector slots are carried by u. -/
theorem PairPath.priced_gap (p : PairPath) (h : p.Reads X s V δ t)
    (A : Continuum T) (G : ActualRNU18Registry A.M.J (Lab T) SL2)
    (i j : Bool × Lab T) (eq : (G.scalar i)^2 = (t:ℂ))
    (u : Tagged.Bundle G.sector i j (G.scalar i))
    {w : ℕ → ℕ → ℝ} {C : ℝ}
    (hw : Prices.Vacuum boxes (p.along s (partition X)) (p.along s w) C) :
    ∃ d, Terminal G.sector d := by
  letI := boxes_nonempty
  obtain ⟨g₁,g₂,g₃⟩ := WardProof.GroupFacts
  obtain ⟨b,hb,Hb⟩ := (p.prices h w C).mp hw
  have hc : 0 < C := by
    obtain ⟨_,h₀,h₁,_⟩ := Hb.exists
    exact h₀.trans_le h₁
  let Z := p.along s (partition X)
  let N := p.along s (inserted X)
  let a := p.along s w
  have bound : ∀ᶠ k in boxes, 0 < Real.exp (-(a k))*Z k ∧
      Real.exp (-(a k))*Z k ≤ C ∧ b ≤ ∑ _x : Unit, Real.exp (-(a k))*N k := by
    simpa only [Fintype.sum_unique] using Hb
  have lim : ∀ _x : Unit, Tendsto (fun k => N k/Z k) boxes
      (𝓝 (t*(X.d^8*(p.u/X.d^4)*(p.v/X.d^4)))) := by
    intro x
    rw [p.matches_volume X.d_pos,← mul_assoc]
    exact h.2.2.2.2.2.1
  let L := u.L
  obtain ⟨_,d,hd,hp,r,out⟩ :=
    XuGap.NativeSchwartz.actualRNU18TerminalFromSource G L.operators L.anchors (Tagged.R u.C)
      L.read L.grade L.part L.add L.project L.detect (Tagged.unturn u.F.Q) (Tagged.unturn u.F.bar)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) u.F.J (fun _ _ => rfl) L.current
      (XuGap.NativeSchwartz.fzStress u.F 2) u.M u.conjugate (Tagged.original_blocks u.F)
      u.ward i (L.grading u.parity) u.cap u.circle u.right u.left u.chiral
      boxes Z a (fun _ : Unit => N) C b X.d hc hb X.d_pos bound
      (fun _ => p.u/X.d^4) (fun _ => p.v/X.d^4)
      (fun _ => div_nonneg p.hu.le (by positivity)) (fun _ => div_nonneg p.hv.le (by positivity))
      t t rfl lim eq
  exact ⟨d,Tagged.terminal_of_return G hd hp r out⟩

def RegisteredScalar (t : ℝ) : Prop :=
  ∀ (T : Theory) (A : Continuum T) (G : ActualRNU18Registry A.M.J (Lab T) SL2),
    A.M.Z = G.sector → ∀ i, G.scalar i ^ 2 = (t:ℂ) → G.scalar i ≠ 0 ∧
    ∀ j, Nonempty (Tagged.Bundle G.sector i j (G.scalar i)) → ∃ d, Terminal G.sector d

theorem PairPath.register (p : PairPath) (h : p.Reads X s V δ t)
    {w : ℕ → ℕ → ℝ} {C : ℝ}
    (hw : Prices.Vacuum boxes (p.along s (partition X)) (p.along s w) C) :
    RegisteredScalar t := by
  intro T A G _ i eq
  refine ⟨p.nonzero h G i eq hw,?_⟩
  rintro j ⟨u⟩
  exact p.priced_gap h A G i j eq u hw

/-- Evaluate the prescribed subtraction on the same selected path.
The auxiliary size and the endpoint comparisons are explicit conditions.
No further lower bound on a vacuum appears in this statement. -/
def SmallProfile (X : Auxiliary P) (p : PairPath) (s : Selection P.R) (t : ℝ) : Prop :=
  ∀ {fam : CouplingFamily} {a : ℝ} {u c : ℕ → ℕ} {hu : StrictMono u} {hc : StrictMono c},
    Fitted fam a u c hu hc P →
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ Track fam a P (u ∘ q) (c ∘ e) ∧
      ∀ {j l K r : ℕ} {D : Disk fam} {C : ℝ} {B : ℕ → ℕ → ℂ → ℂ},
        Lattices fam j l → Formulas D B → EnergyGrid.Local D l K C → r < l*K →
        X.d = 3 ^ r → Bracket fam P r (c ∘ e) →
        ∃ y U, Identifies X fam r (c ∘ e) y ∧ 0 < U ∧
          (Covered X ↔ ∃ b > 0, Window.Cover
            (fun i N => b ≤ Real.exp (-weight D r (c ∘ e) y i N) * inserted X i N)) ∧
          (MarkedLower X ↔ ∃ b > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
            b ≤ Real.exp (-weight D r (c ∘ e) y i N) * inserted X i N) ∧
          Prices.Insert boxes (p.along s (partition X)) (p.along s (inserted X))
            (p.along s (weight D r (c ∘ e) y)) U ∧ RegisteredScalar t

theorem PairPath.small (p : PairPath) (h : p.Reads X s V δ t) :
    SmallProfile X p s t := by
  intro fam a u c hu hc fit
  obtain ⟨q,e,hq,he,k⟩ := track fit
  refine ⟨q,e,hq,he,k,?_⟩
  intro j l K r D C B lat form g hr hd b
  obtain ⟨y,i⟩ := identify lat form g.coupling hd k.spacing b
  obtain ⟨U,hU,f,hf,lo⟩ := MatchBox.vacuum form g hr i
  have w : Prices.Vacuum boxes (p.along s (partition X))
      (p.along s (weight D r (c ∘ e) y)) U := by
    refine ⟨f,hf,?_⟩
    have raw : ∀ᶠ m in atTop, ∀ᶠ N in atTop,
        f ≤ Real.exp (-weight D r (c ∘ e) y m N) * partition X m N ∧
        Real.exp (-weight D r (c ∘ e) y m N) * partition X m N ≤ U :=
      mem_curry_iff.mp lo
    exact p.cofinal s raw
  exact ⟨y,U,i,hU,MatchBox.cover_iff form g hr i,MatchBox.marked_iff form g hr i,(p.prices h _ _).mp w,
    p.register h w⟩

/-- A particular price on every box, including geometries outside
the family comparison. Its moments only involve the unmarked weight
at gauge parameter zero. -/
def MomentProfile (X : Auxiliary P) (p : PairPath) (s : Selection P.R) (t : ℝ) : Prop :=
  (∀ i N, 1 ≤ Real.exp (-MomentTest.exponent X i N) * partition X i N ∧
    Real.exp (-MomentTest.exponent X i N) * partition X i N ≤ 2) ∧
  Prices.Insert boxes (p.along s (partition X)) (p.along s (inserted X))
    (p.along s (MomentTest.exponent X)) 2 ∧ RegisteredScalar t

theorem PairPath.moments (p : PairPath) (h : p.Reads X s V δ t) :
    MomentProfile X p s t := by
  have w : Prices.Vacuum boxes (p.along s (partition X))
      (p.along s (MomentTest.exponent X)) 2 :=
    ⟨1,zero_lt_one,Eventually.of_forall fun j =>
      MomentTest.price X (s.p (p.q j.1)) (s.c (p.e j.2))⟩
  exact ⟨MomentTest.price X,(p.prices h _ _).mp w,p.register h w⟩

/-- The same cofinal maps price every candidate in every sector. -/
def ProfileTest (X : Auxiliary P) (s : Selection P.R) (V : Label) (δ t : ℝ) : Prop :=
  ∃ p : PairPath, p.Reads X s V δ t ∧ MomentProfile X p s t ∧ SmallProfile X p s t ∧
    ∀ (w : ℕ → ℕ → ℝ) (C : ℝ),
    (Prices.Vacuum boxes (p.along s (partition X)) (p.along s w) C ↔
      Prices.Insert boxes (p.along s (partition X)) (p.along s (inserted X)) (p.along s w) C) ∧
    (Prices.Vacuum boxes (p.along s (partition X)) (p.along s w) C → RegisteredScalar t)

theorem profile_test (h : Response X s V δ t) : ProfileTest X s V δ t := by
  obtain ⟨p,hp⟩ := PairPath.path h
  exact ⟨p,hp,p.moments hp,p.small hp,fun w C => ⟨p.prices hp w C,
    fun hw => p.register hp hw⟩⟩

theorem ProfileTest.paid (h : ProfileTest X s V δ t) : RegisteredScalar t := by
  obtain ⟨_,_,a,_⟩ := h
  exact a.2.2

/-- Transport the very threshold returned by the source call. It need
not lie below the threshold of the point-scalar call. -/
theorem NativeWitness.returned {h : SYM T} {A : Continuum T} {e d : ℝ}
    (k : NativeWitness h A e) (a : Terminal A.M.Z d) : NativeWitness h A d := by
  obtain ⟨hd,g,c,hp,cut,r,s⟩ := a
  refine ⟨k.normalized,k.decay,same_threshold h A.M hd r s,g,c,hp,?_,r,s,k.pin⟩
  intro v
  rw [cut,A.M.vacuum]

/-- Both chiral conventions with their precise field names. Retain
the original registry also in the compensated-source application. -/
def AtRegistry (h : SYM T) (A : Continuum T) (U : T.L) (x y : ℂ) (e : ℝ) : Prop :=
  ∃ G : ActualRNU18Registry A.M.J (Lab T) SL2,
    A.M.Z = G.sector ∧ Terminal G.sector e ∧
    G.scalar (false,lab T U 0) = x ∧ G.scalar (Continuum.tag T U) = x ∧
    (G.scalar (Continuum.tag T U)) ^ 2 = y ∧ G.scalar (Continuum.tag T U) ≠ 0 ∧
    Nonempty (Tagged.Bundle G.sector (Continuum.tag T U) (false,lab T U 0)
      (G.scalar (Continuum.tag T U))) ∧
    ∃ d, Terminal G.sector d ∧ NativeWitness h A d ∧ Charges.Four A d ∧ OddExcitation T d ∧
      ∀ v, A.M.J.cut e v = A.M.J.cut d v

theorem at_registry (A : Continuum T) {U : T.L} {x y q : ℂ} {e : ℝ}
    {h : SYM T} (a : PhysicalSource h A U q x y)
    (p : PointSignal A U x) (k : NativeWitness h A e)
    (r : (y.re : ℂ) = y) (priced : RegisteredScalar y.re) : AtRegistry h A U x y e := by
  obtain ⟨G,g⟩ := A.registered
  obtain ⟨_,_,_,_,val,sq,_,nz,_,_,_,_,_,_,_,_,_,⟨u⟩⟩ := a
  have same (i : Bool × Lab T) : G.scalar i =
      (A.M.Z.fields.form i).read 0 A.M.Z.fields.vacuum A.M.Z.fields.vacuum := by
    rw [g,G.sameVacuum]
    exact G.sameScalar i
  have tag : G.scalar (Continuum.tag T U) = A.reading U := same _
  have eq : (G.scalar (Continuum.tag T U)) ^ 2 = y := by rw [tag,sq]
  have input := Tagged.on_registry (G := G) g u
  have out : Terminal G.sector e := by rw [← g]; exact k.terminal
  refine ⟨G,g,out,(same _).trans (p 0),tag.trans val,eq,?_,input,?_⟩
  · rw [tag]; exact nz
  obtain ⟨d,hd⟩ := (priced T A G g _ (eq.trans r.symm)).2 _ input
  have w := k.returned (show Terminal A.M.Z d by rw [g]; exact hd)
  exact ⟨d,hd,w,Charges.four A h w.physical,excitation h w.physical,
    fun v => (k.cut v).trans (w.cut v).symm⟩

end SectorGap

#print axioms SectorGap.PairPath.nonzero
#print axioms SectorGap.PairPath.priced_gap
#print axioms SectorGap.PairPath.register
#print axioms SectorGap.PairPath.small
#print axioms SectorGap.PairPath.moments
#print axioms SectorGap.ProfileTest.paid
#print axioms SectorGap.profile_test
#print axioms SectorGap.NativeWitness.returned
#print axioms SectorGap.at_registry
