import MassLift.Readings

/-! Recover faithfulness from the existing kernel and short-distance leaves. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IsLimitA IsLimitP SepP)
open LatticeDag.Xi (rd)
variable {s : Selection P.R} {q e : ℕ → ℕ}
variable {ω ν : LatticeGap.Xi.Word (P.limit s).T.L → ℂ}
open LatticeDag.FieldNodes
variable {E : Euclid P}

/-- This is the only use of an inequality on the dimension of the
space of null fields. It is the already available direction. -/
theorem small_faithful (pt : PointFunctions P E) (fr : FreeLimit P E)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) (V : Third)
    (hV : (P.limit s).read V.val = 0) : V = 0 := by
  have h := null_bound pt fr s 6
  rw [no_free_kernel, finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero] at h
  have v : V.val ∈ null (E.G s) ⊓ Label.dim 6 :=
    ⟨by rw [← B.ker]; exact LinearMap.mem_ker.2 hV, V.property⟩
  rw [h, Submodule.mem_bot] at v
  exact Subtype.ext v

theorem faithful_of_kernel (l : LatticeFacts P E) (fr : FreeLimit P E)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) (sw : LatticeDag.Xi.SeparatedWords P E)
    (hq : StrictMono q) (he : StrictMono e) (hw : IsLimitA s q e ω) :
    Faithful s ω := by
  refine ⟨?_, small_faithful l.points fr B⟩
  intro V hV
  by_contra hn
  have cl := LatticeDag.Xi.clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have rep := LatticeDag.Xi.rep_of_limit sw s B hq he hw
  obtain ⟨f,w,hs,hne⟩ := LatticeDag.Xi.separating cl rep _ hn
  obtain ⟨u,rfl⟩ := LatticeDag.Xi.lift_word (s := s) B.onto w
  have hp : SepA (f :: tests u) := by
    rw [← LatticeDag.Xi.tests_rd (s := s) u]
    exact hs
  exact hne (hV ⟨f,u,hp⟩)

#print axioms MassLift.small_faithful
#print axioms MassLift.faithful_of_kernel

end MassLift
end
