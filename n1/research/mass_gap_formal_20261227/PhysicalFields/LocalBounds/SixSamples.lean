import LocalBounds.OddPower

/-!
# Six additional null readings per nonempty list

One chosen frame suffices for every offset in a list. Its six
auxiliary readings use the very same compact transfer test and one
of the two permitted offsets. An empty list needs no readings.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {L : Finset UniformGradient.Chart}
    {V : Type*} [AddCommGroup V] [Module ℂ V]

def Compose.sixAt (p : Probe L) : Fin 6 → Probe L :=
  let f := p.c.frame
  let A (z : Z) (h : Retained f.x f.y 1 z) : Probe L :=
    ⟨p.c,p.mem,f.realLine.w,z,Or.inl ⟨rfl,h⟩,p.test,p.support⟩
  let B (z : Z) (h : Retained f.x f.y Complex.I z) : Probe L :=
    ⟨p.c,p.mem,f.imagLine.w,z,Or.inr ⟨rfl,h⟩,p.test,p.support⟩
  ![A f.x (by simp [Retained]), A f.y (by simp [Retained]),
    A (f.x+f.y) (by simp [Retained]), A (f.x-f.y) (by simp [Retained]),
    B (f.x+Complex.I • f.y) (by simp [Retained]), B (f.x-Complex.I • f.y) (by simp [Retained])]

theorem Compose.six_span (p : Probe L) (A : Tri V) (B : Submodule ℂ V)
    (h : ∀ i, diag A (sixAt p i).spinor ∈ B) (u z : Z) : A u z z ∈ B := by
  have hh (q : Probe L) (hq : diag A q.spinor ∈ B) : diag A q.z ∈ B := by
    have eq : bar q.spinor = conj q.factor • bar q.z := by simp [bar,Probe.spinor]
    have a : conj q.factor ≠ 0 := by simpa using q.factor_ne
    unfold diag at hq
    rw [eq] at hq
    simp only [Probe.spinor,map_smul,LinearMap.smul_apply] at hq
    repeat first | rw [B.smul_mem_iff q.factor_ne] at hq | rw [B.smul_mem_iff a] at hq
    exact hq
  have d (i : Fin 6) := hh (sixAt p i) (h i)
  exact UniformGradient.interpolate A B p.c.frame.basis (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) u z

theorem Compose.six_probes (t : Finset (Probe L)) :
    ∃ b : Finset (Probe L), b.card ≤ 6 ∧
      ∀ p ∈ t, ∃ q ∈ t, ∀ i, sixAt q i ∈ b := by
  classical
  by_cases h : t.Nonempty
  · obtain ⟨p,hp⟩ := h
    refine ⟨Finset.univ.image (sixAt p),Finset.card_image_le.trans (by simp),
      fun _ _ => ⟨p,hp,fun i => ?_⟩⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · exact ⟨∅,by simp,fun p hp => (h ⟨p,hp⟩).elim⟩

#print axioms XuGap.Compose.six_span
#print axioms XuGap.Compose.six_probes
end XuGap
