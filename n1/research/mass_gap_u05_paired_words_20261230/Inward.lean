import PairedWords.HalfBox

/-! Each piece may be moved through a full cell, with one choice of direction per coordinate. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}

def inward (s : Direction) (R : ℝ) (v : E4) : Prop :=
  ∀ ν, |v ν| ≤ R ∧ if s ν then 0 ≤ v ν else v ν ≤ 0

theorem step_inside {s : Direction} (hg : tsupport f ⊆ band tr i μ δ ∩ room tr i μ R s)
    (hv : inward s R v) :
    tsupport (shiftT v f) ⊆ band tr i μ (min δ R) := by
  intro x hx ν
  obtain ⟨h₁,h₂⟩ := hg (shiftT_supp hx)
  obtain ⟨a,b⟩ := h₁ ν
  have c := h₂ ν
  change below tr i μ ν + δ ≤ x ν - v ν at a
  change x ν - v ν ≤ tr.side i / 2 - δ at b
  rw [PiLp.sub_apply] at c
  obtain ⟨hd,hv'⟩ := hv ν
  obtain ⟨d,e⟩ := abs_le.mp hd
  have l := min_le_left δ R
  have r := min_le_right δ R
  split at c <;> rename_i hs
  · rw [if_pos hs] at hv'
    constructor <;> linarith
  · rw [if_neg hs] at hv'
    constructor <;> linarith

theorem split_half (h : 8 * R < tr.side i) (hf : Strict tr i μ δ A [(V,f)]) :
    ∃ g : Direction → Test, (∑ s, g s) = f ∧
      ∀ s, tsupport (g s) ⊆ band tr i μ δ ∩ room tr i μ R s := by
  have hc : HasCompactSupport f := compact_support hf.2.1 (List.mem_singleton_self _)
  obtain ⟨g,he,hg⟩ := split_test hc (room tr i μ R) room_open (fun x _ => rooms h x)
  exact ⟨g,he,fun s x hx => ⟨(strict_mark.mp hf).2 (hg s hx).1,(hg s hx).2⟩⟩

def moveCube (R : ℝ) : Set E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm '' Set.Icc (fun _ => -R) (fun _ => R)

theorem compact_cube : IsCompact (moveCube R) :=
  isCompact_Icc.image (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ))

theorem inward.cube {s : Direction} (h : inward s R v) : v ∈ moveCube R :=
  ⟨(WithLp.equiv 2 (Fin 4 → ℝ)) v,
    ⟨fun j => (abs_le.mp (h j).1).1,fun j => (abs_le.mp (h j).1).2⟩,Equiv.symm_apply_apply _ _⟩

#print axioms PairedWords.inward
#print axioms PairedWords.step_inside
#print axioms PairedWords.split_half
#print axioms PairedWords.moveCube
#print axioms PairedWords.compact_cube
#print axioms PairedWords.inward.cube

end PairedWords
end
