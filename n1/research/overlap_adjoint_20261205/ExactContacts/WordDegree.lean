import ExactContacts.LetterDegree

/-!
# Every raw polynomial of fixed engineering dimension on one link curve
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {D : ℝ → ℝ} {V : ℝ → Config n}

theorem word_section (h : Quadratic D) (u : Curve D V) (a : ℝ) (x : Site n)
    (l : List Factor) :
    Section D (wordWeight l) fun t => scalarPart (polyAt a (V t) x (word l)) := by
  induction l with
  | nil =>
    simp only [word,List.map_nil,List.prod_nil,map_one]
    exact Section.const h _ _
  | cons p ps ih =>
    have e : word (p::ps) = FreeAlgebra.ι ℂ p * word ps := by simp [word]
    have j : wordWeight (p::ps) = p.1.weight + wordWeight ps := by simp [wordWeight]
    simp only [e,j,map_mul]
    exact (factor_section h u a x p).mul ih

theorem raw_section (h : Quadratic D) (u : Curve D V) (a : ℝ) (x : Site n)
    {P : Raw} (v : P ∈ rawDim d) :
    Section D d fun t => scalarPart (polyAt a (V t) x P) := by
  induction v using Submodule.span_induction with
  | mem P w =>
    obtain ⟨l,_,j,rfl⟩ := w
    exact (word_section h u a x l).up h j
  | zero =>
    simp only [map_zero]
    exact Section.const h _ _
  | add P Q _ _ s r =>
    simp only [map_add]
    exact s.add r
  | smul z P _ s =>
    simp only [map_smul,smul_eq_mul]
    exact s.scale z

theorem plaquette_section (u : Curve D V) (x : Site n) (μ ν : Fin 4) :
    Plane D 4 (fun t => plaquette (V t) x μ ν) :=
  (((u (x,μ)).mul (u (advance x μ,ν))).mul
    (u (advance x ν,μ)).starred).mul (u (x,ν)).starred

theorem face_section (h : Quadratic D) (u : Curve D V) (x : Site n) :
    Section D 8 (fun t => (face (V t) x 0 1:ℂ)) := by
  have w := (plaquette_section u x 0 1).trace
  simp only [face,Complex.ofReal_sub,Complex.ofReal_mul,pow_two]
  exact (Section.const h _ _).sub (w.mul w)

theorem four_section (h : Quadratic D) (u : Curve D V) (x : Site n) :
    Section D 8 (fun t => (fourFaces (V t) x 0 1:ℂ)) := by
  simp only [fourFaces,Complex.ofReal_add]
  exact ((face_section h u x).add (face_section h u (retreat x 1))).add
    ((face_section h u (retreat x 0)).add (face_section h u (retreat (retreat x 0) 1)))

end ExactContacts.Fluctuation
