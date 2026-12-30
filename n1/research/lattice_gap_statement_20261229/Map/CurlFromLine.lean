import LatticeGap.Nodes
import CommonRing.CurlLine

/-! `CurlExact` from upstream's `CurlLine.primitive`.

Our `Q̄_+ = δb 1` is upstream's `bar 0`, and `Q̄_- = δb 0` is `bar 1`. The curl of the axial current
`∂_{1+} R_{2+} - ∂_{2+} R_{1+}` is the vector `R` of the line. -/

noncomputable section
open GoT XuGap.NativeSchwartz

namespace LatticeGap.U13curl

variable (T : Theory)

/-- The curl of the axial current, dimension four, dotted weight two. -/
def axialCurl : T.L := T.dd 0 1 (T.bi T.R 1 1) - T.dd 1 1 (T.bi T.R 0 1)

/-- **Open.** The line of Curl identity §1 in the labels of the limit theory: the space of undotted
scalars of dimension four has one highest vector of dotted weight two (`line.mult`), `χ` and its
descendant have the weights of the notes, and `Q̄_- Q̄_+ χ ≠ 0`. -/
structure Input where
  line : CurlLine T.L
  plus : line.bar 0 = T.δb 1
  minus : line.bar 1 = T.δb 0
  current : line.R = axialCurl T
  live : T.δb 0 (T.δb 1 line.χ) ≠ 0
  dim : T.δb 1 line.χ ∈ T.dim 8
  weight : T.LeftScalar 4 (T.δb 1 line.χ)
  highest : ∀ (t : ℂ) (D : SL2), D.1 = !![1, t; 0, 1] → T.rot (1, D) (T.δb 1 line.χ) = T.δb 1 line.χ
  comm : ∀ μ V, T.δb 1 (T.der μ V) = T.der μ (T.δb 1 V)

variable {T}

theorem curl_eq (m : Multiplet T) (h : ∀ μ V, T.δb 1 (T.der μ V) = T.der μ (T.δb 1 V)) :
    T.curl = (-(3 / (2 * T.rb * T.a * epsd 0 1))) • T.δb 1 (axialCurl T) := by
  have d (i j V) : T.δb 1 (T.dd i j V) = T.dd i j (T.δb 1 V) := by
    simp [Theory.dd, h]
  have e (β : Fin 2) : T.bi (fun μ => T.Jb μ 1) β 1 = -T.δb 1 (T.bi T.R β 1) := by
    rw [m.δbR]; simp [epsd, eps]
  rw [axialCurl, map_sub, d, d, Theory.curl, Theory.desc, Theory.desc, e, e]
  simp only [map_smul, map_neg]
  module

/-- **U13, curl.** -/
theorem curlExact (m : Multiplet T) (i : Input T) : CurlExact T := by
  obtain ⟨z, hz⟩ := i.line.primitive (by rw [i.plus, i.minus]; exact i.live)
  rw [i.plus, i.minus, i.current] at hz
  set k : ℂ := -(3 / (2 * T.rb * T.a * epsd 0 1))
  refine ⟨(k * z) • T.δb 1 i.line.χ, (T.dim 8).smul_mem _ i.dim, ⟨fun A => ?_, fun w D hD => ?_⟩,
    fun t D hD => ?_, ?_⟩
  · rw [map_smul, i.weight.1]
  · rw [map_smul, i.weight.2 w D hD, smul_comm]
  · rw [map_smul, i.highest t D hD]
  · rw [curl_eq m i.comm, hz, map_smul, map_smul, smul_smul]


end LatticeGap.U13curl
