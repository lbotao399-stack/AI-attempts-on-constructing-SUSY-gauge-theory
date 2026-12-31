import ActualFirstCommonCoverRead432
import ActualFirstPhysicalLocalGradientDefect432

/-! One actual common cover potential for the true tree path AND
all original reference Q1 hard reads. Every actual stored edge
has both endpoint lifts in that same inner rectangle, and all
local signed square control is by actual E1 fine faces in the
larger physical rectangle. Conservative fixed-first radius. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))

/-- Actual canonical route for a bounded four-dimensional cover
lift has length at most 4R, before any torus endpoint reduction. -/
theorem actualCanonicalCoverRectLength432 (R:ℕ)(d:ActualPhysicalCoverRectLift432 R):
    (canonicalRoute d.val).length≤4*R:=by
  rw [canonicalRoute_length]
  calc
    _≤∑μ:Fin 4,R:=by
      apply Finset.sum_le_sum
      intro μ _
      have h:((d.val μ).natAbs:ℤ)≤(R:ℤ):=by
        simpa [Int.natCast_natAbs] using d.property μ
      exact_mod_cast h
    _=_:=by simp [nsmul_eq_mul,mul_comm]

/-- Full cap on actual common physical residual A−dφ at every
literal stored read needed by this exact tree-edge/Q1 insertion.
Choose outer radius S≥12R+3 to cover the conservative native local
same-lift quadratic swap proof. No global curl bound. -/
theorem actualFirstCommonCoverResidualBound432
    (cutHard:Paper.Lattice (N*2))(A:FirstStationaryPotential (N*2))
    (e:FineLink N)(b:Option (Paper.Lattice M×Fin 4))
    (hroot:ActualFirstCommonRootAligned432 step cutN tree e b)
    (R S:ℕ)(hR:actualFirstCommonTreeQ1PrefixCap432 step hNM cutN cutOut Ucopy T tree e b+1≤R)
    (hside:2*R<(N*2).val)(hS:12*R+3≤S)
    (D:ℝ)(hD:0≤D)
    (hCurl:∀x:Paper.Lattice (N*2),
      (∃u:ActualPhysicalCoverRectLift432 S,actualPhysicalCoverPoint432 (tree.root e.1) u.val=x)→
      ∀p:HistTwo,∀c:Fin 3,|actualOrdinaryStationaryF1 A (x,p,c)|≤D):
    let φ:=actualPhysicalCoverPotential432 A (tree.root e.1) R
    ∀l∈actualFirstCommonTreeQ1ReadSet432 step hNM cutN cutOut Ucopy T tree e b,
      ∀c:Fin 3,|(A-actualPhysicalGradient432 φ) (l,c)|≤(S:ℝ)^2*D:=by
  intro φ l hl c
  obtain ⟨d,d',hx,hd'⟩:=actualFirstCommonTreeQ1CoverLifts432 step hNM cutN cutOut Ucopy T tree
    e b hroot R hR l hl
  have hlen:(canonicalRoute d.val++[.inl l.2]).length+2*(canonicalRoute d'.val).length+2≤S:=by
    simp only [List.length_append,List.length_cons,List.length_nil]
    have h1:=actualCanonicalCoverRectLength432 R d
    have h2:=actualCanonicalCoverRectLength432 R d'
    omega
  have hb:=actualFirstPhysicalLocalGradientDefect432 cutHard A c (tree.root e.1) R S hside
    d d' l.2 hd' hlen D hD (fun x hx p=>hCurl x hx p c)
  rw [hx] at hb
  have hpow:((canonicalRoute d.val++[.inl l.2]).length+
      2*(canonicalRoute d'.val).length:ℕ)≤S:=by omega
  exact hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpow) 2) hD)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCommonCoverResidualBound432
