import SectorGap.WordLimits
import SectorGap.WordBasis
import LatticeDag.Split.Charges.WardLeaves
import LatticeDag.Parity

/-!
# The front measurements separate exactly the reconstructed quotient

The same large-torus functionals work for all thinnings. The count
comes from the given short-distance frame at a single scale.
-/

noncomputable section
namespace SectorGap.Handoff
open Filter Topology Module GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel

variable {P : Programme} {E : Euclid P} {X : Auxiliary P} {s : Selection P.R}

def level (n : ℕ) (p : Label →ₗ[ℂ] ℂ) : Label.dim n →ₗ[ℂ] ℂ :=
  p.comp (Label.dim n).subtype

def readAt (s : Selection P.R) (n : ℕ) : Label.dim n →ₗ[ℂ] (P.limit s).T.L :=
  (P.limit s).read.comp (Label.dim n).subtype

def raiseLabel (o : Ops) (n : ℕ) (μ : Fin 4) :
    Label.dim n →ₗ[ℂ] Label.dim (n+2) :=
  ((o.der μ).comp (Label.dim n).subtype).codRestrict _
    fun v => o.der_dim μ n v v.property

structure Chart (X : Auxiliary P) (s : Selection P.R) (o : Ops) where
  A : Front → Label →ₗ[ℂ] ℂ
  lim : ∀ g V, Tendsto (fun a => large X s a g V) tails (𝓝 (A g V))
  zero : ∀ V, (P.limit s).read V = 0 → ∀ g, A g V = 0
  detect : ∀ V, (∀ g, A g V = 0) → (P.limit s).read V = 0
  rank : ∀ n, dimF n + finrank ℂ (LinearMap.ker (readAt s n)) = finrank ℂ (Label.dim n)
  null_der : ∀ μ V, (P.limit s).read V = 0 → (P.limit s).read (o.der μ V) = 0
  parts : ∀ μ g V, A (g.diff μ) V = -A g (o.der μ V)

theorem chart (l : LatticeFacts P E) (cl : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (mass : MassZero X)
    (fr : ShortDistanceFrame freeM P) (energy : P.VacuumEnergyZero)
    (leaves : PeriodicLimits X) (s : Selection P.R) :
    Nonempty (Chart X s (E.o s)) := by
  have B := built l cl ch s
  obtain ⟨frame,_⟩ := fr s (energy s) (lorentzRestored_of_leaves l cl ch s (energy s)).1
  obtain ⟨q,e,hq,he,cv⟩ := leaves s (energy s)
  let ω := omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  have L : WardLabels.Local (P.limit s).T ω :=
    WardLabels.local_of_limit l cl ch words s hq he (limitA words s B hq he cv.wordsA)
  have sep (g : Front) : SepA (g.f :: tests (rd s g.l)) := by
    rw [tests_rd]
    exact g.valid
  let F (g : Front) : (P.limit s).T.L →ₗ[ℂ] ℂ :=
    { toFun := fun v => ω ((v,g.f) :: rd s g.l)
      map_add' := fun v w => WardLabels.w_add L (V := v) (W := w) (sep g)
      map_smul' := fun c v => WardLabels.w_smul L (V := v) c (sep g) }
  refine ⟨⟨fun g => (F g).comp (P.limit s).read, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g v
    apply to_limit.mp
    have hd : SepA (tests ((v,g.f) :: g.l)) := g.valid
    exact ((mass s _ hd).add (OneMap.tiny_words words s B hd)).congr
      fun i N => sub_add_sub_cancel _ _ _
  · intro v hv g
    rw [LinearMap.comp_apply,hv,map_zero]
  · intro v hv
    by_contra h
    obtain ⟨f,w,hw,ne⟩ := L.sep _ h
    obtain ⟨a,rfl⟩ := lift_word (s := s) B.onto w
    change SepA (f :: tests (rd s a)) at hw
    rw [tests_rd] at hw
    exact ne (hv ⟨f,a,hw⟩)
  · intro n
    rw [readAt,LinearMap.ker_comp]
    exact FiniteRank.count (Label.dim n) (P.limit s).read (B.dim n) (frame.J n 0)
  · intro μ V h
    rw [← B.der,h,map_zero]
  · intro μ g V
    change ω (((P.limit s).read V, partialT μ g.f) :: rd s g.l) =
      -ω (((P.limit s).read ((E.o s).der μ V), g.f) :: rd s g.l)
    rw [← B.der,WardLabels.w_der L μ (sep g),neg_neg]

namespace Chart
variable {o : Ops} (H : Chart X s o)

def atLevel (n : ℕ) (g : Front) := level n (H.A g)

theorem dual {n : ℕ} (T : Table n) : Calibrated X s T ↔ T.Dual (H.atLevel n) :=
  ⟨fun h i j => tendsto_nhds_unique (H.lim (T.probe i) (T.x j)) (h i j), by
    intro h i j
    rw [← h i j]
    exact H.lim (T.probe i) (T.x j)⟩

include H

theorem calibrate (n : ℕ) : ∃ T : Table n, Calibrated X s T := by
  have eq : (⨅ g, LinearMap.ker (H.atLevel n g)) = LinearMap.ker (readAt s n) := by
    ext x
    rw [Submodule.mem_iInf,LinearMap.mem_ker]
    exact ⟨fun h => H.detect x fun g => LinearMap.mem_ker.mp (h g),
      fun h g => LinearMap.mem_ker.mpr (H.zero x h g)⟩
  have h := H.rank n
  rw [← eq] at h
  obtain ⟨T,t⟩ := Panel.build (H.atLevel n) h
  exact ⟨T,(H.dual T).mpr t⟩

theorem coordinates {n : ℕ} (T : Table n) (t : Calibrated X s T)
    (y : (P.limit s).T.L) (hy : y ∈ (Label.dim n).map (P.limit s).read) :
    ∃ c : Fin (dimF n) → ℂ, (P.limit s).read
      (↑(∑ k, c k • T.x k) : Label) = y := by
  obtain ⟨v,hv,rfl⟩ := hy
  let x : Label.dim n := ⟨v,hv⟩
  have d := (H.dual T).mp t
  have h : x - T.expand (H.atLevel n) x ∈ LinearMap.ker (readAt s n) := by
    rw [d.joint (π := readAt s n) (fun w hw g => H.zero w hw g) (H.rank n)]
    exact LinearMap.mem_ker.mpr (d.project x)
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at h
  exact ⟨fun k => H.atLevel n (T.probe k) x,h.symm⟩

end Chart
#print axioms SectorGap.Handoff.chart
#print axioms SectorGap.Handoff.Chart.dual
#print axioms SectorGap.Handoff.Chart.calibrate
#print axioms SectorGap.Handoff.Chart.coordinates
end SectorGap.Handoff
