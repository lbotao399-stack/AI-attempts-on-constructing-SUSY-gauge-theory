import SectorFourth.Shared
import SectorFourth.Seven

/-! A mixture-only sufficient condition for the exact CumulantSectors node. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {p : ℕ → Marks T} {c : Fin 7 → ℂ} {P : Programme}

def readings (T : Theory) (p : Marks T) : Fin 7 → ℂ :=
  fun j => vev T (rows p j)

structure Witness (T : Theory) (p : ℕ → Marks T) (c : Fin 7 → ℂ) : Prop where
  marks : ∀ n, tests T (p n)
  first : ∀ j, Tendsto (fun n => readings T (p n) j) atTop (𝓝 (c j))
  second : ∀ j, Tendsto (fun n => (vev T (square T (rows (p n) j))).re) atTop (𝓝 (‖c j‖^2))
  nonzero : defect c ≠ 0

theorem Witness.common (h : Witness T p c) (hd : Decomposes D) :
    ∃ q : ℕ → ℕ, StrictMono q ∧
      ∀ᵐ a ∂D.μ,
        (∀ j, Tendsto (fun n => readings (D.F a).theory (p (q n)) j) atTop (𝓝 (c j))) ∧
        Tendsto (fun n => defect (readings (D.F a).theory (p (q n)))) atTop (𝓝 (defect c)) := by
  obtain ⟨q,hq,ha⟩ := simultaneous (w := fun j n => rows (p n) j) (c := c) hd
    fun j => ⟨fun n => row_bound (h.marks n) j,h.first j,h.second j⟩
  exact ⟨q,hq,ha.mono fun _ hi => ⟨hi,defect_limit hi⟩⟩

theorem Witness.not_gaussian (h : Witness T p c) (hd : Decomposes D) :
    ∀ᵐ a ∂D.μ, ¬ GaussFour (D.F a).theory := by
  obtain ⟨q,_,ha⟩ := h.common hd
  filter_upwards [ha,hd.operators] with a hx ho hg
  have he : ∀ n, defect (readings (D.F a).theory (p (q n))) = 0 :=
    fun n => wick ho.fields (p := p (q n)) (h.marks (q n)) hg
  apply h.nonzero
  exact tendsto_nhds_unique hx.2 ((tendsto_const_nhds (x := (0:ℂ))).congr' (Eventually.of_forall fun n => (he n).symm))

def MixtureTest (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ p c, Witness (P.limit s).T p c

theorem cumulant_sectors (h : MixtureTest P) : P.CumulantSectors := by
  intro s he D hd
  obtain ⟨p,c,hc⟩ := h s he
  exact hc.not_gaussian hd

theorem nonfree_sectors (h : MixtureTest P) (hr : P.RunningSectors) : P.NonfreeSectors :=
  Programme.nonfreeSectors P hr (cumulant_sectors h)

#print axioms SectorFourth.readings
#print axioms SectorFourth.Witness
#print axioms SectorFourth.Witness.common
#print axioms SectorFourth.Witness.not_gaussian
#print axioms SectorFourth.MixtureTest
#print axioms SectorFourth.cumulant_sectors
#print axioms SectorFourth.nonfree_sectors

end SectorFourth
end
