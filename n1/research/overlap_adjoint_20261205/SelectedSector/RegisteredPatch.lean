import SelectedSector.SurveySite
import SelectedSector.Shared

/-! Select the threshold inside an arbitrary successful measurable
part of the original central measure. Each retained sector keeps the
full charge theorem on the very registry used in the application. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3900000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q bar} {X₀ : Sites} {g : G}

variable [MeasurableSpace L]
variable {B : SpinKinematics D.P.action} (N : Laws J₀ F) (O : SpinRegister D J₀ B)

def RegisteredGap (R : Bundle D X C) (N : Laws J₀ F) (ξ : ℂ) (d : ℝ) (l : Λ) : Prop :=
  ∃ (hd : Separated (R.raw l).fields) (e : Eligible C (R.spectrum l) (R.raw l).fields),
    let n := R.laws N l hd
    Reconstruction C (n.sector e) Q bar ∧ J₀.calibrated (n.sector e).fields ∧
    (n.registry e).scalar (false,s) = point (R.raw l).fields (false,s) ∧
    (n.registry e).scalar (false,s) ^ 2 = ξ ∧
    (n.registry e).scalar (false,s) ≠ 0 ∧
    PhysicalSector (n.sector e) d

omit [MeasurableSpace L] in
theorem Registered.with_gap {l : Λ} {d : ℝ} (h : Registered R N ξ l) (hn : ξ ≠ 0)
    (g : AtThreshold (R.raw l) C J₀ ξ d) : RegisteredGap R N ξ d l := by
  obtain ⟨hd,e,rec,hc,hv,sq⟩ := h
  let n := R.laws N l hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hg,_⟩ := g
  exact ⟨hd,e,rec,hc,hv,sq,fun hz => hn (by rw [←sq,hz]; norm_num),
    physical (n.sector e) hg.1 hg.2.1 n.state⟩

variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]
variable (t : CommonSurvey R J₀ Z a) (ha : (∫ x, a.val x) = 1)
    (u : Correlations F s I₀ P g X₀)

include t ha u in
theorem CommonSurvey.patch (hn : ξ ≠ 0)
    {M : Set Λ} (hM : MeasurableSet M) {c : ℝ} (hc : c < C.ν.real M)
    (hs : ∀ᵐ l ∂C.ν, l ∈ M → SiteTests R N O I₀ neutral X₀.r l) :
    ∃ A₁ ⊆ M, c < C.ν.real A₁ ∧ ∃ d, PatchGap C R.raw J₀ ξ A₁ d ∧
      ∀ l ∈ A₁, RegisteredGap R N ξ d l := by
  have hh := t.registered N ha u
  obtain ⟨B₁,sub,hB,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  have hb : ∀ᵐ l ∂C.ν, l ∉ B₁ := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using h0
  have eq : M \ B₁ =ᵐ[C.ν] M := by
    filter_upwards [hb] with l hl
    exact propext (show (l ∈ M ∧ l ∉ B₁) ↔ l ∈ M from and_iff_left hl)
  rw [←measureReal_congr eq] at hc
  have he : ∀ᵐ l ∂C.ν, l ∈ M \ B₁ → Realized (R.raw l) C J₀ ξ := by
    filter_upwards [hh,hs] with l hl hm
    exact fun hx => hl.apply N O A.shell hn (hm hx.1)
  obtain ⟨A₁,hA,hc₁,d,hd⟩ := t.sample.shared (hM.diff hB) hc he
  refine ⟨A₁,fun _ hl => (hA hl).1,hc₁,d,hd,fun l hl => ?_⟩
  have hr : Registered R N ξ l := by
    by_contra h
    exact (hA hl).2 (sub h)
  exact hr.with_gap N hn (hd.pure l hl)

#print axioms XuGap.SelectedSector.RegisteredGap
#print axioms XuGap.SelectedSector.Registered.with_gap
#print axioms XuGap.SelectedSector.CommonSurvey.patch
end XuGap.SelectedSector
