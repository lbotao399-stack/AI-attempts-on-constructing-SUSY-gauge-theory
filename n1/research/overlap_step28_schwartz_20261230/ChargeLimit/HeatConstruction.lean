import ChargeLimit.HeatProjection
import ChargeLimit.NativeConstruction

/-! Insert the carrier test into the signed reconstruction. There are no
independent normalization, reflection, vacuum bound, spectral or envelope
tests here. The short-distance and Ward conditions are still inputs. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

open Reconstruction Coordinates Reflection Rotation
variable {V : UnitEnd K} {L : Regulators} {z y w : ℂ}

theorem Rows.unit (A : Rows K) (V : UnitEnd K) : (A.data V.ends).moment [] = 1 := by
  apply tendsto_nhds_unique (A.run_limit V.strong shrinks_uniform [])
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => V.ends.one.symm)

namespace Reads
variable (h : Reads L.table A V.ends) (hc : L.Converges)
include h hc

theorem normalized : ∀ᶠ n in atTop, L.denominator n ≠ 0 := by
  have he := empty_value (Envelope.regular (h.envelope V.strong hc.localLinear))
  rw [h.moments hc.localLinear,A.unit V] at he
  exact hc.normalized blank_ordered (he.trans_ne one_ne_zero)

theorem checks (ha : Reflected A) (hr : ChartTests L) (P : ∀ k, Patch k) :
    EuclideanChecks P L ∧ VacuumBounds (decoded P L) := by
  obtain ⟨he,hp,hv⟩ := h.hilbert hc.localLinear ha
  have hs := h.sampled V.strong hc P
  exact ⟨⟨hs,h.normalized hc,(lattice_positive_iff hc he).mpr hp,hr⟩,hs.decoded_eq.symm ▸ hv⟩

theorem bounded (ha : Reflected A) (hn : shrink L = L) (hr : ChartTests L) :
    BoundedLimit L := by
  obtain ⟨P⟩ := patches_exist
  exact (euclidean_bounded_iff P hn).mp (h.checks hc ha hr P)

theorem charged (ha : Reflected A) (hn : shrink L = L) (hr : ChartTests L) (B : TestFamily)
    (hw : Ward.Counted B (A.data V.ends).moment z y w) :
    ChargedLaw L z y w (fun _ => True) := by
  obtain ⟨P⟩ := patches_exist
  obtain ⟨ht,hv⟩ := h.checks hc ha hr P
  refine (euclidean_charged_iff P B hn).mp ⟨ht,hv,?_⟩
  rwa [ht.sampled.decoded_eq,h.moments hc.localLinear]

theorem interacting (ha : Reflected A) (hn : shrink L = L) (hr : ChartTests L) (B : TestFamily)
    (hw : Ward.Counted B (A.data V.ends).moment z y w) (hs : Free.LatticeShort L) :
    ChargedLaw L z y w Interacting := by
  obtain ⟨g,hg,hi,he⟩ := hs.estimates hc
  apply ((ward_limit_iff B).mpr (h.charged hc ha hn hr B hw)).running
  intro S _ P D hl hD
  exact hl.running_euclidean hD hg hi (by norm_num) he

theorem construct (ha : Reflected A) (hn : shrink L = L) (hr : ChartTests L) (B : TestFamily)
    (hw : Ward.Counted B (A.data V.ends).moment z y w) (hs : Free.LatticeShort L) :
    Paper.SuperYangMills :=
  (h.interacting hc ha hn hr B hw hs).construct

end Reads
end ChargeLimit.Heat
