import ChargeLimit.TrackPanel
import ChargeLimit.StageGrid
import ChargeLimit.ProductReadings
import ChargeLimit.LatticeComparison

/-! Eventual estimates on the chosen separated products are
equivalent to boundedness on every ordered test along every
sequence following a single countably generated filter. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Mesh
open Ordered Coordinates Tubes
variable {k n : ℕ} {Z : Grid} {σ : ℕ → Stage}

def finite (Z : Grid) (s : Stage) : Data :=
  (Z.curve (fun _ => s)).full.finiteTable 0

def panel (Z : Grid) (l : Fin k → Paper.Field) (n : ℕ) (s : Stage) : LocalMap k n :=
  (Z.curve (fun _ => s)).full.restrict l n 0

def Tight (Z : Grid) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (n : ℕ), ∃ (J : Jets) (M : ℕ),
    ∀ᶠ s in nested, ∀ p ∈ chosen k n, ‖panel Z l n s p.val‖ ≤ bill J M p.val

def Uniform (Z : Grid) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (n : ℕ), ∃ (J : Jets) (M : ℕ),
    ∀ᶠ s in nested, ∀ p, ‖panel Z l n s p‖ ≤ bill J M p

def Tail (Z : Grid) (σ : ℕ → Stage) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (n : ℕ), ∃ (J : Jets) (M : ℕ),
    ∀ᶠ m in atTop, ∀ p ∈ chosen k n, ‖panel Z l n (σ m) p.val‖ ≤ bill J M p.val

theorem Tail.bounded (h : Tail Z σ) : (Z.curve σ).full.Bounded := by
  apply products_bounded.mp
  intro k l f hf
  obtain ⟨n,hn⟩ := order_iff_local.mp hf.ordered
  let p : ↥(pieces k n) := ⟨⟨packetTest f,hn⟩,f,hf,rfl⟩
  obtain ⟨J,M,ht⟩ := h l n
  have he : ∀ᶠ m in atTop, ‖panel Z l n (σ m) p.val‖ ≤ bill J M p.val := by
    filter_upwards [ht] with m hm
    have hc : IsClosed {q : ↥(pieces k n) | ‖panel Z l n (σ m) q.val‖ ≤ bill J M q.val} :=
      isClosed_le ((panel Z l n (σ m)).continuous.norm.comp continuous_subtype_val)
        ((bill_continuous J M).comp continuous_subtype_val)
    exact closure_minimal (fun q hq => hm q hq) hc (chosen_dense k n p)
  obtain ⟨C,_,hb⟩ := bound_eventually he
  exact ⟨C,hb⟩

theorem Tight.tail (h : Tight Z) : Track (Tail Z) := by
  have ht (k : ℕ) (l : Fin k → Paper.Field) (n : ℕ) :
      Track (fun σ => ∃ (J : Jets) (M : ℕ),
        ∀ᶠ m in atTop, ∀ p ∈ chosen k n, ‖panel Z l n (σ m) p.val‖ ≤ bill J M p.val) := by
    obtain ⟨J,M,hb⟩ := h l n
    exact (Track.eventual hb).mono fun _ hs => ⟨J,M,hs⟩
  exact Track.all (fun k => Track.all (fun l => Track.all (ht k l)))

theorem Uniform.tight (h : Uniform Z) : Tight Z := by
  intro k l n
  obtain ⟨J,M,hb⟩ := h l n
  exact ⟨J,M,hb.mono fun _ hs p _ => hs p.val⟩

theorem uniform_of_track (h : Track (fun σ => (Z.curve σ).full.Bounded)) : Uniform Z := by
  obtain ⟨f,hf,hl,ht⟩ := h
  intro k l n
  have hv (p : localTests k n) : ∃ C : ℝ, ∀ᶠ s in f, ‖panel Z l n s p‖ ≤ C :=
    tracked_bound (fun s => panel Z l n s p) fun σ hσ => ht σ hσ l _ (local_order p)
  obtain ⟨J,M,hb⟩ := panel_bound (panel Z l n) hv
  exact ⟨J,M,hl hb⟩

theorem track_iff : Track (fun σ => (Z.curve σ).full.Bounded) ↔ Tight Z :=
  ⟨fun h => Uniform.tight (uniform_of_track h),fun h => h.tail.mono fun _ ht => ht.bounded⟩

theorem tight_iff : Tight Z ↔ Uniform Z :=
  ⟨fun h => uniform_of_track (track_iff.mpr h),Uniform.tight⟩

end ChargeLimit.Heat.Mesh
