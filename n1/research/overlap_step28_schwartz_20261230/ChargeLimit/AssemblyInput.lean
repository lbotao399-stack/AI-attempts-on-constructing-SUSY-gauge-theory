import ChargeLimit.AssemblyLaw
import ChargeLimit.AssemblySpin

/-! The interface with the signed microscopic arrays. The
Euclidean action, spectrum, Hilbert space and endpoint in
the last four checks are determined by the measured data. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {Z : Grid} {z y w : ℂ} {B : TestFamily} {σ : ℕ → Stage}
open Period
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Period.Table α} {E : ℕ → ℝ}

structure Matrices (P : Setup D) (G : Entries D) where
  insertion : Insertions (wordNorm G) P.S
  adjoint : Reversal insertion

def prepared (P : Setup D) (G : Entries D) (o : D) (a : Matrices P G)
    (h : EuclideanWords G P.S) (e : VacuumPair G P.S o) : WordInput D :=
  ⟨G,P.S,h,o,e,a.insertion,a.adjoint⟩

structure Checks (Z : Grid) (P : Setup D) (R : WordInput D) (B : TestFamily)
    (z y w : ℂ) : Prop where
  signed : Mesh.Signed Z R.rows R.endpoint.ends
  charts : Charts R.rows R.endpoint
  current : Bridge.ListTest R.S R.carrier R.evolution R.rows R.endpoint P.q z y B P.probes
  first : Bridge.First R.rows R.endpoint B z y w

def Fit (Z : Grid) (P : Setup D) (V : Series D α) (B : TestFamily) : Prop :=
  Spin P (entries V) ∧ ∃ o, Normalized (entries V) P.S o ∧
  ∀ G, ReadsGram (entries V) G → ∃ a : Matrices P G, ∃ z y w,
    ∀ (h : EuclideanWords G P.S) (e : VacuumPair G P.S o),
      Checks Z P (prepared P G o a h e) B z y w

variable {o : D} {a : Matrices P G} {u : EuclideanWords G P.S} {v : VacuumPair G P.S o}
variable (g : Result P V E G f) (hs : Spin P (entries V))
    (h : Checks Z P (prepared P G o a u v) B z y w)
include g hs h

theorem counted (ht : Mesh.Selected Z (prepared P G o a u v).rows
    (prepared P G o a u v).endpoint.ends σ) :
    Bridge.Counted (Z.curve σ).full (prepared P G o a u v) P.q P.χ B P.probes z y w :=
  ⟨Scheme.canonical _,ht.products,h.charts,g.calculus,g.laws.reflected,g.total,
    (spin_iff g.form).mp hs,h.current,h.first,ht.short⟩

theorem ensemble :
    ∃ M : Ensemble, M.z = z ∧ M.y = y ∧ M.w = w ∧ Track (M.along Z) :=
  shared h.signed (prepared P G o a u v).endpoint.strong (fun _ ht => (counted g hs h ht).charged)

omit hs h in
theorem Fit.ensemble (p : Fit Z P V B) : ∃ M : Ensemble, Track (M.along Z) := by
  obtain ⟨h₁,o,h₂,h₃⟩ := p
  obtain ⟨a,z,y,w,h₄⟩ := h₃ G g.form
  obtain ⟨M,_,_,_,hM⟩ := Assembly.ensemble g h₁
    (h₄ g.laws.words (g.form.normalized_iff.mp h₂))
  exact ⟨M,hM⟩

end ChargeLimit.Heat.Assembly
