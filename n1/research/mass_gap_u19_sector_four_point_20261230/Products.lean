import SectorFourth.Fetch

/-! A spectral approximation input applying to any positive-energy theory. No disintegration appears here. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}
variable {M : Mixture}

def Products : Prop :=
  ∀ u : Profiles, ∃ g : ℕ → Site → Test,
    (∀ n i, HasCompactSupport (g n i) ∧ balanced (g n i)) ∧
    ∀ (T : Theory), Fields T → T.U.SpectrumIn forwardCone →
    ∀ (j : Fin 7) (d : Bool) (v : Fin (arity j d) → T.L) F, Continues T v F →
    Tendsto (fun n => vev T (List.ofFn fun i => (v i, select (extend (g n)) j d i)))
      atTop (𝓝 (∫ x : Fin (arity j d) → E4, F (euclid x) * ∏ i, select u.f j d i (x i)))

theorem product_access (h : Products) (p : Packet M) (hf : Fields M.T)
    (hs : M.T.U.SpectrumIn forwardCone) (hd : M.T.dim 6 = (Label.dim 6).map M.read)
    (hw : ∀ k v, Continues M.T (fun i => M.read (v i)) (M.W k v)) :
    p.observe (integrals M) ∈ accessible M.T := by
  obtain ⟨g,hg,ha⟩ := h p.profiles
  have hc (j : Fin 7) (d : Bool) :
      Tendsto (fun n => vev M.T (p.chain (g n) j d)) atTop
        (𝓝 (integrals M _ (select p.v j d) (select p.profiles.f j d))) :=
    ha _ hf hs j d _ _ (hw _ _)
  have hm (n : ℕ) := access (p.tests_of hd (hg n))
  apply pass hm
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro j
    simpa only [Packet.primary] using hc j false
  · apply tendsto_pi_nhds.mpr
    intro j
    have he := (Complex.continuous_re.tendsto _).comp (hc j true)
    simpa only [Packet.both] using he

theorem tie_integral (h : P.Tie) (s : Selection P.R) {k : ℕ} (hk : k ≠ 0)
    (v : Fin k → Label) (f : Fin k → Test) (hf : TimeOrdered f) :
    s.S k v f = integrals (P.limit s) k v f := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k => exact h.euclidean s k v f hf

theorem tie_access (h : Products) (ht : P.Tie) (hf : P.FieldOperators)
    (hl : P.LorentzRestored) (s : Selection P.R) (he : EnergyZero (P.limit s).T)
    (p : Packet (P.limit s)) :
    p.observe s.S ∈ accessible (P.limit s).T := by
  have ha := product_access h p (hf s).2 (hl s he).2.spectrum (ht.dim s 6) (ht.continues s)
  have e : p.observe s.S = p.observe (integrals (P.limit s)) := by
    apply Prod.ext
    · funext j
      exact tie_integral ht s (arity_ne j false) _ _ (p.profiles.ordered j false)
    · funext j
      exact congrArg Complex.re (tie_integral ht s (arity_ne j true) _ _ (p.profiles.ordered j true))
  rw [e]; exact ha

#print axioms SectorFourth.Products
#print axioms SectorFourth.product_access
#print axioms SectorFourth.tie_integral
#print axioms SectorFourth.tie_access

end SectorFourth
end
