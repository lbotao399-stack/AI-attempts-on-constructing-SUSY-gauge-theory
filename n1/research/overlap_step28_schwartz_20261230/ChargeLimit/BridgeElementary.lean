import ChargeLimit.BridgeReadings

/-! Retain only the divergence of the current and the
single action on a bilinear from the old countable list.
No vacuum test and no double-current field equation. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
variable {C : Carrier G} {V : Evolution C S} {A : Rows V.flow} {Ω : UnitEnd V.flow}

def Elementary : Physical.Slot → Prop
  | .div _ | .single _ _ => True
  | .mixed _ _ _ | .pure _ _ _ => False

structure First (A : Rows V.flow) (Ω : UnitEnd V.flow) (B : TestFamily)
    (z y w : ℂ) : Prop where
  nonzero : w ≠ 0
  equations : ∀ (i : B.Insertion), Elementary i.2.2 → ∀ b,
    Tendsto (fun m => A.finite Ω m (WardPolynomial z y w B i b)) atTop (𝓝 0)

namespace First
variable {B : TestFamily} (h : First A Ω B z y w) (ha : Reflected A)
variable (W : SectorBase T) (he : vacuumNumber (kinBase W) = (A.data Ω.ends).moment)
include h ha he

lemma slot (n : ℕ) (f : Test) (hf : f ∈ supported n) (s : Physical.Slot)
    (hs : Elementary s) (b : B.Code) :
    Moment.operator n f z y w 1 s T (vec (kinBase W) (B.decode b)) = 0 := by
  let v := vec (kinBase W) (B.decode b)
  apply Subtype.ext
  rw [Submodule.coe_zero]
  have hc := isClosed_eq ((path_insertion W z y w n s v).continuous)
    (continuous_const (y := (0:T.H)))
  refine closure_minimal ?_ hc (B.dense n hf)
  intro g hg
  have hh := (ha.error_iff Ω _).mpr (h.equations ⟨n,⟨g,hg⟩,s⟩ hs b)
  rw [← he] at hh
  exact congrArg T.domain.subtype ((Ward.square_zero W n g s (B.decode b)).mp hh)

lemma equation (n : ℕ) (f : Test) (hf : f ∈ supported n) (s : Physical.Slot)
    (hs : Elementary s) (u v : Word) :
    residual (vec (kinBase W) u) (vec (kinBase W) v) n f z y w 1 s = 0 := by
  have hd := (Moment.operator_form n (supported.compact hf) z y w 1 s).degree
  have hm := Ward.all_kets B W (Moment.mate_adj hd (kinBase W)) (h.slot ha W he n f hf s hs) v
  rw [Moment.operator_value W _ _ _ (supported.compact hf)]
  exact (congrArg (fun t : T.domain => ⟪(vec (kinBase W) u:T.H),(t:T.H)⟫_ℂ) hm).trans
    (inner_zero_right _)

theorem divergence : DivergenceTest (kinBase W) z y := by
  intro i f hf u v _ _
  obtain ⟨n,hn⟩ := supported.exists hf
  exact h.equation ha W he n f hn (.div i) trivial u v

theorem bilinear : FiniteSingle (kinBase W) z y w := by
  intro n i a f hf u v _ _
  exact sub_eq_zero.mp (h.equation ha W he n f hf (.single i a) trivial u v)

end First
end ChargeLimit.Heat.Bridge
