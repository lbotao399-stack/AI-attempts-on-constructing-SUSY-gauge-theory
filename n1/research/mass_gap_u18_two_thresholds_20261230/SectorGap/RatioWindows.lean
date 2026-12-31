import SectorGap.RatioSlope
import SectorGap.RelativePanel

/-!
# One pair of rational probes in each rational window

First fix a deficit and a tolerance, then a large period. Only
after that choose any positive ratio floor and any fixed window.
There is no mesh rate, lower bound on the chord length, or common
cutoff for different windows. A relative current panel can replace
the log-ratio difference at any inspected node.
-/

noncomputable section
open Set Filter LatticeGap LatticeDag.Energy
namespace SectorGap.RatioTest
open ZeroGrid FromMoments BareRunning

variable {s : Schedule} (L : Listing s.drive)
variable (extra : ℕ → ℕ → ℝ → ℝ → Prop)

def Pair (i N : ℕ) (K γ ε a b : ℝ) : Prop :=
  ∃ u v : ℚ, a < (u:ℝ) ∧ (u:ℝ) < (v:ℝ) ∧ (v:ℝ) < b ∧
    (Real.exp (-(vol s.family i*K)) ≤ L.sizeA i N u →
      γ ≤ Listing.rawRatio s.family i N u →
      reading s.family i N v - reading s.family i N u ≤ ε*((v:ℝ)-(u:ℝ)) ∨
      extra i N u ε)

def Windows : Prop :=
  ∀ K > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ γ > 0, ∀ a b : ℚ,
    0 < (a:ℝ) → (a:ℝ) < (b:ℝ) → (b:ℝ) < s.cost →
    ∀ᶠ N in atTop, Pair L extra i N K γ ε a b

def Endpoints : Prop := Windows L (fun _ _ _ _ => False)

def Mixed : Prop :=
  Windows L (fun i N x ε => FiniteCell.RelativePanel s.family x i N ε)

def Valid (s : Schedule) (extra : ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ i N x ε, extra i N x ε → 0 < x → 0 < ε →
    0 < Listing.rawRatio s.family i N x → -energy (s.family.tr x) i N ≤ ε

def Station (i N : ℕ) (K γ ε x : ℝ) : Prop :=
  Real.exp (-(vol s.family i*K)) ≤ L.sizeA i N x →
  γ ≤ Listing.rawRatio s.family i N x → -energy (s.family.tr x) i N ≤ ε

variable {L extra} {i N : ℕ} {K γ ε a b : ℝ}

theorem Endpoints.mixed (q : Endpoints L) : Mixed L := by
  intro K hk ε he
  filter_upwards [q K hk ε he] with i h
  intro γ hg a b ha e hb
  filter_upwards [h γ hg a b ha e hb] with N w
  obtain ⟨u,v,l,m,r,f⟩ := w
  exact ⟨u,v,l,m,r,fun c d => Or.inl ((f c d).resolve_right id)⟩

theorem station (valid : Valid s extra) (he : 0 < ε) (hg : 0 < γ) (ha : 0 < a)
    (h : Pair L extra i N K γ ε a b) :
    ∃ y ∈ Ioo a b, Station L i N K γ ε y := by
  obtain ⟨u,v,z,uv,p,g⟩ := h
  have sub : Icc (u:ℝ) (v:ℝ) ⊆ Ioo a b := fun _ t =>
    ⟨z.trans_le t.1,t.2.trans_lt p⟩
  by_cases floor : ∀ y ∈ Icc (u:ℝ) (v:ℝ),
      Real.exp (-(vol s.family i*K)) ≤ L.sizeA i N y ∧
      γ ≤ Listing.rawRatio s.family i N y
  · have t := floor u (left_mem_Icc.mpr uv.le)
    rcases g t.1 t.2 with d | w
    · obtain ⟨y,hy,e⟩ := between (ha.trans z) uv
        (fun y hy => hg.trans_le (floor y hy).2)
      exact ⟨y,sub (Ioo_subset_Icc_self hy),fun _ _ =>
        e.le.trans ((div_le_iff₀ (sub_pos.mpr uv)).mpr d)⟩
    exact ⟨u,sub (left_mem_Icc.mpr uv.le),fun _ _ =>
      valid i N u ε w (ha.trans z) he (hg.trans_le t.2)⟩
  obtain ⟨y,t⟩ := not_forall.mp floor
  obtain ⟨hy,d⟩ := not_forall.mp t
  exact ⟨y,sub hy,fun e k => (d ⟨e,k⟩).elim⟩

end SectorGap.RatioTest

#print axioms SectorGap.RatioTest.Endpoints.mixed
#print axioms SectorGap.RatioTest.station
