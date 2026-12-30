import Paper.Step10
import YM.CF.Vp929.Retag.Energy

/-! # Step 8: small fields, with the formulas for all fields that Step 9 uses -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Tulip YM.Tree Filter Finset
open YM.Push.SectorMeasure (Chi)
open scoped Topology Matrix.Norms.L2Operator
open Paige Vault in
lemma expand {L C B : ℕ+} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ} (U : Grasp Y B e) (p : RG.BudgetPoint) (A : RG.PathData SU.group) (f : RG.Clip) (β : ℝ)
    (Q : Cascade.Interest (mid C B)) (F : RegBudget (mid C B)) (K : ForceBudget (mid C B)) (v : ℂ) (S : Loom (mid C B)) (x : Orbit (mid C B)) :
    denZ (⟨p,A,f,β,Q,F,0,K,v⟩ : GramM (mid C B)) U S x = Complex.exp (v-(A.inChannels f p β x.1 : ℝ)-Pec.pigment Q.I (S x)) •
      YM.CF.acts (tank (Dial.spar j Q.M (S x)) ((NormedSpace.exp (exponentL p F x.1) : Cipher (mid C B))*fueled p K x)) (relV U Q (S x)) := by
  have e : exponentL p (0 : RegBudget (mid C B)) x.1=0 := still_Footprint _ _
  unfold denZ GramM.board GramM.betaL GramM.H0
  dsimp only
  rw [e,add_zero]

namespace Ladder
variable {P : Setting} {m : ℕ+} {k : ℕ} (H : Ladder P m k)

/-- The gauge action at scale `j` with coefficient `β`: `β` times a local approximation of the square of the field strength, plus the part of the one-loop action
that does not change the coupling. -/
def gaugeAction (j : ℕ) (β : ℝ) (V : GaugeConfig (H.side j)) : ℝ := (P.V.L.path (k-j)).inChannels P.K.top.clip (H.month.a j) β V
/-- The part of the logarithm of the gluino determinants that does not change the coupling. -/
def determinant (j : ℕ) (V : GaugeConfig (H.side j)) : ℂ := Pec.pigment (H.gluino.Q j).I V
/-- The vector of the gluino with the quadratic action at scale `j`. -/
def gluinoVector (j : ℕ) (V : GaugeConfig (H.side j)) : Phys (H.side j) := relV P.U (H.gluino.Q j) V
/-- A polynomial in the gluino fields acts on a vector. The fields create the empty modes at `V` and annihilate the filled ones. -/
def apply (j : ℕ) (V : GaugeConfig (H.side j)) (Y : Cipher (H.side j)) (v : Phys (H.side j)) : Phys (H.side j) :=
  YM.CF.acts (tank (Dial.spar P.K.j (H.gluino.Q j).M V) Y) v
/-- The small fields at scale `j`: all plaquettes that meet the region `X` are close to one. -/
def SmallOn (j : ℕ) (X : Finset (Seat (H.side j))) (V : GaugeConfig (H.side j)) : Prop := pingS (H.radius j) X V

lemma general (j : ℕ) (c : Couplings (H.side j)) (V : GaugeConfig (H.side j)) (τ : Ids (H.side j)) :
    H.density j c (V,τ) = Complex.exp (c.constant-H.gaugeAction j c.beta V-H.determinant j (H.loom j (V,τ))) •
      H.apply j (H.loom j (V,τ)) ((NormedSpace.exp (exponentL (H.month.a j) c.interaction V) : Cipher (H.side j))*(fueled (H.month.a j) c.large (V,τ) : Cipher (H.side j))) (H.gluinoVector j (H.loom j (V,τ))) := by
  exact expand P.U (H.month.a j) (P.V.L.path (k-j)) P.K.top.clip c.beta (H.gluino.Q j) c.interaction c.large c.constant (H.loom j) (V,τ)

/-- The size of a region: the number of cubes in a connected cover, where the side of the cubes is a power of the logarithm of the inverse coupling. -/
def cubes (j : ℕ) (X : Finset (Seat (H.side j))) : ℕ := Lattice.coverNumber (H.month.a j).B X

/-- The interaction is a sum of local terms, one for each region `X` with a marked site, that decay exponentially with the size of the region: there are bounds `v X` of
the norms on small fields such that at each site the sum of `exp (cubes X) * v X` over the regions with this marked site is at most `δ`. Each term depends only on the
links in `X`, is gauge covariant and changes the number of occupied gluino modes by a multiple of four. -/
def LocalInteraction (j : ℕ) (δ : ℝ) (F : RegBudget (H.side j)) : Prop :=
  ∃ v : Hub (H.side j) → ℝ, (∀ x, ∑ X with X.val.1=x, Real.exp (H.cubes j X.val.2)*v X ≤ δ) ∧ ∀ X : Hub (H.side j),
    Lattice.LocalOn X.val.2 (F X) ∧
    (∀ (V : GaugeConfig (H.side j)) g, F X (Lattice.gauge g V)=paintR false false (tradew _ g) (F X V)) ∧
    (∀ V, Neutral (F X V)) ∧
    ∀ V, H.SmallOn j X.val.2 V → ‖F X V‖ ≤ v X

lemma interaction_terms {j : ℕ} {δ : ℝ} {F : RegBudget (H.side j)} {K : ForceBudget (H.side j)} (h : Cost (s:=H.side j) (H.month.a j) P.h δ (F,K)) :
    H.LocalInteraction j δ F := by
  obtain ⟨v,p,q⟩ := h.inc.weight
  refine ⟨v,fun x => ?_,fun X => ⟨(p X).term,(p X).gaugeV,(p X).numberV,fun V hV => ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (q x)
    rw [sum_filter]
    refine sum_congr rfl fun X _ => ?_
    simp only [eq_comm (a:=x)]
    split
    · unfold RG.BudgetPoint.mass
      rw [(H.month.boot j).2.2.1,one_mul]
      rfl
    · rfl
  · obtain ⟨b,b0,b1,b2⟩ := (p X).worth
    refine (Girt.trust X.val.1 (F X) (H.month.a j) b V (ping_le hV) (b1 V hV)).trans (le_trans (sum_le_sum fun i _ => ?_) b2)
    exact le_mul_of_one_le_left (b0 i) (YM.CF.Jade.tax_G _ _ _ _ P.height)

/-- The activities of the large fields decay exponentially with the size of the region, in the sense of `LocalInteraction`. The activity of a region `X` with a nonempty
part `D` vanishes unless every site of `D` belongs to a large plaquette, and it is bounded where all plaquettes that meet `X \\ D` are small. -/
def LocalLargeFields (j : ℕ) (δ : ℝ) (K : ForceBudget (H.side j)) : Prop :=
  ∃ v : Force (H.side j) → ℝ, (∀ x, ∑ X with x ∈ X.val.1.val.2, Real.exp (H.cubes j X.val.1.val.2)*v X ≤ δ) ∧ ∀ X : Force (H.side j),
    (∀ (V W : GaugeConfig (H.side j)) (τ τ' : Ids (H.side j)), Lattice.Agrees X.val.1.val.2 V W → Set.EqOn τ τ' X.val.1.val.2 → K X (V,τ)=K X (W,τ')) ∧
    (∀ (V : GaugeConfig (H.side j)) (τ : Ids (H.side j)) g, K X (Lattice.gauge g V,threadG g τ)=paintR false false (tradew _ g) (K X (V,τ))) ∧
    (∀ x, Neutral (K X x)) ∧
    (∀ x, K X x ≠ 0 → X.val.2 ⊆ RG.flags (H.radius j) x.1) ∧
    ∀ V τ, H.SmallOn j (X.val.1.val.2 \ X.val.2) V → ‖K X (V,τ)‖ ≤ v X

lemma large_terms {j : ℕ} {δ : ℝ} {F : RegBudget (H.side j)} {K : ForceBudget (H.side j)} (h : Cost (s:=H.side j) (H.month.a j) P.h δ (F,K)) :
    H.LocalLargeFields j δ K := by
  obtain ⟨v,p,q⟩ := h.dark.weight
  refine ⟨v,fun x => ?_,fun X => ⟨(p X).values,(p X).gaugeV,(p X).numberV,(p X).protect,fun V τ hV => ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (q x)
    rw [sum_filter]
    refine sum_congr rfl fun X _ => ?_
    split
    · unfold RG.BudgetPoint.mass
      rw [(H.month.boot j).2.2.1,one_mul]
      rfl
    · rfl
  · obtain ⟨b,b0,b1,b2⟩ := (p X).costP
    refine le_trans ?_ b2
    refine le_trans ?_ (sum_le_sum fun i _ => le_mul_of_one_le_left (b0 i) (YM.CF.Jade.tax_G _ _ _ _ P.height))
    refine (Pastry.lies le_rfl _).trans ?_
    unfold Pastry.tier
    refine sum_le_sum fun i _ => ?_
    have t := (b1 (V,τ) hV i).token 0 (by omega) 0 (fun u => u.elim0)
    simpa only [one_pow,one_mul,iteratedFDeriv_zero_apply,show openG (H.month.a j) X.val.2 0=0 from by unfold openG; ext; simp,show RG.increment V 0=V from by simp] using t

/-- The factor of the large fields: the sum over the families of disjoint regions whose parts `D` together are the set of all sites of large plaquettes. -/
def largeFactor (j : ℕ) (c : Couplings (H.side j)) (V : GaugeConfig (H.side j)) (τ : Ids (H.side j)) : Cipher (H.side j) := by
  classical
  exact ∑ S : Finset (Force (H.side j)),
    if S.biUnion (fun X => X.val.2)=RG.flags (H.radius j) V ∧ Set.PairwiseDisjoint (S : Set (Force (H.side j))) (fun X => X.val.1.val.2) then
      ∏ X ∈ S, if H.SmallOn j (X.val.1.val.2 \ X.val.2) V then c.large X (V,τ) else 0
    else 0

open Classical in
/-- The interaction at a gauge field: the sum over the regions with small fields. -/
def interactionAt (j : ℕ) (c : Couplings (H.side j)) (V : GaugeConfig (H.side j)) : Cipher (H.side j) :=
  ∑ X : Hub (H.side j), if H.SmallOn j X.val.2 V then c.interaction X V else 0

lemma exponent_eq (j : ℕ) (c : Couplings (H.side j)) (V : GaugeConfig (H.side j)) :
    exponentL (H.month.a j) c.interaction V=H.interactionAt j c V := by
  classical
  unfold exponentL interactionAt
  refine sum_congr rfl fun X _ => ?_
  unfold numbE SmallOn radius
  rw [Set.indicator_apply]
  rfl

lemma density_eq (j : ℕ) (c : Couplings (H.side j)) (V : GaugeConfig (H.side j)) (τ : Ids (H.side j)) :
    H.density j c (V,τ) = Complex.exp (c.constant-H.gaugeAction j c.beta V-H.determinant j (H.loom j (V,τ))) •
      H.apply j (H.loom j (V,τ)) ((NormedSpace.exp (H.interactionAt j c V) : Cipher (H.side j))*H.largeFactor j c V τ) (H.gluinoVector j (H.loom j (V,τ))) := by
  rw [H.general,H.exponent_eq]
  rfl

variable {H} in
lemma SmallOn.mono {j : ℕ} {X Y : Finset (Seat (H.side j))} {V : GaugeConfig (H.side j)} (h : H.SmallOn j X V) (s : Y ⊆ X) : H.SmallOn j Y V :=
  fun i hi => h i fun t => hi (t.mono_left s)

variable {H} in
lemma SmallOn.flags {j : ℕ} {V : GaugeConfig (H.side j)} (h : H.SmallOn j univ V) : RG.flags (H.radius j) V=∅ := by
  exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx => Finset.disjoint_left.mp (ping_le h) (mem_univ x) hx

variable {H} in
lemma SmallOn.loom {j : ℕ} {V : GaugeConfig (H.side j)} (h : H.SmallOn j univ V) (τ : Ids (H.side j)) : H.loom j (V,τ)=V := by
  funext i
  refine (H.smooth j).paid.lamp V τ i ?_
  have e : RG.flags P.J.k V=∅ := Finset.subset_empty.mp ((YM.CF.SplitFlag.older V _ _ (H.regular j).1).trans h.flags.le)
  rw [e]
  exact Finset.disjoint_empty_left _

lemma density_small (j : ℕ) (c : Couplings (H.side j)) (V : GaugeConfig (H.side j)) (τ : Ids (H.side j)) (h : H.SmallOn j univ V) :
    H.density j c (V,τ) = Complex.exp (c.constant-H.gaugeAction j c.beta V-H.determinant j V) •
      H.apply j V (NormedSpace.exp (∑ X, c.interaction X V) : Cipher (H.side j)) (H.gluinoVector j V) := by
  have a : fueled (H.month.a j) c.large (V,τ)=1 := fuel_one _ _ _ h.flags
  have b : exponentL (H.month.a j) c.interaction V=∑ X, c.interaction X V := by
    rw [H.exponent_eq]
    exact sum_congr rfl fun X _ => if_pos (h.mono (subset_univ _))
  rw [H.general,h.loom,a,b,mul_one]

/-- The part of an interaction that would change the coupling: the second derivative of its constant part in the direction of a transverse wave of momentum `freq j`, for each site. -/
def couplingPart (j : ℕ) (F : RegBudget (H.side j)) : ℝ := gaugeTest (H.freq j) F (H.month.a j)
/-- The part of an interaction that would change the normalization of the gluino: the coefficient of the momentum in its quadratic part at `V = 1`, read off at the momenta `± freq j`. -/
def kineticPart (j : ℕ) (F : RegBudget (H.side j)) : Haro.SpaceM := waveTest (H.freq j) F P.K.j (H.gluino.Q j).M
end Ladder

section
variable (P : Setting) (m : ℕ+) (k : ℕ) (H : Ladder P m k) (j : ℕ) (hj : j<k)
include hj

/-- **Step 8.** Take parameters at scale `j+1` whose coupling is near the expected one and whose interaction is small.
1. Where all plaquettes are small, the density at scale `j` is an exponential of local terms: the gauge action with the new coupling, the part of the gluino
determinant that does not change the coupling, a constant, and the interaction, which acts on the vector of the quadratic gluino action.
2. The new interaction is a sum of local terms that decay exponentially with the size of their regions, bounded by a thousandth of `smallness j`.
3. It has no part that changes the coupling or the normalization of the gluino. Every term changes the number of occupied gluino modes by a multiple of four; a mass term would change it by two.
4. If two interactions at scale `j+1` differ by at most `a` in units of `smallness (j+1)`, then the new ones differ by at most `a/4` in units of `smallness j`. -/
theorem step08 :
    (∀ c : Couplings (H.side (j+1)), 53/100*P.expected (j+1) ≤ c.beta ∧ c.beta ≤ 7/4*P.expected (j+1) → H.IsSmall (j+1) (3*P.smallness j) c →
      (∀ V τ, H.SmallOn j univ V → H.density j (H.next j c) (V,τ) =
        Complex.exp ((H.next j c).constant-H.gaugeAction j (H.next j c).beta V-H.determinant j V) •
          H.apply j V (NormedSpace.exp (∑ X, (H.next j c).interaction X V) : Cipher (H.side j)) (H.gluinoVector j V)) ∧
      H.LocalInteraction j (P.smallness j/1000) (H.next j c).interaction ∧
      H.couplingPart j (H.next j c).interaction=0 ∧ H.kineticPart j (H.next j c).interaction=0) ∧
    ∀ (c c' : Couplings (H.side (j+1))) (a : ℝ), 0 ≤ a → c.beta=c'.beta →
      (∀ t ∈ ({c,c'} : Set (Couplings (H.side (j+1)))), 54/100*P.expected (j+1) ≤ t.beta ∧ t.beta ≤ 173/100*P.expected (j+1) ∧
        H.IsSmall (j+1) (P.smallness (j+1)/1000) t) →
      H.Close (j+1) (P.smallness (j+1)*a) c c' →
      H.LocalInteraction j (P.smallness j*(a/4)) ((H.next j c).interaction-(H.next j c').interaction) := by
  refine ⟨fun c hc s => ⟨fun V τ h => H.density_small j _ V τ h,?_,?_⟩,fun c c' a ha hb hv hl => ?_⟩
  · exact H.interaction_terms (((step10 P m k H j hj).1 c hc s).2.1.toCost)
  · obtain ⟨-,-,-,h,-⟩ := (H.certified hj).real c.beta (c.interaction,c.large) c.constant (H.allowed hc) s
    exact h
  · have := ((step10 P m k H j hj).2.1 c c' a 0 ha le_rfl hv hl (by rw [hb,sub_self,abs_zero,mul_zero])).1
    rw [add_zero] at this
    exact H.interaction_terms this
end
end Paper
