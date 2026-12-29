import XuGap.OriginalU05BoundedDeficitSign851
open Filter Topology MeasureTheory
namespace XuGap.NativeSchwartz
noncomputable section
theorem originalU05FixedWordCompactness851 {A : Type}
    (good : Set A) (H Mnum Mden Anum Aden : ℕ → ℕ → A → ℝ)
    (hLower : ∀ K : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ i l x,
      x ∈ good → H i l x ≤ K → c ≤ Anum i l x / Aden i l x)
    (hSource : ∀ K : ℝ, ∀ (n l : ℕ → ℕ) (x : ℕ → A),
      StrictMono n → (∀ j, x j ∈ good ∧ H (n j) (l j) (x j) ≤ K) →
      ∃ (s : ℕ → ℕ) (mN mD aN aD : ℝ), StrictMono s ∧ mD ≠ 0 ∧ aD ≠ 0 ∧
        mN/mD ≤ 0 ∧
        Tendsto (fun j => Mnum (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 mN) ∧
        Tendsto (fun j => Mden (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 mD) ∧
        Tendsto (fun j => Anum (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 aN) ∧
        Tendsto (fun j => Aden (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 aD))
    (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (atTop : Filter ℕ), ∀ l x,
      x ∈ good → H i l x ≤ K →
      max ((Mnum i l x / Mden i l x) / (Anum i l x / Aden i l x)) 0 ≤ ε := by
  apply originalU05BoundedDeficitSign851 good H
    (fun i l x => Mnum i l x / Mden i l x)
    (fun i l x => Anum i l x / Aden i l x) _ K ε hε
  intro K n l x hn hx
  obtain ⟨s,mN,mD,aN,aD,hs,hmD,haD,hsgn,hmN,hmD',haN,haD'⟩ := hSource K n l x hn hx
  obtain ⟨c,hc,hc'⟩ := hLower K
  have ha : Tendsto (fun j : ℕ => Anum (n (s j)) (l (s j)) (x (s j)) / Aden (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 (aN/aD)) := haN.div haD' haD
  have hlow : ∀ᶠ j : ℕ in atTop, c ≤ Anum (n (s j)) (l (s j)) (x (s j)) / Aden (n (s j)) (l (s j)) (x (s j)) := Eventually.of_forall fun j =>
    hc' _ _ _ (hx (s j)).1 (hx (s j)).2
  have hlim : c ≤ aN/aD := ge_of_tendsto (x := (atTop : Filter ℕ)) ha hlow
  exact ⟨s,mN/mD,aN/aD,hs,hsgn,hc.trans_le hlim,hmN.div hmD' hmD,ha⟩
#print axioms originalU05FixedWordCompactness851
end
end XuGap.NativeSchwartz
