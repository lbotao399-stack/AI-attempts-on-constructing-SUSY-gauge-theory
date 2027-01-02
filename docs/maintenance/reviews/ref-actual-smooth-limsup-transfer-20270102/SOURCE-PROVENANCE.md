# Original native source pin

Base/overlay as in README. Local assembled Git blob hash and SHA256:
~~~
b56cc0ebc7610ab42d52e904e3e8e04ffd8aa0f9 66ccfc91b73eb50e51c6d03bade2f78cb9e0a70a985d5534050e7e677c8b2331 YM/CF/Vp929/Stage/Limsup.lean
1247bb43b3a8dc327482f5a473dcf9e72fb0e2d0 cb18fe9cbf289ae376d9aa249462e93b8982c780f43ae6b454daa9941ed57d1d YM/CF/Vp929/Fixed/Tower.lean
2de2b97234f1c4dffc7e563af41dc7028c2653e5 dc499152c15df011cc12027ebe8a5d0cb997fb13760ccef15bf741a886b15eda YM/CF/Vp929/Fixed/Delivery.lean
~~~
Minimal statement excerpt:
~~~lean
lemma limsup (T : Month x 1 6 2 N0 V W) (ε : ℝ) (he : 0<ε) (i : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ (A A' : Branch W m k x N0) b b' z, A.T=T → A'.T=T → A.toSpine=A'.toSpine → A.Bon J q h D delay → A'.Bon J q h D delay → Solved P A z b → Solved P A' z b' →
    (|(A.gram P b i).beta-(A'.gram P b' i).beta| ≤ ε) ∧ (∀ y, ‖field U (A.gram P b i) (A.loom i) y-field U (A'.gram P b' i) (A'.loom i) y‖ ≤ ε) ∧ ‖compensated U (A.gram P b i) (A.loom i)-compensated U (A'.gram P b' i) (A'.loom i)‖ ≤ ε := by
structure DActual (P:Prescription R B)(e:ℝ) (x : ℝ) (Λ:(s:Side)→Scree.Loom s → Prop) : Prop where
  earn : ∃ T : Month x 1 6 2 N0 V W, (∃ z,Usable (D:=D) V W J N0 z e T)∧ MeterQ V 1 2 6 N0 J q h R0 D x T ∧ 1 ≤ x ∧ ∃ M₀ : Side, ∃ k σ : ℕ → ℕ,
    let n := trunk B1 ∘ k
    let A := fun i=> rung R (M₀*N) (σ i)
    StrictMono k ∧ StrictMono n ∧ StrictMono σ ∧ StrictMono (fun i=> (A i).val) ∧
    ∃ E : ℝ, 0 ≤ E ∧ ∀ i,
      (∃ M : Side, A i=M*N ∧ J.h≤ M.val) ∧ 61 ≤ (A i).val ∧
      ∃ h' : T.q ≤ (A i).val, ∃ (W0 : Cape (A i) B R.L) (ρ : ℕ→ℝ), CanCape J q (A i) W0 ∧ (∀ j, Λ _ (W0 j)) ∧ (∀ j, 0 < ρ j) ∧
      ∃ X : ∀ l : ℕ, Parcel J q h D C R0 T h' W0 ρ (commonQ R B (M₀*N)) l,
      (∀ l, (X l).Prepared P e) ∧
      ∀ᶠ t in atTop, Real.exp (-E* sites (cell (A i) B R.L 0)) ≤ ‖compensated U ((X (n t)).gram 0) (W0 0)‖
variable {V W J q h D C R0 B1 N0} {delay x z τ : ℝ} {P : Prescription R B} {T : Month x 1 6 2 N0 V W}
~~~

Independent solved trials use same z and shared pilot; exact lines:
~~~lean
80:    have h1 : b.read i= (A.toSpine.pilot x i:ℂ)+(z:ℂ)+∑ j∈range i,d₁ j b := by rw [Bet.read_of_le _ hi]; exact congrFun s.fixp.symm _
81-    have h2 : b'.read i= (A.toSpine.pilot x i:ℂ)+(z:ℂ)+∑ j∈range i,d₂ j b' := by rw [Bet.read_of_le _ hi,t]; exact congrFun s'.fixp.symm _
82-    change |(b.read i).re-(b'.read i).re| ≤ _
89:abbrev field (X : GramM (mid m B)) (S : Scree.Loom (mid m B)) := fun x=> Complex.exp (-X.v) • denZ X U S x
90:abbrev compensated (X : GramM (mid m B)) (S : Scree.Loom (mid m B)) := Complex.exp (- X.v) * partitionZ X U S
~~~
Budget/Correction.lean local blob and SHA256:
~~~
c38942b9ff3f4c9fd4de2d4955f5ac2694871029
e895a2bcce020e9a1281cc94c23e70a379ae71c34c7e6344d233dd0ac2f7b54a  YM/CF/Vp929/Budget/Correction.lean
~~~
