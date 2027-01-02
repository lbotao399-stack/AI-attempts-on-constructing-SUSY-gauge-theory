# Exact local native extraction provenance

Base commit: 986dd35e0c0c930b90b0cd5886fb066ff7126be0 in yang-mills-group/OpenAI-chiral-20261115. Pinned paper/overlay: 886cfeabfa1d5407e5c06ebb1895c4e19ae4b608.

Raw source SHA256 and local post-overlay Git blob IDs:
~~~
def8766d317f0f3276259e93b2dc5bbae41d11ac c9b3294a6cb57778ab8ee6c680b5d27164adb9271fccb292def07c807dd1aa8b YM/CF/Vp929/RateZero.lean
3ae13b90289a137c1edf9062f23d5209bc9ff9f1 1f35fa7972bc70981516e44fb44353c2710558b4af4077871c1dba5e826c782b YM/CF/Py/Wall.lean
c0b7a596f65eaa791c52efd0e23c7cd6b3cfce44 1963317a3eeba716d2e3e50f769a889005a4d521e6ee8eae7339e901e8f0f0a8 YM/CF/Vale/Spur.lean
d4d45ad3a80d440ba473191701b4f4552be73f31 7f965908df575a871c2288d072be8d71cefd87dc13699e4dc78b27e3dc2dbff6 YM/CF/Skye/Pine.lean
c884764aecbe3c0f4ebacb6974418b1cde75ce4b ea424bc622ce159dd60957088d1a17b3c95f90e93ce9c2c12edc86e98ceff0fe YM/CF/Vp929/Retag/Energy.lean
b660c3dfcd8bb41053699820a3a29110069506c2 279ec6b4d040965ba0230ba305a06450e1c0b0de184e6efe030570aea929f10b YM/CF/Vp929/Retag/Entry.lean
113cc1ea6333f17cbf83fc9edc593b27e0ac85b7 c4b3357106f6b8c091dae44d79249e665acc528066e0217cfff56585b8221a5b YM/CF/Vp929/Retag/Registrars.lean
ee6721b3d4b63dea8270f7e6fae1b918f58a1629 6fef262ff8d7ed9ad2e18757a211fe6a7fe9cf4ac1c4c26a687c184d56d61951 YM/CF/Vp929/Retag/Afford.lean
4ad4e5329785f55164f898519460b225d51072a7 d57ffc8946af2c9b70f72f43880991c5fe4a0cc0fbc9ee38d5f86835c7692ebe YM/CF/Vp929/Retag/Mint.lean
68cb2a69be01d1de7b8bd142dbd74b9bc3d533fb b64e3f15e68d86073c0079b374b294c1569959e910035d25a00706e3523534fa YM/CF/Vp929/Retag/Size.lean
81dde6968451a39c293e0c0b88955c6f4678cecc 852d753d1b9fd17865ed67c6e7f15090b7692b872cbe2fc09767f85040585758 YM/CF/Vp929/Retag/Arrival.lean
~~~

Minimal local excerpts (only quantifier/repair/source law statements, no proof corpus):
~~~lean
theorem dactual (ε:ℝ) : ∃ (K:Teller SU.group)(R:Patch)(L:ChartRatio SU.group), K.j=4∧R.J=4∧Odd R.L.val∧LocalRatio L∧K.top.clip.direct≤1 ∧∃ (V:Grace K R L)(b₁:ℕ) (d:ℝ), 1 ≤ b₁ ∧ 0 < d ∧∃ (U:Grasp V.U (R.L^b₁) d)(W:GivenX V U)(M:Side)(J:Robes M V W), J.k ≤ J.roomX ∧∃ (N0:ℕ)(h:ℝ)(F C Q:ℝ→ℝ),1 ≤ h ∧ Pitching.Focus.Appointed J Chi.canonical Q F C h N0 ∧
       ∃ (Y:Prescription R (R.L^b₁)) (d₀ z:ℝ), Service V U W J Chi.canonical h F C Q Y N0 d₀ ∧ Retag V U W J h N0 d₀ ∧ CutFrom Q F C J Chi.canonical h Y N0 d₀ ∧ ε < z ∧ 1 ≤ Real.log z ∧ 0<z ∧ ∃ (c:ℝ)(F0:Scrolls (R.L^b₁)) (z':ℝ), Sculpture V Chi.canonical b₁ h F0 Q F c N0 J z' ∧ z'≤z ∧
       (∀ᵐ x ∂ volume, z ≤ x → DActual V W J Chi.canonical h F C Q b₁ N0 Y d₀ x optionalLaw) ∧
       ∃ x:ℝ,z ≤ x ∧ DActual V W J Chi.canonical h F C Q b₁ N0 Y d₀ x optionalLaw := by
 obtain ⟨K,L,p,v,f,C,P,d,Pg,V,T,b,v',e,x,U,W,M',J,t,H,Rh,G,s,p1,p2,p3,p4,F0,hP,KX,b',vL,c,l,b₀,DD,E,C0,h1,r,kT,d',P_,wp,g⟩:= ratevol_0 0
structure Robes (M:Side) (X:Grace K P R){X':Grasp X.U B e}(G:GivenX X X') where
 h:ℕ
 n:ℕ
 k:ℝ -- mask threshold absolute, post e small
 d:ℝ
 roomX:ℝ
 ht:0<k
 hv:0<d
 knot:2*d<firstRadius group
 hr:roomX<e
 ware: G.n≤h
 gran: X'.roundZ≤h
 rack (N:Side)(g:h≤ N.val): Scree.Loom (mid (N*M) B)
 roof(N H): Roof _ k roomX n (rack N H) -- syntax cast
 tick{c:Side}(g:h ≤ c.val)(p: h ≤ (c*P.L).val)(H:Ratio (mid (c*M) B) (mid (c*P.L*M) B))(z:H.count=P.L): ∀(q:Chi)(u:Pane (mid (c*P.L*M) B))(F:Forest (ratio H))(v:Orbit _), JointB H (seine H F q d u (rack c g v),rack c g v) roomX
 seed:∃ (s:ℕ)(a w d:ℝ), Tax P.L (ticketT (Thread K.j) true) false true a w s d ∧ s≤h ∧ e≤d
structure RocketV (C:Side)(N:Side)(U:Grasp V.U B d)(W:GivenX V U)(J:Robes M V W)(A:Scree.Loom (mid C B))(G:Ratio (mid C B) (mid N B))(q:Chi) :Prop where
 paid:Roof _ J.k J.roomX J.n A
 size: J.h≤(mid C B).val
 pose:∀ (F:Forest (ratio G))(Z:Pane (mid N B))(U:Orbit (mid C B)), JointB G (seine G F q J.d Z (A U), A U) J.roomX
 lamp(V:Pane n)(t: Ids n)(i:reach n):Disjoint (RG.flags u V) (win r i)→P (V,t) i=V i
67:def ReadyRoom (c:Clip) (L:Side) (y:ℝ) (b:BudgetPoint):Prop :=
90:  filter_upwards [liability_pay c hc,tiny 2 (1/1000) (by norm_num),leaf_room L,Real.tendsto_log_atTop.eventually Timing.many,Real.tendsto_log_atTop.eventually (Timing.cut c), Real.tendsto_log_atTop.eventually (Timing.nballs.eventually_ge_atTop 12), Real.tendsto_log_atTop.eventually (Timing.shrinking.eventually (ge_mem_nhds (Start.constants SU.group 6 2).2.1)), (Timing.growing.comp Real.tendsto_log_atTop).eventually_ge_atTop ((2:ℝ)*9^4), (Timing.growing.comp Real.tendsto_log_atTop).eventually_ge_atTop (512/share), eventually_gt_atTop (0:ℝ)] with y hy h l hm hq hr he hv ht hx b hb
105:  have hg:Q^2=y*b.threshold^2:= by rw [hb.threshold]; exact temp_square _ hx
61:  have Hz:y/4 ≤ z.re:= by linarith only [H.1,hw]
~~~
