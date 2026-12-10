# R118: oblique projected temporal Berezin EOM removes the exterior Majorana legs without double shifts

D06 Issue #300 / PR #303, original Wilson–Majorana, human Renko6626 and native Dot Astra author, input `c5a0efe50f2e144f13e988c85ecbed6ff0004178`. Exact original action and all seams as in [reverse117.md](reverse117.md) `a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a` §§1–3, source transfer `75324f1cb1179284b54652d2eb2dc8f16e2087a5` Eq.(8), `all_slab_majorana_transfer.md` `e43f6139774cd87ca54f764fa8f9705667c8726c` Eqs.(2)–(9), and stress `c0622959cf28b586e86b71bf18abdea4ca146998` (29)–(31). Use the frozen D06 acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. No Codex, new measure, trajectory or rotated source. The algebra below is finite-cutoff on the actual positive spatial B strip; the quantitative source-contact estimate uses the same strict subpole β=4log N original signed/comass bounds as R117.

**What changes.** The entire reverse kinetic H† outer insertion is equivalent, up to an explicit summable physical contact, to fermion fields on a single slice with adjacent-slice gauge coefficients, plus just one species of central bond bilinear: earlier bar / later ψ. There is no remaining earlier ψ / later bar, ψψ, or barbar pair *across the two clocks*. Both neighboring gauge histories still enter. This is a true source-class reduction, not a proof of the resulting hard-clock estimate or of D06.

## 1. The actual directed coefficient and partial spatial inverse

Fix a clock τ and P=Pτ⁺, Q=1−P. Use J for a one-particle **source block** in this section, not the transfer Cholesky factor. Write D=L−H with L_t=D_s(t), H=Pτ⁻ Tτ+Pτ⁺ Tτ†. On the upper bond l→r=l+1, U=U_{lr} is the actual temporal shift/transport mapping spin-color functions on r back to l (identity in a legitimate local temporal gauge; retains AP sign and transported temporal holonomy when at the seam). It commutes the spin projections. The anchored source B_t=−P_s⁻ f_t T_s+P_s⁺ T_s† f_t contains the proper spatial link and f on their original sides. The exact R117 K_out={B,γτ H†}/4 has upper block

    J = (B_l P U + P U B_r)/4.                                      (1)

For f supported on the chosen source time t, the upper adjacent bond t,t+1 has only the first term; the lower adjacent bond t−1,t has only the second. The lower **matrix block** r,l for either such ordered bond is the charge transpose J^sharp, C_ch^{-1}J^T C_ch, as K_out is charge-selfadjoint. Superscripts on blocks reverse their endpoints. Q_Grass(J)=λᵀ C_ch J λ/2 below always uses the full charge matrix including both blocks, not a duplicate factor of two.

Let E_t=P (P L_t P|_{ran P})^{-1}P, extended by zero on Q. This inverse exists on **every held configuration** in our strip: P L_t P on P equals the spin-positive copy of B(t)/(2κ), B=I−κΣ(T_i+T_i†). Thus E_t on P equals 2κ B(t)^{-1}. This does not invert either the four-dimensional D or the whole same-slice L_t and holds with the actual spatial AP signs. Define

    R_l=L_l E_l,      R'_r=E_r L_r .

They are generally *oblique* projections, not spectral projectors: E_t L_t E_t=E_t, P R_l=P and R'_r P=P. Every map is covariant on its own gauge slice. For **each** anchored adjacent bond define the only nonzero blocks of that bond's field variation A by

    A_{lr}= E_l J,         (A_{rl})^sharp = (1−R_l) J E_r.          (2)

Sum these A over the actual upper and lower bond contributions for the original local source. Under a time-dependent gauge frame G_t the right sides transform with the indicated endpoint pair: J → G_l J G_r^{-1}, left/right E and L remain in their own slice representations. Never commute an earlier gauge coefficient through U or through electric convolution.

## 2. Exact reduction, no projection on charged intermediate states

Immediately A_lr=P A_lr; A_rl=Q A_rl since E_r^sharp has left support Q (P^sharp=Q). The upper block of L A + A^sharp L is R_l J+(1−R_l)J R'_r. Its discarded upper remainder is

    J₀ = (1−R_l)J(1−R'_r) = Q J₀ Q.                              (3)

The equality follows from P(1−R_l)=0 and (1−R'_r)P=0; no approximation and no assumed invertibility on both spin components. Its lower partner is J₀^sharp. Denote the resulting full charge-self matrix by K₀ after summing the specified bonds. For time distances ±2 the upper block of H A is Q U P A_forward=0 and the lower block P U† Q A_back=0. Therefore H A and its charge transpose A^sharp H are purely *fermion-site diagonal in time* for uncollapsed periods; this is why the usual D_s^{-1} exterior EOM's unwanted two-step hop does not appear. The explicit remaining diagonal S=H A+A^sharp H has

    (H A)_{tt}=Q U_{t,t+1} A_{t+1,t} + P U_{t,t−1} A_{t−1,t},
    S_{tt}=(H A)_{tt}+[(H A)_{tt}]^sharp.

The link U_{t,t−1} here is the original backward transport, equal to U_{t−1,t}† including the seam. Although the λ's of S are both at t, its coefficients depend on the adjacent gauge slice through (2), and can carry two temporal transports; S is **not** automatically a one-slice source for R117's hard theorem. Exactly

    K_out = K₀ + S + (D A + A^sharp D),          Tr A =0 .          (4)

The trace is zero because A has temporal off-diagonal blocks only, before any gauge integration. This is on the unchanged native field, not a projected action or a sign-indefinite charge-sector trace.

To see the external legs left in (3), put G_l=Q L_l E_l, V_r=E_r L_r Q, so 1−R_l=Q−G_l, 1−R'_r=Q−V_r. From (1),

    J₀ = −[(Q−G_l) B_l P U V_r + G_l U P B_r (Q−V_r)]/4 .         (5)

Each term has its earlier coefficient, original temporal transport, and later coefficient in exactly that order. In the pinned coherent convention λ_lᵀ C_ch=[ψ_lᵀ ε,barψ_l] and λ_r=(ε barψ_rᵀ,ψ_r)ᵀ. Thus the chronological coefficient λ_lᵀ C_ch J₀ λ_r is **only barψ_l (J₀|QQ) ψ_r**. Equivalently the intermediate CAR species is a single c†_i c_j: in local temporal gauge the raw central bond has C_l c_i† K c_j C_r with the earlier and later spatial gauge coefficients of (5) still on their own sides. The bare c's commute with unmodified electric K; the two gauge coefficients generally do not. The adjacent-gauge terms S_{tt} map via the literal on-site Eq.(8), also retaining their coefficient clocks. In particular anomalous pairs may occur *onsite*, not across this bond. The remaining supplier is now the source actually specified by (5) and S, i.e. central normal occupation with two anchored rational gauge factors and pointlike-in-fermion-time quadratic terms with neighboring gauge reattachment. No inverse K on their exact rational factors, site hard estimate, or completion claimed.

## 3. Physical source class and the true EOM contact

Define b(M)=γ5 (M^sharp)† γ5 (with source/target γ5 on their own spaces). It is an antilinear *multiplicative* operation: the two order and endpoint reversals cancel. It commutes with sharp by unitarity of C_ch and γ5^sharp=γ5. P and Q satisfy b(P)=P,b(Q)=Q since γ5 interchanges P,Q and P^sharp=Q. The original L,H and K_out are fixed by b: they are charge-self and γ5-Hermitian (K_out is the difference between such K_rev and K_in, R117). In particular the individual oriented J in (1) is b-fixed at its l,r endpoints; this need not hold for an arbitrary nonphysical upper block. E_t is then fixed using the inverse on ran P (or E by the actual spin-diagonal Hermitian spatial B inverse), as are R_l,R'_r and A, including the sharp-reconstructed reverse block. Thus K₀ and S, individually charge-self, each have ordinary γ5-Hermiticity. The transformed source Z_x=K₀,x+S_x is genuinely an admissible source matrix, not a complex mark declared positive by fiat. This argument does not assert that an asymmetrically chosen A separately has geometric time-reflection parity.

For the native Berezin variation δ_A λ=Aλ on each held gauge, exactly (R116 fermion_stress116 Eq.(1))

    ⟨Q_Grass(K_out,x) O⟩ = ⟨Q_Grass(Z_x) O⟩ + ⟨δ_{A_x} O⟩ .       (6)

No derivative of gauge coefficients appears, since only λ changes. For a literal quadratic spectator Q_Grass(J_y), δ_A acts by Q_Grass(A^sharp J_y+J_y A), with the displayed **plus** sign and no factor-of-two or trace term. This matrix remains charge-self and b-fixed for a compatible spectator and our A. For O=1 the source means coincide. Twice applying (6) gives the exact connected two-point replacement

    C(K_out,x,K_out,y) − C(Z_x,Z_y)
       = ⟨Q_Grass(A_x^sharp K_out,y+K_out,y A_x)⟩
       + ⟨Q_Grass(A_y^sharp Z_x+Z_x A_y)⟩ .                        (7)

It subtracts the true overlap, not an ordinary equal-clock squared mark. These two contacts vanish for disjoint clock neighborhoods and have a summable spatial row, although unlike a strictly local stencil they can have nonzero exponentially small spatial tails.

For the last estimate, each single-anchor B_s(f) has bounded rank, supported on the endpoints of one bond, with bounded norm. The actual B^{-1} in E has a uniformly convergent nearest-neighbor series with 6κ≤ρ*<1, including at the seams. Conjugating B by multiplication with e^{c dist(x,·)} changes each hop norm by at most e^c, so B^{-1} stays bounded under either sign of that weight for c>0 small with 6κe^c<1. The other factors are bounded fixed hops (H,U,L) and boundedly many such inverses, flanking the finite-rank B_s(f). Consequently A_x,K_out,x,Z_x and charge transposes have uniformly bounded rank and weighted trace norm ||w_x M w_x||₁≤C for w_x=e^{c dist_sp(x,·)} (fixed O(1) offsets absorbed), uniformly in held gauge. Hence ||A_x^sharp J_y+J_y A_x||₁≤C e^{−c dist_sp(x,y)} for J_y=K_out,y or Z_y: between the weighted operators the multiplier w_x^{-1}w_y^{-1} has this sup bound by the triangle inequality. Time support is exactly as in (2)–(4).

These are assertions about genuine *normalized expectations* in (7) too, not about positivity of individual odd insertions. On the original good event the invertible native propagator norm ≤Cβ gives |⟨Q_Grass(M)⟩ at held gauge|≤Cβ||M||₁ by the inverse trace. At bad fields use the original complementary-minor comass bound (R78's input `f2f17d338387bba7ef075c905fcffe116fae9151` (1)–(5), see compressed_gibbs_heatbath §1): an undivided first Pfaffian jet in the skew direction C_ch M is ≤C||M||₁ u^{-1} times the clipped singular-value product (u=c₀/β), since a complementary Pfaffian minor removes at most one paired singular value, bounded by the product of all clipped values divided by u. Equivalently put the skew matrix in unitary skew-normal form and the linear coefficient sums the corresponding two-index entries times the complementary products, bounded by the trace norm. No division by a bad or zero Pfaffian. The integrated clipped bad mass is ≤Z e^{-cβ²}; good mass relative to Z bounded on the original strict subpole. Thus the RHS of (7) has finite time support and absolute spatial row O(polyβ), i.e. its full Fourier symbol is bounded per p uniformly, and averaging over a soft transverse ball costs O(polyβ W³), W≥c/N. We do not bound the noncontact Z_x self here. In particular the contact alone is not a positive f-sum for (5).

## 4. Checks and next interface

`EomProject118.lean` (Lean 4.36/mathlib strict, nine finite declarations) checks the noncommuting oblique split, compressed residual, assignment, forbidden two-step products, full EOM identity, and earlier/later residual products. `verify_eom_project118.py` computes the original gamma and Wilson shift matrices on a full 2×2×2 spatial cubic grid with six noncollapsed times, all AP shifts, distinct noncommuting adjoint SO(3) rotations lifted from SU(2), one anchored spatial profile and all directions/times, using exact reduction of real/complex rational inputs modulo 1009 (both choices of i for conjugation). It checks 36 block reductions, all with nonzero inner remainders, b-compatibility, site vs ±2, zero trace, and an actual overlapping Gaussian Wick/EOM contraction (=427 modulo 1009) using the invertible full finite sample. This is an exact regression on polynomial identities over a finite field, not real spectral evidence or a formal verification of nonperturbative estimates. Author's python3 −I −B and lake env lean −t0 −DwarningAsError=true replays both exited 0; the Lean axiom prints show only propext or none.

Potential next attack: (5) eliminates anomalous and exterior CAR species *across* the two times; all gauge coefficients are finite sums/products of spatial hops and anchored B^{-1} factors. Analyze the coefficient on the later side in terms of earlier links and true temporal plaquette changes or find a true two-placement estimate for that central occupation. A fully finite-degree approximant can use the separate selective-return [twocut118.md](twocut118.md), but that theorem only supplies midpoint electric costs, not the required J-relative thermal commutator or the nonzero physical soft angular sector. No score, route or G change.
