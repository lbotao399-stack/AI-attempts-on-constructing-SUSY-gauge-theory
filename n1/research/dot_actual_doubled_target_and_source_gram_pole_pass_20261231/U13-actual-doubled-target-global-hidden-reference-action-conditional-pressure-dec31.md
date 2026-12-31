# Actual doubled target global hidden reference chart, fine/coarse action comparison and conditional pressure

Exact target first-stage geometry for both physical A and P (and same gauge part of their auxiliary integrals). Uses actual fine flux and odd two-link fermionLinks from #2684/#2690. This is a conditional actual hidden-gauge law given retained V; not the full signed gauge+fermion law or a fitted comparison.

## 1. One actual global reference for arbitrary V and both flux sectors

Use the exact root-fixed tree Haar reindex of the 2^4 fine tiles at odd roots f(x), with actual 4 kept links V and 45 hidden links C per coarse site. Define the *reference hidden configuration* Cref(V) by setting every fine edge inside its tile equal I, and every positive fine edge crossing from tile x to x+μ equal V_{xμ}, independent of the remaining three intra-tile bits. This agrees with all tree links and with each of the four kept b_e; the other crossing edges are true hidden variables. It is defined for every V, with no global small-angle/gauge assumption. Under a residual root gauge it transforms covariantly by the same root matrices, constant in each tile.

A fine plaquette in μν at Cref is I unless its starting fine site has r_μ=r_ν=1 (both edges cross their tile boundary); if both cross it is exactly the actual coarse plaquette U^c_{x,μν}. Each coarse plaquette corresponds to four such fine plaquettes (two choices of bits for each of the other two axes). For A all ξ_p=1 and coarse Ξ=1. For actual P the fine flux ξ_p=−1 exactly for (0,1) fine p at fine x_0=x_1=0. These are precisely both-cross plaquettes at coarse x_0=x_1=N−1, and all four transverse-bit choices carry the same sign. Thus define coarse Ξ_{x,μν}=−1 on that (0,1) corner (1 elsewhere); equivalently it is the product of fine signs in the actual 2×2 fine surface of that coarse face. Let s(U)=1−ReTr(U)/2=(1/2)||U−I||_op² for SU(2). With the exact physical gauge actions

  S_f^ξ(V,C)=Σ_{p fine} s(ξ_p U_p),   S_c^Ξ(V)=Σ_{p coarse} s(Ξ_p U^c_p),

we have the literal equality S_f^ξ(V,Cref(V))=4 S_c^Ξ(V), for both sectors and every V. This is a reference value, not the hidden-integrated effective interaction.

## 2. Uniform nonlinear action comparison, no global weak assumption

Define D(V,C)=Σ_{j hidden} ||C_j Cref_j(V)^−1−I||_op², invariant under residual root gauge. Each hidden transformed edge equals the root-to-v tree, true one fine edge, and inverse w-to-root tree. Compare to I if inside a tile, or to the true coarse two-link V if it crosses to the next tile. The resulting closed lifted loop lies in one tile or the rectangular union of two adjacent tiles (exactly one possible crossing axis). Fill this loop by a fixed number of fine elementary plaquettes *inside that box*: for each box vertex take a canonical axis-ordered monotone path from its lowest corner, compare the canonical path to v followed by edge v→w against canonical path to w by commuting one last step across the other ordered coordinates, cancel inverse step if necessary. Each swap uses a plaquette inside the box; concatenate these per-edge fillings, with canonical transport factors telescoping. The box has sides at most 3 fine steps and most 1, and loop length≤11, so number of plaquettes is an absolute constant. In P this box cannot contain a flux plaquette (nontrivial ξ requires crossing BOTH specified tile axes at their corner). Thus each hidden reference difference is bounded by the sum of actual ||ξ_p U_p−I|| in a fixed assigned local true box. These are genuine plaquette and path reads, with common seam lifts, not independent loop samples. Squaring and summing hidden edges gives D≤C_1 S_f^ξ: finite number of hidden edges and bounded boxes per tile, each fine plaquette appears at most a fixed number of times, also on tori by periodization. In the degenerate very small finite torus, use the same lifted bounded boxes and count repeated labels with their bounded multiplicity.

A true coarse plaquette is the boundary of its actual 2×2 fine tiled surface, based at an odd root. Its oriented product equals a product of the four fine plaquette holonomies with connecting transports/conjugations. Multiplying their central ξ yields exactly Ξ. Thus ||Ξ U^c_p−I||≤Σ_{four}||ξ U_p−I||, and s(Ξ U^c_p)≤4 Σ_{four}s(ξ U_p). These four-face sets for distinct coarse p are disjoint as fine plaquette labels: the orientation pair and odd transverse coordinates specify these tiled surfaces, and the coarse cells partition the two in-plane coordinates. Consequently S_c^Ξ≤4 S_f^ξ.

Conversely compare each actual fine plaquette product to its same fine plaquette at Cref(V). All fixed tree/kept links identical, each hidden edge difference contributes at most its ||C_j Cref_j^−1−I||, including inverses by unitarity. The same ξ multiplies both. Triangle plus square bound with fixed ≤4 factors and sum over p (each fine positive link in ≤6 plaquettes) gives S_f^ξ≤C_2[D+S_f^ξ(V,Cref)]≤C_3(D+S_c^Ξ). Hence for positive absolute c_*,C_* uniform in N, all V,C, and both A/P:

  c_*(S_c^Ξ(V)+D(V,C)) ≤ S_f^ξ(V,C) ≤ C_*(S_c^Ξ(V)+D(V,C)).

This is the actual gauge action comparison on the true root-fixed Haar density, with no old single-grid equality. Not a quadratic Hessian approximation. It also proves deterministic hidden relative weak-chart eligibility locally in the specified true fine boxes; conversion to a small-angle chart near I uses the local retained root gauge as before.

## 3. Exact conditional hidden positive measure and extensive pressure

Take the actual fixed target cutoff c (continuous nonnegative conjugation-invariant, c(1)>0; all these are the hypotheses of this gauge calculation), q(U)=c(U)/c(1). Let M_q≥1 bound q, choose δ0>0 and m_q>0 such that q(U)≥m_q for ||U−I||≤2δ0. On the actual true gauge law after removing common fine scalar [e^β c(1)]^{6(2N)^4}, define

  W_β^ξ(V)=∫_{hidden} e^{−β S_f^ξ(V,C)}∏_{p fine} q(ξ_p U_p(V,C)) dC.

This is an exact nonnegative function of the actual V, both sectors. The actual centered/Pf/auxiliary heat fermion read on this geometry is a function of V only; therefore the original (possibly signed/complex) normalized partition integrand disintegrates into that V-dependent read times this one W_β and conditional positive hidden measure whenever W_β>0. No sign of the fermion read, no independence under physical weighted law and no division by a cap zero.

Let M=N⁴ and h=45M hidden SU(2) links, D_real=3h. The preceding action lower bound and q≤M_q give, for β≥1,

  W_β^ξ(V)≤exp(C M) β^{−3h/2} exp(−c_* β S_c^Ξ(V)).

Indeed for fixed V each C_j translates right by Cref_j(V)^−1 independently under reference Haar. The normalized actual SU(2) radial integral ∫exp(−c_*β||U−I||²)dU≤C β^{−3/2} by Haar density sin²θ and chord²=4sin²(θ/2) (or the exact previously proved Haar radial moment identity). This is not an unproved independence of the interacting hidden law: we have bounded its full actual action and then integrated a positive product majorant. The q number is exactly 6(2N)^4=96M, hence exp(CM).

For V satisfying the literal coarse weak condition max_p||Ξ_p U^c_p−I||≤δ0, the reference fine plaquettes have deviation≤δ0. Restrict *each* true hidden coordinate to ball ||C_j Cref_j(V)^−1−I||≤r β^−1/2, choosing r>0 so 4r≤δ0. Then every fine plaquette lies within2δ0 of I after ξ, so q≥m_q (no clipped derivative or hidden cap division). Also D≤h r²/β, and upper action comparison gives β S_f^ξ≤C_*β S_c^Ξ+C_* h r². Actual Haar ball volume ≥c_r β^−3/2 for β≥1, again true sin²θ law. Therefore

  W_β^ξ(V)≥exp(−C M) β^{−3h/2} exp(−C_* β S_c^Ξ(V)).

Thus exact conditional gauge weight has hidden scalar logarithmic size −(135/2)M log β +O(M+β S_c), with that same dimension in A/P; the O(M) upper/lower constants are not equal scalar renormalizations. This bounds the difference from old one-grid startup and cannot be used to cancel actual fitted scalar differences. In particular it does not identify W with exp(−z S_eff) times a specified constant.

## 4. Same actual conditional global action tail

On the just-specified true weak coarse V, W_β>0. Fix β≥2. In the exact positive conditional hidden law dμ_{β,V}=W_β^−1 e^{−β S_f}∏q dC, the moment identity is literally

  E_{β,V}[exp((β/2) S_f^ξ)]=W_{β/2}^ξ(V)/W_β^ξ(V)

with the same actual cutoff, fixed V and flux. Use the preceding upper at β/2 and lower at β; the hidden β powers cancel up to 2^{3h/2}=exp(CM). Hence log E exp(β S_f/2)≤A M+B β S_c^Ξ(V) for constants independent of β,V,N. Jensen and Markov then give

  E_{β,V} S_f^ξ≤2B S_c^Ξ +2A M/β,
  μ_{β,V}{S_f^ξ≥2B S_c^Ξ+2A M/β+2u/β}≤e^{−u}  (u≥0).

D≤C_1 S_f^ξ yields the corresponding hidden relative action density and tail. If actual retained V is weak and has true S_c^Ξ(V)/M≤β^−γ, then average actual fine action and hidden squared relative deviation are O(β^−min(γ,1)) conditionally, and the expected fraction of hidden edges outside a fixed relative angle ball tends to zero by the nonnegative D bound. This is an actual first-target gauge contribution on the true conditional law; the auxiliary/physical fermion factor cannot affect this conditional law because held V fixes its complete read. Under a positive outer V law one may integrate this on the named V subset; for an arbitrary signed outer read it is only a conditional kernel, no probability assertion for the signed law.

The estimate is an extensive pressure/global density control. It does not give probability of an individual bad cell conditional on the entire physical history, or exponentially decaying localized flags, or an ordinary fit of the full nonlocal W_β(V). The event all coarse plaquettes weak or its density occurrence is not inferred from the estimate. To close the actual doubled target AuxInputs still need the complete local residual/flag expansion with its true fitted scalar, complex continuation and held P same-rule history. No native replay, score, or claim of TwistCompared.
