# D05: native residual amplification bound per compact charge flip

Use exact AP half-overlap, original strict collar and gauge weight, N=32·3^j, β=3 log N/π². Let x be any fixed multiple of the physical G_P floor 3/(8N²), m=√x, and p_m the actual affine positive-mass Pfaffian. This result estimates the same-history physical residual G_P/P_L on the original compact first-lift charge orbits. It does not identify the actual measure of exceptional incoming soft moments or of base +4 sectors.

**A scalar matched-to-massive correction with cutoff-uniform derivative.** Use the exact G_P of 10:42: for s∈(0,1), log g_P(s,x)=log s+ℓ(z), z=s/[x(1−s)], ℓ(z)=E E₁(cz/R), η(z)=E exp(−cz/R). The dilation R is the fixed Gamma-shape-three plus atom mixture (ElogR=0 and finite E1/R). For the positive operator Q_x=x |D_m|⁻², eigenvalue q=x/[s+x(1−s)] lies in [x,1] and z=(1−q)/(q−x). Therefore exactly
 log G_P(U)=log p_m(U)+(1/4)Tr F_x(Q_x(U)),
 F_x(q)=log[(1−q)/(1−x)]+ℓ((1−q)/(q−x)).
The continuous endpoint values are zero (unit slot q=x, exact zero slot q=1). On the interior
 F_x′(q)=(η(z)−1)/(1−q)+η(z)/(q−x).
There is a uniform bound |F_x′|≤C for all small x: near q=1 use 1−η≤c z E1/R and q−x bounded below. Near q=x use η(z)≤C/(1+z) from e^−y≤C/(1+y) and finite E R, and (q−x)=(1−x)/(1+z). The other summands are bounded in those two respective ranges. This is an end-to-end positive-mass matched scalar identity, not a termwise absolute trace estimate across UV modes.

**Any actual compact filling, even changing index.** Suppose admitted U,V differ on at most K fixed positive links, not necessarily adjacent. Let A be their endpoint set and B a scalar multiplication by exp(−γ dist(.,A)) for small volume-independent γ. The exact physical overlap difference has ΔD=B C B with s_j(C)≤C_K e^−c_K j, from the 08:12 weighted polynomial tail proof (finite support ΔH_W, common uniform Wilson gap). Define the mass-regularized *incoming* local moment
 M_A(U;m)=||D_m(U)⁻¹ B||²_HS=Tr[B²|D_m(U)|⁻²].
It is well defined even if the incoming field has physical zero modes, and it refers solely to that same original U, not a neutral template or chosen spectral reference. Put L_U=D_m(U)⁻¹, L_V=D_m(V)⁻¹, both with operator norm ≤1/m. Exact massive difference gives
 ΔL=−(1−m)L_V B C B L_U,
 ΔQ=x[(ΔL)L_V†+L_U(ΔL)†].
For each of the two terms in ΔQ, truncated C of rank j has induced rank at most j and exponential operator tail:
 s_j(term)≤C_K√M_A(U;m) e^−c_K j.
In the first term product use ||L_V B||≤1/m, ||B L_U||≤√M_A (normality) and ||L_V†||≤1/m; the x=m² cancels both outgoing inverse floors. In the second term use ||L_U L_U†B||≤√M_A/m and ||B L_V†||≤1/m. Singular interlacing for sums yields the same exponential form with modified constants for ΔQ. Also ||ΔQ||≤1 since both Q lie between 0 and 1. Summing min(1,C_K√M_A e^−c_K j) therefore gives
 ||ΔQ||₁≤C_K log(2+M_A).
The Hermitian eigenvalue trace-norm displacement inequality and scalar F_x Lipschitz control the matched trace difference, with no outgoing local soft moment. No path crossing an index component is used.

The actual positive-mass determinant ratio satisfies
 p_m(V)/p_m(U)=|det[I+(1−m) C B L_U B]|^½ ≤ exp[C_K log²(2+M_A)].
Indeed the singulars of C B L_U B are bounded by C_K√M_A e^−c_K j, and ∏(1+s_j) bounds the determinant in modulus by min-max. Splitting its log sum at j≈log(2+M_A) proves the stated growth. Insert the exact matched trace correction to obtain the same one-sided bound
 log[G_P(V)/G_P(U)] ≤ C_K log²(2+M_A(U;m)).
This holds for the full compensator, not just the protected zero factors. Combined with the true first-lift comparison P_L(V)/P_L(U) bounded both ways by constants on the repository's fixed active charge templates (unchanged Q_3, uniform lift inverse, compact trace norm), it proves the corresponding native upper residual flip log for R=G_P/P_L.

**Consequences at the exact first-lift odds, then actual GP transfer.** On a complete active orbit let U_i^0 be the actual *paired failure* history with all other bits identical to a possible successful state. The original first-lift conditional success odds obey C N^−b with b=27/5−3ε/π². Under the actual compensated weights on this very fiber the decisive upper odds are therefore
 odds_{P,i} ≤ C N^−b exp[C_K log²(2+M_{A_i}(U_i^0;m))].
No proxy-sector averaging occurs: this is the exact change of conditional density on two states. Let a=b−4>0 for the original β. Choose fixed κ>0 sufficiently small that C_K κ²<a/2. Sum true conditional probabilities over M≤N⁴ sites to get
 ν_P{some successful i with log(2+M_{A_i}(U_i^0;m))≤κ√log N} ≤ C N^−a/2.
This holds orbitwise and then under the actual compensated orbit marginal. The threshold can also be any o(√log N), giving N^−a+o(1). Since original terminal-detected source B_T/G_P is pointwise bounded, its fraction in Z_G units on the indicated event obeys the same bound. For a genuine base q=0 orbit, actual +4 means one success; hence a nonvanishing +4 detected contribution produced on such orbits requires a paired failure whose mass-regularized anchored M exceeds exp(c√log N)−2. The statement is only necessary; it does not infer that such an incoming moment exists with adequate mass. For base q≤0 with multiple activations, any success at moderate incoming M remains negligible by the same union. Base q=+1 configurations that need no activation are not covered by this obstruction; they are termed *native base-charge* here, not assumed geometrically diffuse.

**Precisely what the soft condition measures.** The witness M uses all scales under 1/(m²+(1−m²)σ²) and can be large even when only intermediate modes contribute; it should not be reported as a detected physical quartet unless separately localized in spectral scale. No proof is given that the actual paired-failure high-M event or the native-base charged fraction is small or positive, and no bounded J_P/Z₀ or physical D05 common limit follows. This strengthens the ownership of the missing factor: the ≥log N amplification identified at 12:42 must enter through a true incoming local regularized inverse moment, not through the protected-mode floor alone. No gate or score change.

Actual positive-moment version (stronger specificity than the 12:42 lifted Rényi test). For each active site i and conditional spectator state, ν_P(X_i=1|spectators) = odds_{P,i} ν_P(X_i=0|spectators). Hence summing under the original G_P law gives ν_P(any activated site) ≤ C N^(−a) E_{ν_P}[V⁻¹ Σ_{i active} 1_{X_i=0} exp(C_K log²(2+M_{A_i}(U;m)))]. The failure moment on the right is evaluated at the current actual history U, not a virtual smooth center. Thus a nonvanishing activated terminal fraction requires this explicit positive local inverse moment under the original compensated law to grow at least as N^a. For base q=0 one may restrict the failures paired with a sole success to the actual all-failure subensemble, so this necessary moment can be assigned to base-neutral histories if desired. This still excludes no native base +4 contribution.

**Scope of the local input.** The weighted exponential singular bound on C is the nontrivial compact sign-difference input. It uses a common Wilson-kernel gap and fixed link count K. Merely using exponential spatial locality of D to truncate in a four-dimensional ball would give a weaker j^(1/4) exponent and would not justify the log² result. The reference massive affine Pfaffian is an exact algebraic match for the bound; the concluding measure is the same original G_P as in the D05 calibration, not a simulation under an m>0 Gibbs law.