# Independent exact SVD deficit and local half-coefficient normalization

26 December UTC, Dot independent audit of independent reviewer exact deficit draft and N8/large-N half-power proofs. ACCEPT exact D and the resulting normalized coefficient scaling. No repo/score writes or continuum β∼log N claim.

## 1. Direct exact deficit: integrate the simultaneous eigenvalue shift

Use ordered squared singular values x≥y≥z≥0 of a real 3×4 matrix, Lebesgue pushforward C_sv (x−y)(x−z)(y−z) dx dy dz. Set P=e2=xy+xz+yz and trace insertion s=x+y+z. From the previous Mellin audit, the finite central trace coefficient is −C_sv c^{-7/2}D, c=2V/N⁴, where D=∫_0∞[1/2−F(x)]dx and the explicit F is the y,z integral of s Vandermonde e^{-P} at fixed largest eigenvalue x.

Here is an independent shorter exact derivation, avoiding multidimensional rational primitive. For a sharp bound x≤L define

 I(L)=∫_{0≤z≤y≤x≤L} s (x−y)(x−z)(y−z)e^{-P} dx dy dz
     =∫_0^L F(x)dx.

Put u=x−y≥0, v=y−z≥0, keep z≥0, so x=z+u+v,y=z+v. The Jacobian is one, Vandermonde=u v(u+v) independent of z, and

 P=3z²+2z(u+2v)+v(u+v),    ∂_zP=2(3z+u+2v)=2s.

(The derivative is at fixed u,v.) Integrate z exactly up to L−u−v:

 I(L)= (1/2)∫_{u,v≥0,u+v≤L} u v(u+v)e^{-v(u+v)} du dv − E_L,

 E_L=(1/2)∫_{0≤z≤y≤L}(L−y)(L−z)(y−z)e^{−L(y+z)−yz}dy dz.

The second integral is the upper-x boundary. Substitute y=a/L,z=b/L: Vandermonde≤L(a−b), Jacobian L^-2, e^{-L(y+z)−yz}≤e^-a-b. Hence 0≤E_L≤C/L→0.

In the first integral put t=u+v and a=t v. Exact Jacobian yields

 (1/2)∫_0^L dt∫_0^{t²} a(1−a/t²)e^-a da.

Its limiting radial constant is 1/2. Subtract from L/2 and extend t→∞; all integrands nonnegative, so Tonelli gives

 lim_{L→∞} [L/2−I(L)]
   = (1/2)∫_0∞ dt∫_{t²}∞ a e^-a da
     +(1/2)∫_0∞ dt t^-2 ∫_0^{t²} a² e^-a da
   = (1/2)∫_0∞ a e^-a √a da
     +(1/2)∫_0∞ a²e^-a ∫_{√a}∞ t^-2dt da
   = Γ(5/2) = 3√π/4.

This is exactly D by definition (prior F(x)≤1/2 and integrable deficit already established). The sharp largest-eigenvalue cutoff is valid for computing this model finite part directly; smooth local cutoffs produce the same half coefficient by dominated convergence of the integrable deficit and change only the regular leading term. No numerical integration or analytic continuation of a divergent unregulated SVD integral is required.

The other agent's independent rational primitive also checks: derivative of [−z+27/z−32z/(1+z²)+64z/(1+z²)^2−256z/(1+z²)^3]/15 equals [−1−27/z²+32/(1+z²)−256/(1+z²)^2+1536/(1+z²)^3−1536/(1+z²)^4]/15 exactly, and its values at z=1 and z=√3 are −2/5 and zero. Multiplying 2/5 by Γ(7/2) gives 3√π/4, matching the direct proof. The direct derivation above independently establishes D without needing every intermediate substitution in the rational approach.

## 2. Leading vacuum logarithm b0 and the positive J integral

For the pure quartic constant-density model, scaling x,y,z by (cβ)^−1/2 gives measure/Vandermonde factor (cβ)^−3. At large x use y=a/x,z=b/x as in the previous audit; Vandermonde ×dy dz is (a−b)(1−a/x²)(1−b/x²)/x, with e2=a+b+ab/x² and domain 0≤b≤a≤x². Thus the radial factor is (1/2)/x+O(x^-3) by dominated moment estimates, since ∫_{a≥b≥0}(a−b)e^-a-b da db=1/2. Largest eigenvalue cutoff L≈√(cβ) times fixed radius squared contributes (1/4)logβ. Therefore per central chart

 b0^center = c00 C_sv c^{-3}/4,

with division by four, **not** c^(-3/4). The c00 is the full leading normal Gaussian density at center (including β-independent factor), and C_sv the same ordered squared-singular-value measure constant used in D. Ratios below are unchanged by summing 16 center-related charts. Regular compact patches have no logarithm, and higher angular or r terms cannot change b0.

Define the finite positive integral

 J=∫_{x≥y≥z≥0} (x−y)(x−z)(y−z) e^{-e2} (e3/e2) dx dy dz.

At large x, e3/e2≤z=b/x and Vandermonde×dy dz≤(a−b)/x, so the absolute integrand in x after integration over a,b is bounded by C/x²; small x is integrable by elementary powers. Strict positivity follows from positive distinct eigenvalues. Thus no finite part or logarithm is involved in J.

On S^11, I0=FP∫P4^-7/2 dω and I1=∫P4^-7/2 (e3/e2)dω (the ratio e3/e2 homogeneous degree two in h). Exact radial integration and the homogeneous trace result give

 Γ(7/2) I0/4 = −C_sv c^-7/2 D,
 Γ(7/2) I1/4 = +C_sv c^-7/2 J.

For I1 ordinary absolute radial integration is justified by the finite SVD bound just given. For I0 this is the same half-pole Mellin residue of the cutoff homogeneous trace observable, fixed by the earlier audit; endpoint regular terms cannot contribute. The scaling c^-7/2 comes from measure c^-3 and degree-two insertion c^-1/2, not a change of Lie basis.

## 3. Vacuum/local coefficient and large-N scaling

From the prior verified N8/large-N angular result,

 a1^center = Γ(7/2)/4 [(α+7c00/(9N²)) I0 − (7c00/(6N²)) I1].

Divide by b0^center and insert the exact identities:

 a1/b0 = −4 c^-1/2 [ ((α/c00)+7/(9N²))D + 7J/(6N²)]
       = −4 c^-1/2 [ (4Δ_N/N²+4/(9N²))D + 7J/(6N²)].

This has the same coefficient for the full partition since each transported center amplitude multiplies both b0 and a1; regular patches do not contribute to either log-leading or half-index1. For equal N, c=2V/N⁴=2. The independent heat/Jacobi proof gives Δ_N/N²→log2/π². Hence

 a1/b0 → −4/√2 ×4log2/π² ×3√π/4
         = −12 log2/(√2 π^(3/2)).

The local plaquette statement from the exact β derivative divides the normalized coefficient by 12V, not 6V (the extra 1/2 comes from differentiating β^-1/2). Thus

 a1/(12 V b0) ∼ −log2/(√2 π^(3/2) V).

This verifies the actual leading large fixed-volume scaling of the half-power coefficient. It does not provide an N-uniform error bound for the β expansion; the term is explicitly volume-diluted in this coefficient comparison but cannot be extrapolated directly to β∼log N or renormalized SUSY action. No need to evaluate J to establish this limit because it is finite, fixed and multiplied by N^-2.

## 4. Independent exact J value by divergence identities (and full primitive check)

The subsequent agent note overlap_np_toron_local_half_power_volume_dilution_dec26.md evaluates J=√π/28 via elementary rational integration. I verified every substitution: e^-P/P=∫_1∞ e^-τP dτ and homogeneous τ scaling give J=(2/7)K, K=∫Vand xyz e^-P. Under y=a/x,z=b/x,b=at,x=√a/u, Vand xyz measure becomes a^(7/2)t(1−t)(1−u²)(1−tu²) da dt du, with e^-a(1+t+tu²); a integration gives Γ(9/2), times 2/7 gives Γ(7/2). The v=u/√(A+tu²) substitution has exactly factor A^(k−s+1/2) and (1−tv²)^(s−k−3/2); expanding (1−u²)(1−tu²) gives the stated inner bracket. Exact SymPy rational simplification after z=√(1+2t) verified R_J reduction identically zero residual, P_J'−R_J identically zero, and endpoint difference precisely 2/105. Therefore J=(2/105)Γ(7/2)=√π/28. Independent 60-digit direct positive double integral yielded 0.0633019232466255724035059815478980422427696234329423974362074, agreeing all printed digits with √π/28 (numerical check only).

There is an independent substantially simpler proof avoiding the rational substitutions. On the ordered eigenvalue domain x≥y≥z≥0 with x≤L, let V(λ)=Vandermonde, s=e1, P=e2, and define I(L)=∫ V e^-P s = L/2−D+o(1) as above. Define H(L)=∫V e^-P s P and K(L)=∫V e^-P e3. All integrals here finite, and K(L) has a finite global positive limit K since J=(2/7)K by Tonelli and J finite (or directly rescale y=a/x,z=b/x, yielding large-x decay x^-2).

Integrate the divergence of V e^-P times vector field with entries λ_i s on this domain. The ordinary divergence of λ_i s is 4s, its derivative on V gives 3s by Vandermonde homogeneity, and its derivative on e^-P is −2sP. Therefore

  7 I(L)−2 H(L)=B_2(L).

All boundary contributions vanish at x=y,y=z because V=0 and at z=0 because λ_z=0. At x=L the boundary flux is B_2=∫ V e^-P L s dy dz. Put y=a/L,z=b/L. It is L G(L)+O(L^-1), with G(L) from the previous vacuum logarithm proof, G(L)=1/2+O(L^-2) by exponential-moment bounds. The correction from s=L+(a+b)/L is indeed O(L^-1). Thus B_2(L)=L/2+O(L^-1), with no constant finite part. It follows FP H=−7D/2.

Next integrate divergence of V e^-P times λ_i². Its ordinary divergence is 2s; the Vandermonde derivative is Σ_{i<j}(λ_i²−λ_j²)/(λ_i−λ_j)=2s, and the action derivative is −(s e2−3e3), by elementary symmetric-polynomial identity Σ λ_i²(s−λ_i)=s e2−3e3. Hence

  4 I(L)−H(L)+3K(L)=B_1(L),

same vanishing boundaries, B_1(L)=∫V e^-P L²dy dz=L G(L)=L/2+O(L^-1). Taking constant finite parts now gives −4D+7D/2+3K=0, i.e. K=D/6. By positive Laplace/rescaling J=(2/7)K=D/21=√π/28. This is a fully independent exact proof of the second geometric constant and does not rely on evaluating a divergent integral before its finite cutoff.

Substitute both constants in the already checked ratio:

  a1^Z/b0=−6√(2π)(Δ_N+1/8)/N².

Thus the exact sign threshold is Δ_N=−1/8, not merely the earlier sufficient −1/9.

## 5. Exact sign reversal on N4, N6, N8

Extended the exact BigInt outward interval checker (scale L=10^32) from N8 to N4 and N6. Use cos table for N4 on multiples π/4: [1,√2/2,0,−√2/2,−1,−√2/2,0,√2/2]; for N6 on multiples π/6: [1,√3/2,1/2,0,−1/2,−√3/2,−1,−√3/2,−1/2,0,1/2,√3/2]. All radicals enclosed by integer isqrt as before; sin(mπ/N)=cos((N/2−m)π/N). Both grids iterate all N^4 tuples (AP odd indices, periodic even, exclude only all-zero periodic). The f'',b'' arithmetic itself unchanged. Results (divide endpoints by 10^32):

 N4 Δ∈[−53653550123745012173387435915235,−53653550123745012173387435910983],
 N6 Δ∈[−63788381169270804381853649334969,−63788381169270804381853649318131],
 N8 Δ∈[43440730874355051435113141823801,43440730874355051435113141915137].

Exact sign assertions used 8*Δ_upper+L<0 for N4,N6, and 8*Δ_lower+L>0 for N8. Hence the fixed-volume vacuum and local half-power coefficient is strictly **positive** at N4 and N6, strictly **negative** at N8, and negative for all sufficiently large even equal extents by the independent heat limit. This sign reversal is real and not a rounding artifact; it concerns the coefficient of β^-3/2/logβ after subtracting the full leading rational log term, not the sign of the entire local plaquette expectation (nonnegative). No conclusion about every intermediate N or any physical Q-action coefficient follows.
