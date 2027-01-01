# Actual doubled-target free gauge Schur reentry into original variable Gauge rows

This supplies the literal target initial quadratic **within the exact diagonal quotient class** of original overlap_gauge_rows_dec25.md (1)–(4), and proves its actual variable-width free gauge predictor estimates. It does not identify the new target physical fit with old bare Wilson or prove nonlinear outer running. Uses the actual doubled-tree Schur and true first scalar Maxwell fit; original free averaged/rooted map and normalized soft noise conventions retained.

## 1. Exact initial target hard two-link Gaussian in the diagonal quotient class

At the actual first stationary identity chart the fine quadratic is the literal unit-coefficient Wilson curl form P_f(k)=Δ_f(k)I−v(k)v(-k)^T, v_μ(k)=exp(ik_μ)−1, Δ=Σ v_μ(k)v_μ(-k). For coarse p the fine aliases k=(p+2πl)/2 with l∈{0,1}⁴ carry the actual ordered two-link sum from the odd root. Up to the fixed common phase from odd origin translation (absorbed into each fine alias amplitude, unitary on real p), its exact symbol is diagonal q2(k)_μ=1+exp(ik_μ)=2 r_2(k_μ). Crucial gradient identity q2(k)v(k)=v(p) exactly. Use actual physical normalization of Fourier action: fine quadratic L^4Σ_l A_l^* P_f A_l/2 with L=2, and constraint B=Σ_l q2(k_l) A_l (actual raw coarse twice-link angle, no averaging/massive noise). Root tree fixing is just one gauge slice for this constraint; all root-fixed gradient transformations with B unchanged leave curl energy, so minimizing on the slice gives same stationary Schur as the full constrained problem. Harmonic variables handled below.

For real p≠0 all fine aliases nonzero. Define the full **diagonal** positive reference covariance

  D_T(p)_μ = 2^-4 Σ_{l∈(Z/2)^4} q2(k_l)_μ q2(-k_l)_μ /Δ_f(k_l)
           = 2^-2 Σ_l |r_2|²(k_l,μ)/Δ_f(k_l).

Complex notation |f|²(z)=f(z)f(-z), NEVER pointwise modulus at complex z. Let E=D_T^-1 and λ=P_eff=E−E v(p)v(-p)^T E/(v(-p)^T E v(p)). This is precisely the class of original Gauge rows (4). To prove actual equality with the target Schur, take particular alias A_l^0=2^-4 Δ_f(k_l)^−1 q2(-k_l) λ B. The gradient identity gives v(-k_l)^T q2(-k_l)λ=0, so 2^4 P_f A_l^0=q2(-k_l)λ B. Its coarse sum is D_T λ B= B−v (v(-p)^T E B)/(v(-p)^T E v), i.e. deficit purely coarse gradient. Add fine gradients on aliases to achieve this gradient; q2 maps fine gradients onto coarse gradients (even principal alias alone suffices because identity q2v=v(p)). This achieves exact hard constraint and leaves stationarity quadratic. By convexity it is minimizing; Lagrange multiplier λ B equals derivative of minimized energy, so exact S(p)=λ, not just comparison. One can choose the representative assigning longitudinal gradient to aliases by original normalized \hat D prescription with k_soft^-1=0, but actual tree representative gives same form. At p=0 choose A_0=B/2, all other aliases zero before root-fixed tree gauge: constant fine field has zero curl and satisfies true constraint; hence S(0)=0. Additional fine gradients/torons do not change minimized value. The analytic formula below extends the punctured expression to this value. This is a *hard L2,J=0* initial step, no artificial noise or old fitted scalar.

## 2. Original subsequent soft steps and exact variable covariance product

Now use the actual original Gauge rows dec25 §1 soft linear averaged line at every subsequent ordinary step s+1→s of width L=L_{s+1} odd power of3, with actual smoothing J=J_{s+1} and normalized noise k=k_{s+1}>0. Assume the same original positive lower bound on k used in that theorem (or its current fixed-index bound; no new noise chosen). Its true average symbol q(z)_μ=L r_L(z_μ) g_L(z)^J satisfies q(z)v(z)=g_L(z)^J v(p), p=Lz. The normalized soft quadratic minimization is exactly original (6), with fine form in diagonal quotient class. Thus Lemma1 including its L^-4 factor applies without change:

  D_s(p)_μ = 1/k_{s+1} + L^-2 Σ_{l mod L} |r_L|²(z_l,μ) |g_L|^{2J}(z_l) D_{s+1}(z_l)_μ,

and P_s=(4). Actual target starting value is the above D_T (first hidden hard L2), not the old D_N. This is the literal original normalized gauge-shape recursion, with physical fitted scalar multiplying it as in original running convention; no claim of later β values from this free computation.

Allow variable J_t with original Spin history §1–2 (blob 74bd292239c35addb62e0774ca61a0914f78a452) 0≤J_{t+1}−J_t≤1, odd widths≥3, J_t≥6. For s≤u≤T let M_{s,u}=∏_{s<t≤u} L_t, G_{s,u}(z)=∏_{s<t≤u} g_{L_t}(M_{t,u} z)^{J_t}, no factors for u=s. Its exact centered-box composition

  G_{s,u}(z)=g_{M_{s,u}}(z)^{J_{s+1}} ∏_{s+2≤t≤u} g_{M_{t-1,u}}(z)^{J_t−J_{t-1}}

by the actual odd-box identity. On coarse aliases z=(p+2πl)/M_{s,u}, the extra product has modulus ≤exp(|Im p|_1/4) by exactly Spin history(4), since sum of increments/M_{s,t-1}≤1/2 (ratio≥3). Baseline g_M^J carries alias decay for J=J_{s+1}; constants depend on current J and neighbor, fixed before L. For principal l=0 at real p in cube, extra factors bounded below uniformly: each W/M≤1/3, sinc lower and log bound ≥−C(W/M)^2 |p|²; sum geometric. Thus principal G positive lower depending on baseline J only.

Iteration of the exact D recurrence, composing line factors r_u(vz)r_v(z)=r_{uv}(z), gives noise terms at each earlier width W=M_{s,u}, u=s,...,T−1:

  R_noise,μ(p)= Σ_{u=s}^{T−1} [k_{u+1} W²]^-1 Σ_{l mod W}
                      |r_W|²((p+2πl)_μ/W) |G_{s,u}|²((p+2πl)/W).

At u=s width1 this is 1/k. The remaining term has width M=M_{s,T} and D_T target. Substituting its hard L2 alias sum, set k_r=(p+2πr)/(2M), r=l+Mη mod2M, η∈(Z/2)^4. True line factors r_M(2k)r_2(k)=r_{2M}(k) (ordinary line average, valid also total even width), and G_{s,T}(2k) is periodic in z=2k. Hence

  D_s(p)_μ =
   (2M)^-2 Σ_{r mod2M}
        |r_{2M}|²(k_r,μ)|G_{s,T}(2 k_r)|² /Δ_f(k_r)
      + R_noise,μ(p).

This is the actual accumulated gauge coefficient from the target fine first doubled step; it CANNOT be replaced by g_{2M}^{J} because the true first hard L2 has no centered box smoothing. All β-independent normalizations exactly match literal line and alias action normalization.

## 3. Principal pole removal and high-corner aliases: uniform before-L strip

Use exactly the original midpoint-free complex analytic conventions, with stars products at ±z. Separate sole principal r=0:
  Δ_s(p)=(2M)^2 Δ_f(p/(2M)),
  ell_μ(p)=|r_{2M}|²(p_μ/(2M)) |G_{s,T}(p/M)|²,
  h_s(p)=|G_{s,T}(p/M)|²,
  D_s=ell/Δ_s+R_s=β_s^diag/Δ_s,
  β_s,μ^diag=ell_μ+Δ_s R_s, where R_s=R_noise plus all nonzero r aliases.
(The symbol β_s^diag is original Gauge rows notation for a diagonal function, NOT actual bare coupling.)

For even total width 2M choose r_μ∈[-M,M−1], then its centered residue l_μ mod odd M lies in [−(M−1)/2,(M−1)/2]; every l has exactly16 representatives r. For nonzero r, same sine estimate as original Lemma3 applies on fixed small strip:
 |(2M)^2 Δ_f(k_r)|≥ c(1+|r|)^2,
 |r_{2M}(±k_r,μ)|≤C/(1+|r_μ|).
Indeed k_r half-angle real range≤π/2+small, sine lower by real argument, and imaginary displacement derivative bound C(1+|r|) controlled by the fixed strip; r≠0 at least π margin. Variable smoothing G(2k_r)=G((p+2πl)/M) by exact periodicity; its absolute complex product bound ≤C_J ∏(1+|l_ν|)^−2J. Therefore nonzero alias R sum bounded by ∑_{l}16 C_J∏(1+|lν|)^−2J uniformly all M, J fixed at current entrance. For the **extra high corners** r not equal centered l (some |r_ν|≥M/2), denominator ≥c M², hence their combined contribution O_J(M^−2); they may carry no box suppression when l=0, but still have this true high gap. No hidden assumption that all total 2M aliases are smoothed. At M=1 starting step, R contains only nonzero high aliases of actual D2, same finite bound. Noise sums at each W bounded by C_J from centered g_W and extra factors; Σ W^-2 geometric and k lower gives uniform bound. R_s analytic in strip with uniform bound before current L, all its nonprincipal denominators gapped.

Principal ell and h bounded above and strictly below on real cube, r_{2M} sinc bound for main alias (valid even width; modulus phase), G bound above. Δ_s real nonnegative and O(|p|²) uniformly; R_s nonnegative on real p. Thus β_s^diag≥ell and uniformly bounded. The true line identity for total width 2M is still

  Σ_μ |v(p)_μ|²/ell_μ(p) = Δ_s(p)/h_s(p).

Exactly because (2M) r_{2M}(k_μ) v(k)_μ=v(p)_μ. Hence the original cancellation formula (8),(9) holds literally:

  e_s=1/h_s−Σ_μ |v(p)_μ|² R_s,μ/(ell_μ β_s,μ^diag),
  Δ_s e_s=Σ_μ |v(p)_μ|²/β_s,μ^diag,

  P_s(p)_{μν}=δ_{μν} Δ_s/β_s,μ^diag
              −v_μ(p) v_ν(-p)/(β_s,μ^diag β_s,ν^diag e_s).

For real p≠0, e_s≥c by β bound and line identity; at zero same by continuity. Uniform complex lower bounds for ell,h,β^diag,e on a smaller strip follow Cauchy and compact real cube as original Lemma4 (constants depending current J only, choose strip after fixed J data before L). This proves analytic pole removal without comparing |z|² complex cones by absolute modulus, and |P_s(p)|≤C|p|². The value P_s(0)=0 also matches actual harmonic minimum. Complex conjugation replaced throughout by -argument analytic star; products not nonholomorphic absolute values.

## 4. Actual original soft predictor rows, differences and roots

At a current soft step L=L_{s+1}, J=J_{s+1}, use the same original Gauge rows Lemma1 formula with D_{s+1}, P_s=λ:

  A_l=L^-4 D_{s+1}(z_l) q(-z_l) λ
       +v(z_l) g_L(-z_l)^J \hat D(z_l) μ^T,
  μ^T= v(-p)^T E/[ (v(-p)^T E v) Σ ],
  E=D_s^-1, \hat D=(1/4)Σ_μ D_{s+1,μ},
  Σ=Σ_{l modL}|g_L|^{2J}(z_l)\hat D(z_l).

These solve EXACT true soft stationarity equations L⁴ P_{s+1}A_l=q(-z_l)λ and Σ q(z_l)A_l=I−λ/k, by gradient identity and quotient form, with the actual same L^4 normalization, no additional factor2 from doubled startup. Fine scalar coefficient β/z fitted separately; this is normalized shape. For p real≠0 convexity ensures genuine minimizer, not a guessed predictor. Rooted path correction below.

Using Δ_s= L² Δ_{s+1}(z_0) and the actual nonzero alias bound for total doubled width, for other current l≠0:

  L² Δ_{s+1}(z_l)=(2M)^2 Δ_f((p+2πl)/(2M)),
  ||D_{s+1}(z_l)||≤C L²/(1+|l|)^2.

Here D_{s+1} uses the actual later variable schedule smoothing baseline J_{s+2}≤J+1 and same fixed target hard step; all constants fixed before current L. Set σ=(Δ_s/L²)Σ. Its zero-alias contribution is analytic |g_L|^{2J}(z_0) avg β_{s+1}^diag(z_0) and bounded below at real p, others bounded by C∏(1+|lν|)^−2J using the above Δ/D bound. Then σ bounded analytic and uniformly positive on smaller complex strip, by real positivity and Cauchy. Exactly original formula (10) μ_ν=v_ν(-p)/(L² β_s,ν^diag e_s σ), so |μ|≤C L^-2 |p|. Original proof of A_l for l≠0 now gives

  ||A_l||≤(C/L)(1+|l|)^-1 ∏ν(1+|lν|)^−J,
  ||A_l(p)||≤(C/L)|p|^{J+1}   (l≠0),

because first term carries λ=O(p²), second μ=O(L^-2 |p|), and at least one b_L alias factor vanishes order J at p=0. For l=0 use the exact soft stationarity identity A_0=q(z_0)^−1(I−λ/k−Σ_{l≠0}q A_l), avoiding spurious complex pole at origin; q(z0) invertible uniformly O(L^-1). Gives analytic A0, L A0(0)=I and O(|p|) correction uniformly. At actual finite p=0 choose constant A=B/L, all other aliases zero, satisfies soft average and zero action, same analytic values. Coarse gradients residual gauge irrelevant to minimized form but predictor choice explicit.

Fourier kernel and derivative rows exactly original §4: phase e^{i z_l u}, analytic periodic sum over aliases (permutation under p+2π). Shift complex contour in p by fixed strip sign of u/L−v, each fine difference multiplies by v(z_l)_ν or v(-z_l)_ν≤C(1+|lν|)/L. Summability of previous bound for j≤J−1 as in original (one possible exponent −1 improved by (1+|l|)^−1; J≥6). Hence

  Σ_v exp(c|v−parent(u)|_1)||Δ^j A(u,v)|| ≤ C_J L^{−1−j},

and exact principal/alias zero readings, constants fixed before L (depending on current/neighbor J and original uniform k lower). Finite periodic rows are exact absolutely convergent periodizations and carry original signed boundary geometry as appropriate. All statements use true target D_T, not approximation D_W.

For the literal rooted average original (15) Q'=Q−dτ_root with true weighted rooted paths of length≤C0 L, the original correction (17) applies unchanged: q' dφ=d(φ restricted coarse), choose ψ=τ_root A, aliases m_l=g_L(z_l)^{2J+2}/Σ_l' g_L(z_l')^{2J+2}, and add v(z_l)m_l ψ. This is true minimizing gradient correction because Σm_l=1, with same curvature and soft value; path row bound |τ_root(z_l)|≤C0 L exp(C0 κ), then ψ bounded and m_l decays/vanishes; exactly same row estimates and alias zeros. It uses the original literal rooted path family, not arbitrary unitarily rotated minimizer. Original Gauge rows §6 separately notes the exact identification of its normalized noise/rooted predictor with any other manuscript numerical nonabelian row must be established; this extension supplies the same actual free linear row formulas/bounds for the TARGET initial kernel in that original stated quadratic scheme, not arbitrary nonlinear predictor identification.

## 5. Actual fit implication and remaining physical order

The target Schur principal is exactly a hard initial stage in the original diagonal covariance quotient recursion, which is why all subsequent mathematical free rows retain before-L bounds and variable-order alias zeros. This does not equate S to old Wilson, nor infer that the true nonlinear S_*(V) is the old Wilson bare action. Actual first scalar Maxwell fit uses its own coefficient as already proved. To complete the target outer history one must carry the actual nonlinear coarse stationary/regular/rare gauge action through the original nonabelian predictor and running/short-zero fit, and the actual occupied fermion block on V, with all true fine-side marked traces and same physical fitted A/P scalars. The above eliminates a free quadratic initialization obstruction in the precise original soft/rooted PDF row system under its own actual noise normalization, but not this interacting running source. No native replay or score.


**Independent B7 verdict, December 31:** NARROW ACCEPT §§1–5 conditional on literal original Gauge rows normalization. The L⁴ alias Lagrange constraint gives D_T=2^-4 sum q²/Δ, gradient deficit restored by exact qv=v; p=0 harmonic. Soft variable product line factors and noise widths are true; doubled high corners lack smoothing when l=0 but the denominator M² pays O(M^-2), and the principal ell/h actual even 2M line cancellation is exact. Complex analytic star ± and e strip via real positivity valid. A_l current nonzero alias bound L^-1 decay and zero order J+1, A0 exact stationarity; weighted rooted correction is the actual original family. At the top hard endpoint s=T, M=1 and G=1, with no extra J smoothing. No nonlinear predictor fit or outer running claimed.
