# Robust native odd-screw stars: mass-stable Pf sign and quantitative log derivative

Original β8,N6 odd screw δ=(1,0,0) robust-star product tubes around two hashed archive fields, as in e07_W_robust_stars. This is pointwise/genuine Haar tube support, not an ambient phase result. Pf orientation original AP/P, unchanged from large positive mass. Let γ=3721/15125000 be the strict W floor, m_b=−1/5184 and h=1/40000. Then m∈[m_b−h,m_b+h] implies original Re D(m)>α*=γ+m_b−h=137779/4900500000≈2.812e−5. D invertible throughout the mass chart and the unnormalized Pf is positive on the entire tubes independently of any numerical factor.

On that positive chart, derivative combines original normalized Majorana matrix C D(m):
   ∂m log Pf = ½ Re Tr D(m)^−1.
For H=Herm D>α(m)I, α(m)=γ+m, Herm D^-1 = D^-† H D^-1 positive, and ||D^-1||≤1/α(m), giving
   0 ≤ ∂m log Pf ≤ 7776/(γ+m),    Lipschitz constant 38106288000000/137779.
Also Re Tr D^-1 ≥ α(m) Tr(D^-†D^-1) ≥ α(m)·15552/[(4+m)²+4] by singular value Cauchy and original exact Frobenius at N6 (distinct local hops). Thus monotone positive derivative is a genuine finite field property here. For m1≤m2 within chart,
   1 ≤ Pf(m2)/Pf(m1) ≤ [(γ+m2)/(γ+m1)]^7776,
exact rational base when masses rational. This bound is wide across the full ±h interval (base between 2 and 3 raised to 7776); for a move of 1e−9 the uniform log bound <1/3. Certificate controls limited-mass sensitivity without a zero crossing, not a stable numerical weight between widely spaced masses.

## Why ambient signed remainder still needs a separate proof

Robust tubes are disjoint as canonical projective product sets and Haar union >10^-29524, since original uniform Haar >10^-31104 and larger branch ratio >10^1580. Across entire chart their unnormalized positive signed contribution Z_T is >10^-29524 exp(−124416) α*^7776 (overall Wilson S≤2·7776 and all Pf singular values from accretivity). The displayed lower certificate has magnitude below 10^-102000; it says nothing about actual mass concentration. A coarse ambient upper from e07_native_axial_Z_bound remains available at these nonpositive masses and for this screw: wrapped axial integration of temporal holonomy H(x) along a spatial spanning tree holds conditional on fixed side fields also with x→x+δ in the neighboring t=0 side link. No other retained factor involves those H; then unwrapped axial elimination unchanged. Original |Pf| Frobenius cap no larger than m=0, so raw Z_abs<10^-670 as before. This upper vs displayed tube lower cannot yield any useful normalized sign fraction. It is not a claim the true tube weight has the lower certificate magnitude.

More informative necessary data for ambient control: any negative orientation off tubes must satisfy λ_min(W)≤−m (else mass homotopy remains accretive), so across interval it lies in λ_min(W)≤−(m_b−h)≈0.0002179 with the actual odd temporal glue. Existing narrow-mass estimates at |m|≤1/41472 do not cover this larger threshold or automatically this glue. Need both the raw weighted negative support Z_- and, for a mark O, ∫_{T^c} exp(-8S)·|Pf O| on the relevant negative/omitted support, with same-law normalization, not just structural positive-measure support. Identity Z_s=Z_T+Z_{+,T^c}−Z_{-,T^c} permits a large cancelling remainder despite local smoothness. No calibrated ambient signed remainder, physical BB, ABS sign, numerical factor, sampling/GPU/git.

