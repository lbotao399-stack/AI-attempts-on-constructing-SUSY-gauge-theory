# Direct original regulated chiral Z_v contact: both link endpoints, zero fermion row

This is a new exact raw microscopic contact and engineering benchmark for the first differential scale ζ. It is NOT the actual normalized continuum ζ_l/g_l yet. Primary pins: original finite contact (2)–(3) blob 73708757cad3fc2c050edf3ba5194a867465bc37; actual corrected shift and original velocities blob eac67e380862a511e810d2f1a3d88c773aae6ff4 §2; actual local action Tangents blob 2dfe822889409ae03dc63ed93490e6716a3cf8c2 (2); First 7e2782608c928f42c08c2967ecef9a8501b63f94; continuum Symmetry 3d37f7dc1b91786a7556e9a66f32785911267f97.

## Exact finite lattice polynomial

Use same Euclidean gamma matrices C=diag(−J,J), gamma spatial offdiagonal (−i sigma,i sigma), gamma4 offdiagonal identity, J12=1 as prior ordinary physical benchmark. Fix commuting test ξ=e1 constant on the two sites of each measured bond, the reflected q chiral component. Define χ_mu=ξ^T C gamma_mu λ and for polarized complex direction v let χ_v=Σ v_mu χ_mu. For n=(−i,−1,0,0), m=(0,0,i,−1), exact χ_n=2λ_3, χ_m=2λ_4 in one-based spinor numbering. All χ_v are opposite chiral.

For each oriented positive link from x to x+mu write χ_{v,e}=Ad(U_e) χ_v(x+mu), and similarly χ_{mu,e}. The raw gauge invariant lattice source with one forward derivative is
  Z_v^raw(x)=Σ_mu v_mu χ_v^b(x)(χ_{v,e}^b−χ_v^b(x)).
Actual engineering normalization is a^-4 times this dimensionless lattice polynomial. The subtraction vanishes identically by odd square but is retained to identify the derivative. This is a concrete original microscopic covariant derivative source, not a bare replacement of the restored physical column.

The fermion part of original gQ_ξ in Finite (2) annihilates each χ_v EXACTLY: γ(F) preserves chirality and ξ is in the opposite block, verified per oriented plane by the exact Clifford checker. Only the even gauge derivative of the link in χ_{v,e} survives. Original gauge velocity is ordered BEFORE the differentiated polynomial; both endpoints have coefficient g²/2. Express incoming endpoint in the x frame using the original adjoint transport. With f_{abc}=ε_{abc}, (ad T_a)^{bc}=f_{acb}=−ε_{abc}, hence at every finite cutoff and gauge configuration
 
  gQ_ξ Z_v^raw(x)
   = −(g²/2) Σ_{mu,a,b,c} v_mu ε_{abc}
         (χ_mu^a(x)+χ_{mu,e}^a) χ_v^b(x) χ_{v,e}^c.
 
No extra alternating sign from swapping the original odd velocity after this ordering, no Pfaffian division, and no single-endpoint approximation. For arbitrary generalized complex v in span(n,m), coalescing all transported letters in the leading smooth engineering Taylor term gives −g² X_v^raw, X_v^raw=ε_{abc}χ_v^aχ_v^bχ_v^c. Exact exterior checker verifies *all eight polarized spin/color monomials*, no fitted sign. The raw point-separated differences retain their full gauge dependence at cutoff and have not been discarded from an interacting measure.

Actual Shift uses the multiplier Z_N/(h_N t_N) on gQ_ξ. Tangents (2) has d_N=g sqrt(a) Z_N/(h_N t_N). Thus in canonical engineering variables χ_phys=a^-3/2 χ, Z_phys=a^-4 Zraw and X_phys=a^-9/2 Xraw, the leading smooth contact of this raw normalized Ward is −d_N g X_phys (two endpoints and canonical spin frame above). This is the independently signed original normalization, not a choice of coefficient to reproduce δ Z_v=−X_v. Other fixed spin normalization of c_i in actual I_l changes the ratio explicitly.

## Specific remaining actual source gate

The reduced original Z_v and X_v are each unique through their weight/spin/charge, First (7). If the original restored local coefficient of this raw row on level l is actually ρ_Z(l,N) times the normalized Z_v line and the restored cubic contact on the same histories is ρ_X(l,N) X_v, then **exact action of the source difference along that unique line** is proportional to ζ_l itself; ordinary source convergence would suffice for its multiplicative comparison, not a generic O(free-error/g) estimate. On the actual same-history normalized current contact one would need
  ρ_Z(l,N) ζ_l = −d_N g_N ρ_X(l,N) + o(g_l)
in the matching spin/phase units. Algebraic uniqueness has not established this equality: the raw->restored source, shifted cutoff/profile, local breaking/contact counterterms and covariant transporter derivative must all be kept. In particular #1556's finite local incident terms can contribute to this same single X_v direction and cannot be discarded by rank. For a fixed deep core interval with g_N/g_l→1, verified relative bounds and ρ_X/ρ_Z→its exact nonzero normalization would determine the ζ_l/g_l limit. Generic Short L^-K/20 or y^-1/60 errors are not small relative to g; parity of the pure-spin receiver supplies a possible one-hit improvement but actual restored source still required. The exact microscopic contact is now known without a continuum Feynman graph or high qP solve.

Exact checker b2ebd6c7be4408faea3676ab2cd9aaba1fe43ffe5f0ab596e67b56aaffe377ca, output 07c34cf894580580222550237744259f6453081358ec94de1716b13c2710b5f7, EXIT0. No actual physical ζ/g, raw Q2, xi or score claim.
