# Native left portal supplier, full Haar and arbitrary two-argument directions

Integrate the original unrestricted odd x=(6,3,4,2) and all four of its actual adjacent C1 even spins. The genuine external inputs are p=(5,3,4,3) (original p1 separator) and q=(7,3,4,1) (free left exterior). Four direct links from x go to fixed +e0 and produce the native exponential exp(4kx0). All incidences of this cluster are +1 and unmarked. Two even backgrounds are 7e0, one is 6e0+p (true left portal y=(5,3,4,2)), one is 6e0+q. These facts are checked from native incidence and exact sound factor ownership. The cluster has no source mark; source-dependent exterior terms do not disappear.

For (G_p=||6e0+p+x||²), (G_q) analogously and (G_7=50+14x_0), the exact raw partition is
    L0(p,q;k)=∫ exp(4kx0) F(k²G7)^2 F(k²Gp)F(k²Gq) dHaar(x).
Emit the four-slot native jet (L0,Lk,0,0), no arbitrary common scaling. In Lk keep all five product-rule terms, in particular the two-argument positive replacement for the literal p portal's own K. In a genuine surrounding product E this contributes Lk Es to M as well as the ordinary L0 Eks term. Any boundary or exterior provider must retain p and q jointly, and must use the actual 168 law with right/left supports, not a product of normalized independent messages.

## Exact finite angular evaluation and physical guard

Write x as real coordinate u and radius sqrt(1−u²) times a uniform vector ω∈S². For a=2 Im(p), b=2 Im(q), the two variable arguments have affine radial bases (38+12 p_0+2(6+p_0)u), etc., plus their actual projections of ω times sqrt(1−u²). Use the full degree-24 F polynomial; its angular coefficient of degree m is the exact binomial shift, and its k coefficient weights original F-series degree j by 2j. Do not approximate angular dependence by a dot-product-independent monopole.

The exact angular contraction of (a·ω)^m (b·ω)^n is zero at odd m+n. For even sum it is the sum over c with c≤min(m,n), m−c,n−c even:
    binom(m,c) binom(n,c) c! (m-c-1)!! (n-c-1)!!
      (a·b)^c (||a||²)^((m-c)/2) (||b||²)^((n-c)/2) / (m+n+1)!!.
This counts actual cross pairings in the uniform spherical moment; the c=0 empty double factorial is 1. The radial factor (1−u²)^((m+n)/2) absorbs both angular lengths. The resulting combined radial degree is <=144 including the original degree48 exponential, both degree24 F7s and both two-argument even polynomials. Native verified 145 and 151 Gauss-Chebyshev second-kind rules therefore integrate the finite polynomial exactly; directed interval evaluations at their enclosed nodes/weights overlap all six reported raw endpoints for every fixture.

For full F at argument≤64, the uniform finite tail and k-tail are <2.1e-22 and <1.1e-20, respectively, direct from the first missing positive term with ratio bound. Account separately for the alternating exponential value/weighted-thermal tail through degree48 at argument ≤4. Use F≥1, e^-4≥1/55 and each log-F thermal score <=8 to enclose the total Z and K errors relative to true Z with positive denominators. check.py pays exact coarse relative bounds including the isolated portal K, not just overlap of truncated quadratures.

## Real noncentral controls

At p=(9/41,0,0,40/41), q=(3/5,0,4/5,0), the actual unscaled Z≈95,465,445.570394 and B≈27.59430204425. Its native p-portal contribution alone has K≈541,059,464.417887. A second noncollinear actual p=(105/233,0,0,208/233) and q=(9/41,0,40/41,0) also reproduces both orders. Keep both original radials the same as the first, but align q=(3/5,0,0,4/5) with p instead of orthogonal: true Z_aligned/Z_orthogonal is [1.001111338680,1.001111338681]. Thus orientation dependence survives genuine full Haar integration of x and its four even neighbors; scalar independent radial messages are not exact.

Replay from the restored original C16 replay tree:
    bash ifleft-left-portal-supplier/run.sh
    python3 ifleft-left-portal-supplier/check.py 9/41 0 0 40/41 3/5 0 4/5 0
The second command validates exact unit rational inputs and calls both order solvers. Remaining joint exterior integrals and island sign are not established. No Git, sampling or GPU.
