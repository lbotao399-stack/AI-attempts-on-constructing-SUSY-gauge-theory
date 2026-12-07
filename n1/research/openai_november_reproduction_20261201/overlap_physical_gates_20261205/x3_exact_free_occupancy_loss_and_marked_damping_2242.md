# X3: free AP obstruction to unmarked higher-mass occupancy, and exact marked damping

Keep the native lattice and AP spin boundary. At the deterministic true free field U=I, the overlap singular symbol has σ(p) comparable to |p| near its unique physical zero and bounded below away from that region. The free AP momentum grid has min |p|~1/N (time shift by π/N), standard spin/color multiplicities, and exactly O(1) momenta with σ≤4/N. This is a fixed genuine history, not an assertion about its ambient Haar probability. Its original massless Pfaffian p0 is positive.

Set k=N, v=N^-1/2, u=N^-1, t=(u/v)^2=1/N, R_v=v/sqrt(log N). The shell with momenta of size R_v contains Θ(V R_v^4)=Θ(N²/log² N) physical quartet factors: its radii on the N grid diverge, and elementary lattice-ball counting suffices. On it σ~R_v and x=v²(1−σ²)/σ²~log N. For y∈[x/2,x], the product F_N(y) below is at least exp(−H_N/y)≥c>0. Integration of d log h_N=F_N(y)dlog y gives h_N(x)−1≥c′>0 on the shell. Therefore on this free history
    G_N(v)/p0 ≥ exp(c N²/log² N).
More importantly the bound from unmarked number occupancy at the higher mass, with weight t per occupied mode, is exactly
    E[t^L; L>0 | U=I] / P(L=0 | U=I)
      = product_j [1+t(h_N(x_j)−1)] −1
      ≥ exp(c N/log² N)−1.
(The exact zero cohort is absent free.) In contrast the actual free G_N(u)/p0−1 tends to zero. Indeed the finitely many σ≤4/N have x=u²(1−σ²)/σ² bounded by a fixed constant owing to the AP gap; h_N(x)→1 uniformly on such a fixed upper interval, directly from the positive integral or from the high-x-asymptotic profile. For all other σ the exact hard factor is 1+O(N^-12) on the entire field. Thus a high-mass pressure bridge using only total occupied number and damping every occupation by t cannot even recover free behavior. This is a concrete pointwise loss in that bounding method, not a proof that the ambient interacting pressure is large.

## Exact nonlinear marked damping

Write I_k(x)=log h_k(x), F_k(x)=x I_k'(x)=product_{j=1}^k jx/(1+jx). For 0<t≤1 and 0<z≤x, F_k(tz)/F_k(z)=product_j t(1+jz)/(1+jtz) is increasing in z. Integrating I_k(tx)=∫_0^x F_k(tz) dz/z gives I_k(tx)/I_k(x)≤F_k(tx)/F_k(x), and convexity of exp−1 at zero gives
    [h_k(tx)−1]/[h_k(x)−1] ≤ min(t, F_k(tx)/F_k(x)).
The t bound here is the original convex h damping. For the free v-annulus x~log N, F_N(x)≥c: use Σ log(1+1/(jx))≤H_N/x=O(1). While tx~log N/N, the j≥N/2 factors each satisfy log(1+1/(jtx))≥c/log N, giving F_N(tx)≤exp(−cN/log N). Thus the nonlinear marked attenuation cures the annulus error that the unmarked generating function produces. More generally the exact marked expectation in the two-mass analysis can use min(t,F(tx)/F(x)) separately per occupied positive quartet, with exact zero slots still supplying t^(q/4). Any ambient argument needs the spectrum of occupied modes or a usable aggregate bound on these marked factors relative to the actual empty probability. No such native law estimate is made here, and there is no score increase.
