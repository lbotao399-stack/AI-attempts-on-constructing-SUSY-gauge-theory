# Original actual hGeom fixed dimension constants (no new geometric assumption)

The new source-only actualOriginalGeomFiniteSU2432 eliminates hGeom as an independent input given literal retained-cell geometry/widths and explicit constants, through actual bin, physical midpoint/vertex lift, finite ratio correction and dimension induction. No native replay yet. Constants can be chosen in advance independently of C0:

Let a0=ε_net=1/C0. Put normalized K_0=0. For k=0,1,2,3 recursively set
  r_k=max(1,K_k+2),
  A_k=max(r_k+K_k,2),
  C_k=ceil(1024 A_k κ)+1,
  M_k=6(C_k+1)^2+1,
  δ_k=(16M_k)^−1,
  K_{k+1}=max(K_k,r_k+360 δ_k^−4 A_k).
Set r_4=max(1,K_4+2). R(k)=r_k/C0, Kbefore(k)=K_k/C0. All normalized constants depend only original fixed aspect κ and dimension. Extra margin if strict firstFit needed can replace +2 by +3. Exact native conservative coefficient 360 follows finite coordinate Lipschitz 90 δ_k^−4 and 4 from coordinate extension/project/inverse. Original mathematical 32 is smaller, not substituted. Grid J_k=C_k M_k. For actual widths between C0 and 4κ C0 and A_k/C0 Lipschitz, same bin diameter ≤(A_k/C0)*4*(4κ C0)/J_k=16κ A_k/J_k≤1/(64 M_k). Cardinal≤6(J_k+1)^2<(M_k+1)^3 by fixed M_k condition. Thus finite missed quaternion supplies pole, and exact actual cell fit ≤ R(k)+360 δ_k^−4 A_k/C0 ≤Kbefore(k+1). Original ordered frame net adds 2/C0 ≤ R(k)−Kbefore(k). Rank0 keep own prior fit; no empty cone. At each actual prior k<rank(C)≤4 these constants match native supplier premises. Current cell never presumed fit.

Original eventual cutoff η>0 can be achieved by choosing C0≥4 max_{k≤4} r_k/η, so every actual nondegenerate plaquette cap≤η from original whole-cell proof. Native canonical lower width source still needs original endpoint ancestry proof registered; prior exact periodic geometry math established this as original selected radius separation (not arbitrary P). Native trusted replay and quantitative physical hIso/Step05 remain separate.