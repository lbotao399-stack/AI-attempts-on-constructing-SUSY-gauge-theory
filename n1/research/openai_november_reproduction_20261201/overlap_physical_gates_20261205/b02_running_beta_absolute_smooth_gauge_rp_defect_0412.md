# Native running-coupling plaquette concentration and absolute gauge RP defect for smooth contractible probes

This argument uses the full original AP adjoint Majorana massless overlap Pfaffian and Wilson action with native smooth cap. It gives an asymptotic absolute negative-reflection-form bound on a specified gauge-only seminorm; it does not give all-observable exact RP, a bound on the whole L² unit sphere, fermionic-source estimates, or renormalized continuum observables. It is consistent with the finite-lattice exact negativity.

## 1. Uniform trace-class-size partition lower bound

Let V be the lattice volume, L=4V positively oriented links, D=(I+X(X†X)^−1/2)/2 at donor mass M=1, and Q_U=Σ_p [1−Re tr_f U_p/2]. The smooth collar is per plaquette, bounded above and positive in a neighborhood of identity. Write Z_β=∫∏dU exp(−β Q_U) ∏_p w(U_p) Pf(CD_U) with fixed unitary C and native orientation. For admissible real U, mI+(1−m)D_U invertible at all 0<m≤1: each eigenvalue has Re D≥0 and the image is the standard overlap circle. Thus the real Pf is positive for m>0 by continuation from m=1 and nonnegative at m=0. Its upper bound is 1 from contraction D and determinant identity. The exact cap removes Wilson-sign singularities on support.

For β≥1 use all link exponential charts U_l=exp(i δ y_l·σ), y∈[-1,1]^(3L), δ=c β^−1/2, with small fixed c. Haar density ≥c₀δ³ per link, Wilson β Q_U≤C V, and collar product ≥exp(−CV) there. It remains to lower-bound ∫_cube Pf(CD(y))dy ≥exp(−CV). This uses the *physical* massless Pf itself, rather than adding a mass to pay for a gap.

For every radial direction y in the cube of sup norm 1, define f_y(z)=Pf(CD(z y)) with link exponent zδ. X(z) holomorphic for complex z when inverse gauge links analytically continued as inverse exponentials. Define X^sharp(z)=X(bar z)†, also holomorphic and agreeing with X† on the real line. Uniform row-sum Wilson hopping gives ||X(z)−X(0)||≤C δ |z| e^(Cδ|z|), independent of V. At M=1, free Q0=X(0)†X(0)≥I by the Fourier identity [Σ(1−cos p)−1]²+Σsin²p=1+2Σ_{i<j}(1−cos p_i)(1−cos p_j). Pick c small so Q(z)=X^sharp(z)X(z) stays uniformly accretive with Re Q≥I/2 on |z|≤4 and bounded norm. Use the analytic inverse square root on the right half-plane, e.g. via (2/π)∫₀∞(Q+s²I)^−1 ds (uniform resolvent bound). The matrix C D(z) remains skew by the identity theorem on real t, so its Pf is analytic and bounded in absolute value by M_f=exp(CV) on this disk. The real f_y(t) is nonnegative on [0,1].

At z=0, f_y(0)=P0≥exp(−CV). Proof: Fourier eigenvalue modulus of D is at least c min(1,dist(p_4,2πZ)). Around the only zero p=0 this follows from the sine symbol, and on the complement of a small ball from compactness and absence of other zeros. AP p_4=(2j+1)π/T has no zero; the average of −log min(1,dist(p_4,2πZ)) over this grid is bounded uniformly by a midpoint sum or factorial bound. This argument is uniform also for rectangular volumes.

For every y, take n=max(1,ceil(log(2M_f/P0)/log 3)). Divide [1/2,1] into n equal slots and retain each middle half, of length 1/(4n). In each take t_j with f_y(t_j)≤4n I_y, I_y=∫_{1/2}¹ f_y. For ordered nodes, |t_j−t_k|≥|j−k|/(4n). Lagrange coefficient sum at 0 ≤(4n)^(n−1)·2^(n−1)/(n−1)! ≤(16e)^n. The analytic interpolation remainder at z=0, computed on |ξ|=4, is ≤M_f∏|t_j|/(∏ min_|ξ|=4|ξ−t_j|)≤M_f 3^(−n)≤P0/2. Therefore I_y≥P0/[8n(16e)^n]≥exp(−CV), uniformly. In sup cube radial coordinates Lebesgue law is the cone surface law times d t^(d−1)dt with d=3L; restricting to 1/2≤t≤1 costs at most exp(CV) in this bound. Combining all chart factors gives

Z_β≥exp(−CV) β^(−3L/2).

No Remez constant lost O(V²), no bad sector discarded from the upper comparison, and no Pfaffian lower bound at each chart point used.

## 2. Running β concentration in the actual Gibbs law

In the *unrestricted* native law, Pf≤1 and w≤C, hence
Pr_β[Q_U/V≥s] ≤ min(1,exp[V(C+6 log β−βs)]).
Integration yields E_β[Q_U/V]≤C(1+log β)/β. Gauge translation invariance (the AP seam is a bookkeeping choice related by fermion sign redefinition under translation) gives E_β Q_p≤E_β Q_U/V for each oriented plaquette p, since each orientation type has V translates. For β_N=4 log N this is O(log log N/log N). No claim of global sup-plaquette concentration follows.

## 3. Absolute reflection defect on gauge-only smooth functionals

Let F be a complex gauge-invariant Lipschitz positive-half function of links on a contractible cubical subcomplex, with no periodic wrapping; choose linkwise Lipschitz constants L_l relative to fundamental operator norm. Fix a spanning tree, and for each non-tree edge choose a based filling of its fundamental loop by A_l plaquettes inside the subcomplex, counting repetitions. Gauge-transform the tree to identity. Each remaining link is a product of A_l conjugated plaquettes or their inverses. Therefore pointwise |F(U)−F(1)|≤Σ_l L_l Σ_{p in filling_l}||I−U_p||, and by Minkowski,
Var_β(F) ≤ E|F−F(1)|² ≤ 2 [Σ_l L_l A_l]^2 max_p E Q_p.

For the original reflection Θ, full measure invariance and Cauchy–Schwarz give
E_β[(ΘF)F] ≥ |E_β F|²−Var_β(F) ≥ −C [Σ_l L_l A_l]^2 (1+log β)/β.
Here Θ incorporates complex conjugation, and the LHS is real by reflection invariance. Thus negative parts vanish for uniformly bounded contractible probe seminorm Σ L_l A_l, or for growth o(√(β/log β)); at β_N the answer is O(log log N/log N) times seminorm squared. For finite combinations this gives the same bound with weighted ℓ¹ coefficient bound Σ |a_i| Σ_l L_{il} A_{il}. Since F may be rescaled by its own small variance this does not control the whole centered-L² unit sphere, toron or winding probes, arbitrary expanding markings, or renormalized fields. No B02 promotion by this argument alone.

## Companion: finite-volume normalized seam rate
For identical irreducible boundary B in the two-history physical counterexample, write V_x=s_x I+i v_x·σ. The exact Wilson seam deficit E_B=½ Σ_edges[(s_x−s_y)²+|v_x−Ad(B_xy)v_y|²], so E_B≥(λ_B/2)Σ|v_x|² where λ_B>0 is the adjoint covariant graph Laplacian's first eigenvalue. At fixed volume the ±I minima are nondegenerate, center changes do not affect the Pf, and Laplace comparison gives E_βΣ|v_x|²≤C_B/β with exp-small complement. With central trace collar, common v→−v on each cut leaves the exact seam law invariant and cancels linear Pf terms in local chart coordinates, so each normalized seam Pf entry differs from its identity-seam value by O_B(1/β), rather than just o(1). The constants include the inverse covariant Hessian and four entrywise Pf Hessians. This can quantify the finite-volume negative minor but does not bound its original normalized magnitude along β_N.
