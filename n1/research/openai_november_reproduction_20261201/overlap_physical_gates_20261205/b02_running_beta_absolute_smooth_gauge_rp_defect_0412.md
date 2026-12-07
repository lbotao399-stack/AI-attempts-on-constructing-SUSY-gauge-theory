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


## 4. Sharp O(1/β) local deficit at the prescribed running coupling

An exact maximal-tree gauge fixing makes the entropy exponent in section 2 nearly cancel. A rooted spanning tree uses all nonwrapping direction-1 links, and joins their bases at x₁=0 by any spanning tree of that 3D sublattice. Gauge-transform its V−1 links to identity; by sequential leaf or root gauge changes and Haar invariance the remaining M=L−(V−1)=3V+1 non-tree links have independent Haar measures in the integral of any gauge-invariant weight. Original smooth collar and full Pf are gauge invariant, so the section 1 radial lower argument now runs only over these M link variables, all tree links already identity. Perturbation and free inverse square-root constants remain unchanged, yielding
Z_β≥exp(−CV) β^(−3M/2).

For upper bound on Z_β/2, retain only the K=3(N₁−1)V/N₁ plaquettes in the 1j planes, j=2,3,4, with x₁=0,...,N₁−2. They have literal holonomy U_j(x+e₁)U_j(x)⁻¹ after tree gauge (up to conjugation or inverse, irrelevant to Wilson deficit). U_j(x) at x₁=0 serve as chain bases; some already fixed by remaining tree, the others independent. For x₁≥1 all transverse links are non-tree. Sequential change from U_j(x+e₁) to the relative plaquette variable preserves Haar separately at every step; these K variables are thus independent Haar, even for wrapping transverse links. Drop the other nonnegative Wilson deficits only for this upper bound, and bound the native Pf by 1 and w by its sup. The SU(2) one-plaquette Wilson integral is ≤C β^−3/2 (class angle θ∈[0,π], Haar weight proportional to sin²θ and 1−cosθ≥2θ²/π²). Therefore
Z_β/2≤exp(CV) β^(−3K/2).

For the unchanged actual normalized measure, exponential Markov now gives
Pr_β[Q_U/V≥s]≤min(1,exp[V(C+(9/(2N₁)+3/(2V)) log β−βs/2)]).
Thus E_β Q_p ≤ E_β(Q_U/V) ≤ [C+O(log β/N₁)]/β; for isotropic N, β_N=4 log N, the bound is O(1/log N). Substituting this into section 3 improves the negative part bound to C (Σ_l L_l A_l)^2/log N. Contractible Lipschitz probe growth o(√log N) is admitted in this norm. No change to the restrictions in section 3. The loss at scale N₁ comes solely from axial base variables excluded in the upper comparison, not from the Pf.

## 5. Quadratic flatness and a stronger bound for averaged smooth probes

Let F be C² and gauge invariant on a fixed finite contractible patch with a fixed filling of each non-tree link by plaquettes in the patch. After tree gauge fixing, first derivatives at the identity are linear functionals of each Lie algebra link direction. Each vanishes by invariance under simultaneous conjugation: the adjoint of SU(2) contains no invariant linear functional. Use shortest logarithms for the transformed non-tree links and the path scaling all these logarithms from 0 to 1. Its second derivative is bounded by a patch constant times the sum of squared logarithm norms. Each squared norm in turn is bounded by a constant times the sum of Q_p over the corresponding filling, using the group triangle inequality and Cauchy–Schwarz. Thus |F(U)−F(1)| ≤ C_F Σ_patch Q_p pointwise, with multiplicities absorbed in C_F.

Average F over any set of at least cV distinct translations of this patch lying entirely within positive time, with equal weights. Each plaquette occurs in a bounded number of translated patches. The resulting F̄ differs from F(1) by at most C_F Q_U/V pointwise. Integrating the axial-tree Gibbs tail in §4 with the second-moment weight gives E (Q_U/V)² ≤ C/β² at the original β_N. Consequently the original normalized reflection form has the lower bound

E[(ΘF̄) F̄] ≥ |E F̄|² − C_F/β².

This is an absolute bound for averages of fixed-lattice-scale gauge probes. It does not control the test after multiplying by a growing field-renormalization or inverse-standard-deviation factor, nor does it cover positive-time fermion insertions.
