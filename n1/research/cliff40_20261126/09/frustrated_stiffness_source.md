# Actual fully frustrated fixed-V local orientational stiffness and physical score covariance

Independent Astra draft for #143 / PR #208. Same original October archive `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464` `YM/RG/{Block,Patch}.lean`, `YM/Branch/{Transport,Predict,Covariant}.lean`, actual W5 bare mass window at `a901387556ac578738baa8c5e0c5360bcc865656`. Uses exact positive primitive law, fixed-V same-normalizer estimate `gauge_fixed_rough_boundary.md` and actual quantitative local pure-gauge comparison `dense_rough_marginal.md`; earlier frustrated central V energy/deficit theorem `frustrated_central_fixed_V.md` §§1–4.1. No regulator, tag, source projection or pin modification.

**Scope.** We derive explicit local orientation stiffness of the actual predicted link values, not just the average energy of lex spin comparators. Its positive quadratic form is measurable and gauge covariant, with an invariant scalar form, and controls deterministic path variation. At fixed sufficiently small positive p and late β, it implies actual normalized orientation covariance and physical gauge-score covariance over finite lengths of order p^(-1/2), independent of volume. This is NOT a fixed-p infinite-distance phase result. A scalar gauge Hessian of log Z(V) is not the normalized source logarithm (it cancels from its scalar body); a physical canonical source lift requires the separate construction below and explicit nonvanishing coefficient input. No conclusion that #143 or C15 is solved.

## 1. Actual target-relative orientation observable

Take the same even coarse period n, admissibly injective patch boxes, and central target
    V_(x,1)=I, V_(x,2)=(-I)^x1, V_(x,3)=V_(x,4)=I.
Write h(x)=(-1)^(x1+x2), ε_(x,1)=−h(x), ε_(x,2)=h(x). For each positive oriented coarse bond in directions 1,2 define actual target-relative unit quaternion
    A_b=P_b(U,s) V_b^-1,   r_b=Re A_b,   Φ_b=√2 ε_b Im A_b.
These are evaluated at the actual predictors of the original tagged law; they are not the comparator spins or a projection of U onto a new field. They obey ||Φ_b||²=2(1−r_b²), ||Φ_b||≤√2.

Under root-fixed H, P_b and thus A_b are unchanged. Under any simultaneous full gauge transformation of U,V, A_b conjugates at the starting root of b. For the displayed fixed central V, its stabilizer consists of common SU2 conjugations, so every Φ_b rotates by one common SO(3) rotation. All scalar norms and dot products below are invariant under this stabilizer. They can be written as jointly fine/coarse gauge-invariant scalars by transporting the adjoint vectors to a common root using the target V: the displayed V has central faces, hence its adjoint target connection is flat (indeed adjoint identity here), and comparison is independent of chosen target route between the two roots. This distinction matters: individual components of Φ are H-invariant but not full scalar gauge invariants.

For a (1,2) elementary face F based at x, define the real nonnegative local stiffness
    Q_F = ∑_(b in F) (r_b−1/√2)^2
          +∑_(unordered b≠b' in F) ||Φ_b−Φ_b'||²
          +∑_(b in F) (||Φ_b||²−1)^2.                      (1)
Here b enumerates its four distinct positive underlying coarse bonds, irrespective of cycle orientation. Q_F reads only the four actual P_b, hence their complete original local patches/tags. It is a genuine scalar gauge invariant as described above. At the exact pure gauge trivial-holonomy frustrated flat trial of the previous packet, r_b=1/√2, Φ_b=q and Q_F=0.

## 2. From the exact frustrated SOS to actual bond stiffness

For each F use the actual lex pure-gauge comparator on its complete fine box K_F of radius R_g=(J+4)L, as in the prior central packet §4.1. Let E_F be its sum of fine Wilson prices, P°_b its exact comparator root transport, and d_F=2√2−S_F° the signed comparator score deficit (nonnegative). Along the oriented face cycle absorb first three target signs into comparator unit root spins v0,v1,v2,v3; the last edge sign is negative. By the exact SOS identity already compiled in `CentralFrustration.lean`,
    r1=v0+v2−√2 v1, r3=v2−v0−√2 v3,
    R_s²=||r1||²+||r3||²=2√2 d_F.                        (2)
Common right multiplication of all four spins leaves root transport links unchanged, so right normalize v0=1 and write z=v2 (unit quaternion). Then ||v1−(1+z)/√2||≤R_s/√2 and ||v3−(z−1)/√2||≤R_s/√2. The four signed oriented comparator links are
    v0 v1^-1, v1 v2^-1, v2 v3^-1, −v3 v0^-1.
The first two lie within R_s/√2 of (1+conj z)/√2 by conjugation and right multiplication, and the last two within R_s/√2 of (1−z)/√2 by left multiplication and sign. The candidate imaginary parts are IDENTICAL, equal to −Im z/√2. Further
    | ||1+z||−√2 |≤||r1||≤R_s,
    |Re z| = | ||1+z||²−2 |/2 ≤2 R_s
using ||1+z||≤2 and √2<2. Thus all comparator real parts differ from 1/√2 by at most 3R_s.

The same parity correction in §1 makes the four positively indexed Φ_b° approximate a common orientation. In fact if t_b=+1 for the first two positive cycle links and −1 for the last two reversed links, then ε_b t_b=−h(x) for all four. Hence
    ||Φ_b°−h(x) Im z||≤R_s,   ||Φ_b°−Φ_b'°||≤2R_s.        (3)
No choice of a global orientation q is imposed. Different F may use different z; only actual shared bonds will couple these estimates.

By the original quantitative branch comparison, for a_F=6R_g√(2E_F)≤a_* one has chord(P_b,P°_b)≤2C a_F. For a_F>a_* use the compact diameter 2 and E_F>A_0=a_*²/(72R_g²). Consequently uniformly for every actual seed and compact U,
    chord(A_b,A_b°)≤J_P√E_F,
    J_P=max(12√2 R_g C, 2/√A_0).                       (4)
Real and imaginary components are 1-Lipschitz in actual unit quaternion chord. Combining (2)–(4), each actual r_b and unordered pair satisfy
    (r_b−1/√2)^2 ≤18R_s²+2 J_P² E_F,
    ||Φ_b−Φ_b'||² ≤8R_s²+16 J_P² E_F.
Since ||Φ_b||²−1=1−2r_b², one has | ||Φ_b||²−1|≤4|r_b−1/√2|. Count four real and amplitude terms and six pairs:
    Q_F ≤1272 R_s²+232 J_P² E_F
        =2544√2 d_F+232 J_P² E_F.                       (5)
This is an actual deterministic coercive estimate of orientation mismatch, amplitude and angle in terms of the exact local comparator SOS and Wilson energy. It uses near-flat branch control only where paid and is valid at arbitrary p, β or on the non-smooth fallback branches.

## 3. Energy coercivity, density tails, and deterministic path cost

Let W be total fine Wilson price and T_34 the sum of actual direction 3/4 noise prices. Let M=(2R_g+1)^4, so Σ_F E_F≤M W. Earlier §4.1 equation (4) gives, with A the explicit comparator-error constant there and H_flat=pN(2−√2),
    H_V ≥ H_flat −A²p²N/2 + W/2 +(p/2)Σ_F d_F +p T_34.
Set C_d=2544√2, C_E=232J_P² and C_Q(p)=C_d+C_E M p. In view of (5),
    Q:=Σ_F Q_F ≤ C_d Σ_F d_F+C_E M W.
As W,p,d_F≥0,
    H_V ≥ H_flat −A²p²N/2 + [p/(2 C_Q(p))] Q+p T_34.    (6)
A stronger split retains half W/2 and half p/2 Σd if desired by halving the Q coefficient. Thus this is a real local stiffness energy form, but with an extensive comparison shift O(p²N) because the exact unrestricted ground state is unknown. It is not a Peierls surface-energy lower bound relative to the exact free energy.

At the actual fixed V, the previous normalized concentration estimate with fixed e=p² implies outside probability
    t=exp(−βp²N/4)
that H≤H_flat+p²N, provided βp²/4≥2C_1+log(1/b(p²)). Therefore on its complement,
    Q/N≤C_Q(p)(A²+2)p.                                  (7)
Every Q_F is bounded independently of p,β: each real square ≤4, pair square ≤8, amplitude square ≤1 gives Q_F≤68≤80. Consequently
    Eν Q/N ≤ q_p := C_Q(p)(A²+2)p+80t.                  (8)
This is an actual fixed-V normalized estimate; no marginal rare-output probability or denominator replacement. For fixed L,J and 0<p≤1, late β can ensure t≤p (uniform N≥1 by requiring exp(−βp²/4)≤p). Then q_p≤C_* p with explicit C_*=(C_d+C_E M)(A²+2)+80. Constants may be huge; this is a small fixed p regime, not an assertion the original calendar chooses it.

For any sequence of positive direction1/2 bonds b0,...,bk with consecutive bonds in a common (1,2) face, Cauchy gives deterministic local path stiffness
    ||Φ_b0−Φ_bk||² ≤ k Σ_j ||Φ_bj−Φ_b(j+1)||².
Each step's squared difference is an actual Q_F term. For a family of such paths that do not reuse the same unordered face pair term, a difference ≥Δ on K pairs of endpoints forces Q≥K Δ²/k (paths of length≤k). For example row paths across a slab in direction1 can take intermediate vertical boundary bonds, and choose distinct transverse rows/layers with disjoint used face terms. This gives energetic stiffness cost of a prescribed orientation interpolation across paths through (6). Continuous rotations may spread over a long width, so the cost per path is order Δ²/k rather than uniformly positive. At fixed p, the extensive O(p²N) uncertainty prevents deducing a contour probability or thermodynamic boundary phase selection from this path inequality alone. The actual density estimate (7) does bound the number of local defects Q_F≥u by N C_Q(p)(A²+2)p/u outside the same t-tail, but not their connected geometry.

## 4. Gauge-invariant orientation correlations on a quantitatively finite length scale

No translation symmetry or thermal-seam compensation is needed. Let b_x=(x,1), c_x=(x,2). For R integer≥1 and R<n/2, connect b_x to b_(x+R e1) by sequence
    b_x, c_(x+e1), b_(x+e1), c_(x+2e1), ..., b_(x+R e1).
Every pair is in the corresponding adjacent (1,2) face, length 2R. For each fixed step index, summing its square over all x counts a translated sum of one Q_F term, bounded by Q. Path inequality gives exactly
    (1/N)Σ_x ||Φ_bx−Φ_b(x+R e1)||² ≤ 4R² Q/N.           (9)
Each b_x belongs to at least one F in the summed stiffness, so
    (1/N)Σ_x (||Φ_bx||²−1)^2≤Q/N.
Cauchy and (8) then imply
    Eν (1/N)Σ_x ||Φ_bx||² ≥1−√q_p.
Polarization, (9), and the bijection x↦x+R e1 on the periodic torus yield the actual invariant scalar correlation bound
    (1/N)Σ_x Eν[Φ_bx·Φ_b(x+R e1)] ≥1−√q_p−2R² q_p.     (10)
The exact finite-volume same-V law is invariant under common conjugation, so E Φ_b=0 for every b (an invariant vector under all SO(3) rotations is zero). Thus these are connected orientation covariances, contracted into actual scalar invariants by target adjoint transport. In the small fixed p regime q_p≤C_* p, if √(C_*p)≤1/4 and R² C_*p≤1/8, the right side of (10) is ≥1/2. In particular some actual pair at this separation has connected dot covariance ≥1/2. The period average requires no claim that a fixed origin or bond type is uniform across volumes.

This is a genuine finite-length physical orientation correlation. Its length can be made arbitrarily large by choosing sufficiently small fixed p before the late β/large-period limits. At any one prescribed p, the bound becomes vacuous when R is large compared to p^-1/2; it is not long-range order or fixed-p absence of mixing. Orientation itself is an H-open observable; the contracted two-point scalar is gauge invariant, while each bounded scalar invariant in a fixed finite neighborhood may be insensitive to an overall global orientation. The distinction from a receding-boundary local scalar counterexample remains essential.

## 5. Exact actual target score Hessian lower bound

Take left target variation V_b(t)=exp(t X)V_b for a unit imaginary generator X (normalized actual quaternion coordinates), other target bonds fixed. The scalar fixed-V normalization Z(V) is the original compact Haar/tag integral of e^(−βH) f_m, up to fixed penaltyZ factors. The predictor and tag likelihoods are independent of target V. They are bounded on compact domains; all finite-order target derivatives exist under the integral by domination at fixed volume/β,p. Let S_b(X)=βp X·Im A_b. Then direct differentiation of the actual noise factor yields
    first log mark = S_b(X),
    second same-bond log contact = −βp Re A_b.
This follows from V_b P_b^-1=A_b^-1, price=1−Re, and exp(tX)=cos t+X sin t. Global common conjugation of the actual tagged law at the displayed central V makes E S_b=0 and gives isotropic second-moment covariance. For the same bond,
    ∂²_(b,X) log Z = (βp)² E |Im A_b|²/3 −βp E r_b.
In particular the average across b_x has lower bound (βp)²(1−√q_p)/6−βp. For distinct b,b' and orthonormal imaginary generators e_j,
    ∑_(j=1)^3 ε_b ε_b' ∂_(b,e_j)∂_(b',e_j) log Z
       = (βp)² E[Φ_b·Φ_b']/2.                          (11)
There is no same-bond contact for distinct links. On the row-separated pairs of (10), the average of the invariant contracted Hessian is at least (βp)²/4 under its 1/2 conditions. This is an exact physical scalar target mark response using the original normalized law and actual score, not a surrogate source observable. In particular a bound claiming uniform small score covariance on all rough V and arbitrarily small p in the displayed regime must confront (11).

The scalar Hessian of log Z by itself does NOT contradict the normalized canonical source log `log(Z_src/Z)`: its degree-zero normalization cancels exactly. Nor is this a lower bound on every higher mark/source coefficient. A source-specific implication requires an actual source tensor observable and a nonvanishing channel, not identification of a target score with an arbitrary source.

## 6. A physical canonical source orientation channel (generic admitted bare mass)

There is a concrete **source**, rather than score-only, consequence at small fixed p. This subsection uses a generic fixed real mass m in the admitted bare interval (0,γ), not a claim about m=0 or tuned critical mass. Fix the actual complete canonical rows F=I of W5 (7) so all original fine eta generators and retained chi generators are present. The mixed term is exactly
    √L η^T M(U,m)^−1 Q_U^T χ,
    M=D_W+Q_U^T Q_U.
We shall use fine eta generators located at embedded roots, not nonembedded charged fine source rows.

### 6.1 A nonzero flat offcell spin channel exists at generic admitted mass

Use the original Wilson and centered shortest-path Q definitions in recovery note 15, pinned `17afe8b9a789252b287ff4faab11af546ad16052`, `15_majorana_block.md` §§1.1–1.4. On the infinite fine lattice at U=I with no seam, the actual block geometry is periodic with coarse cell side L; color factors are identity. Let
    a(m) = [ (M_0(m)^−1 Q_0^T)_(fine root 0, coarse root e1) ]_(s,s)
be one fixed diagonal spin entry of the flat spatial direction1 mixed block (color identity omitted). Every spatial Wilson projector P_1=(I−γ_1)/2 has diagonal 1/2 in the pinned spin convention. On ℓ² fine sites, M_0(m)=mI+K with K bounded. For Re m>0 its real part is ≥Re m, since the Wilson nonmass Hermitian part and Q^TQ are nonnegative; the adjoint has the same lower bound. Thus inverse exists (injective closed range by accretivity, dense range by adjoint injectivity), and the entry a(m) is holomorphic on Re m>0.

It is not identically zero. For large positive m, expand M_0^−1 Q_0^T = m^−1 Q_0^T−m^−2 K Q_0^T+m^−3 K² Q_0^T+... . The first two offcell root-to-neighbor entries vanish: the root is not on its cell boundary for odd L≥3. In the third term, an internal Q^TQ hop from the root to any of the L³ face boundary sites, followed by the one positive direction1 Wilson crossing hop, gives total spin coefficient −L^−1 P_1; the flat Q^T at the neighbor contributes the further L^−2 factor. If L=3 there is also exactly one two-step Wilson hop from root to the neighbor cell via its immediate positive direction1 neighbor; its coefficient is P_1²=P_1. For L≥5 there is no such two-Wilson-hop path. All other terms cannot cross from this root to the neighbor Q^T support in two steps: diagonal terms or two Gram terms stay in a cell, a first Wilson crossing is impossible, and transverse Wilson hops cannot reach the required face then cross in two steps. Hence the m^−3 coefficient of a is exactly
    L^−2 (1_{L=3}−1/L) (P_1)_(s,s) ≠0.
All statements here use the original Q coefficient L^−2 (not a different blocking). Holomorphic uniqueness now implies the real zeros in (0,γ) are isolated, so choose and fix ANY m in that interval with a=a(m)≠0. The argument does not give an explicit lower bound or guarantee a(0)≠0; generic mass is an essential scope restriction.

For this chosen m, on the infinite lattice the same local accretive gap (W5 (11), via the cell-wise covariant Poincare inequality for finitely supported fields and density) and bounded norm imply the actual Neumann T expansion with r=1−γ²/400. Its tail from degree k+1 onward is ≤c_γ r^(k+1), c_γ=γ/[100(1−r)] (including Q^T of norm≤1). On finite tori of periods larger than twice a fixed truncation read box, the flat truncated mixed block for any spatial b=(x,1) agrees with that infinite-lattice truncated block. To see this with the actual thermal antiperiodic seam, locally rephase signs by the temporal coordinate on the lifted finite read box to move the seam out of it; the two spatial endpoint roots have equal time so their rephasing signs have product +1. The original fine and coarse Q seam conventions are the same gauge-covariant signed transports, so this local rephasing removes the seam on each of the finite read paths. This is a basis comparison of finite word entries, not a claim of unadjusted global translation symmetry. The omitted finite and infinite tails each cost c_γ r^(k+1); hence the finite flat block differs from a times color identity by at most 2 c_γ r^(k+1), uniformly in the spatial bond and all such periods.

### 6.2 Actual local mixed source tensor approximates target-relative orientation

Let K_b(U) denote the 3×3 color matrix of M(U,m)^−1Q_U^T from fine root LX at x to retained root y=x+e1 at chosen spin indices (s,s), with no √L factor. This is one actual matrix block of the original canonical mixed term. It is invariant under the original rooted H (both endpoints are roots), and under any simultaneous fine/coarse gauge transformations transforms by left and right endpoint Ad actions. For central V, define
    Ψ_b(U)=ε_b ax(K_b(U) Ad(V_b)^T / a).
Here ax is the linear axial-vector map of the antisymmetric part: its components are one half of the corresponding antisymmetric entries, with convention ax([v]_×)=v. Use the standard quaternion imaginary convention in which Ad(r+v)=(r²−|v|²)I+2vv^T+2r[v]_×; an overall common sign convention is harmless in the dot products. Thus ax(Ad(A_b))=2r_b Im A_b. The normalization by potentially complex nonzero a is only an analysis linear functional on coefficients: the physical source radii and actual polynomial are unchanged. Ψ can itself be a complex vector; use Hermitian Euclidean norm to bound errors and the bilinear (nonconjugated) dot product to match Grassmann coefficients. Under the target stabilizer Ψ_b is an open vector like Φ_b, hence Eν Ψ_b=0 exactly. On arbitrary joint gauge transforms its endpoint color contraction with V_b rotates at the starting root; pair dots may be made gauge invariant by target adjoint transport as before.

Fix truncation k. For each b use a complete lifted fine box K_b^large of fixed integer radius R_k about its start, containing the actual predictor patch reads and every path/link read of the mixed block T^jQ^T for j≤k. Actual T hops propagate one coarse cell per step, and all Q paths stay in cells, so such R_k exists independent of torus volume (enlarge the earlier actual predictor box). Let E_b^large be the sum of Wilson prices of its internal fine faces. The lex construction gives a pure gauge comparator U° on the box with fine link chord error at most a_b=6R_k√(2E_b^large). Extend this comparator to a global periodic pure gauge field by assigning arbitrary site rotations outside the lifted box. Define a compact U' equal to the original U on all links read by finite words and comparator elsewhere (one may use all internal links of the box). Then every link of U' differs from U° by at most a_b and the mixed truncated words at b are identical for U and U'. This eliminates any need to compare global U to a flat field.

For compact SU2 links chord≤d, adjoint matrices have norm difference≤2d by quaternion conjugation telescoping. Writing ell=2(L−1), each shortest Q path telescopes to at most 2ell d; Cauchy with normalized Q rows gives ||Q−Q°||≤2ell d. The compact Q norms≤1 imply Gram error≤4ell d. The eight Wilson hopping terms give ||D−D°||≤16d. Thus
    ||M^−1Q^T−(M°)^−1(Q°)^T||
       ≤ C_L d,
    C_L=γ^−2(16+4ell)+γ^−1(2ell),
by inverse resolvent identity on the compact mass window. This uses actual compact matrices, no complex tube. Comparing the full mixed block of U to U' costs at most 2c_γ r^(k+1) (their truncated blocks identical); comparing U' to U° costs C_L a_b. Gauge covariance of the exact W5 mixed matrix gives the U° block as the finite flat block conjugated by its two root Ad matrices; hence it differs from a Ad(P°_b) by at most 2c_γ r^(k+1) by §6.1. Finally the actual predictor and this pure gauge comparator satisfy chord(P_b,P°_b)≤J_k√E_b^large by the same local branch argument of §2, with enlarged R_k and corresponding constants (small a_b regime) and compact diameter bound (otherwise). Consequently
    ||K_b(U)−a Ad(P_b)|| ≤ 4c_γ r^(k+1)+C_k√E_b^large,
    C_k=6√2 R_k C_L+2|a|J_k.                            (12)
The estimate is valid for every U and every tag/seed under the actual law. It only assumes periods large enough for the complete read box to lift injectively; no whole field is assumed near flat.

The norm of ax as a map from 3×3 operator norm to vector norm is at most √3 (each half-difference bounded by the operator norm). From (12), target unitary Ad, and exact quaternion formula,
    ||Ψ_b−Φ_b|| ≤ (√3/|a|)[4c_γ r^(k+1)+C_k√E_b^large]
                    + 2|r_b−1/√2|.                    (13)
The last term uses ||Φ_b||≤√2 and √2 r_b Φ_b=ε_b ax(Ad(A_b)).

Write u=(1/N)Σ_x Eν ||Ψ_bx−Φ_bx||². Every fine face belongs to at most M_k=(2R_k+1)^4 enlarged boxes, so from the true energy-tail event (5) of the preceding central packet,
    (1/N)Σ_x E E_bx^large ≤ M_k[(A²+2)p²+12 L⁴ t],
since total W≤12 L⁴N. Also the sum of the real-angle square terms over b_x is bounded by Q. Squaring (13), e.g. using (x+y+z)²≤3(x²+y²+z²), yields
    u ≤ (9/|a|²)[(4c_γ r^(k+1))²
                      + C_k² M_k((A²+2)p²+12L⁴ t)] +12 q_p. (14)
For any target small u_0>0 choose k large enough to pay its first term, then choose a sufficiently small fixed p>0 to pay the remaining terms with q_p≤C_*p and t≤p² at late β (explicit conditions above). The constants in (14) depend on actual fixed L,J,m,k and cutoff data, not volume. This gives a bona fide physical source tensor approximating the actual orientation on average, without shrinking eta or chi radii.

For the row-separated bonds of §4, the relative difference between averaged bilinear source covariance and averaged orientation covariance is at most 2√2√u+u. This follows by writing Ψ=Φ+error, using ||Φ||≤√2 and Cauchy first in ν then in finite x sums; translation x↦x+R e1 is a finite bijection. Hence, if (10)'s lower bound ≥1/2 and u≤1/1024, the real part of the averaged source bilinear covariance is ≥1/4. Again this is a finite length scale order statement, not a proof of fixed p infinite-distance mixing failure.

### 6.3 Actual canonical degree-four connected source coefficient

We now bind the preceding covariance to the actual normalized canonical logarithm, not to an arbitrary source probe. Choose integer R≥2, R<n/2−1 so the two bonds b_x=(x,1), b'_x=(x+R e1,1) have disjoint endpoint root sets. The source generators to be selected are precisely fine embedded eta at starts x,x+R e1 and retained chi at their ends x+e1,x+(R+1)e1, always with the chosen spin s; they are four distinct sites. In the degree-two term E(U) of actual W5 (7), define the mixed coefficient
    C_(b,cd)(U)=√L K_b(U)_(c,d),
for the local ordered monomial eta_(x,s,c) chi_(y,s,d). For the central V, Ad(V_b)=I, so each component of Ψ_b is exactly ε_b/(2√L a) times one difference of these local physical coefficients. All generators used here are H-trivial. Applying the original single joint H projection to the full physical polynomial leaves its restriction to these root-only generators unchanged: local H action cannot change source sites or move a nonembedded eta into these generators. Hence their coefficients, including after finite algebra log and setting the other generators to zero, are the ones of the actual joint physical projection. No independent projection of marks is used.

Let L_phys=log Eν exp(E(U)) in the complete bare finite source algebra, i.e. the normalized physical source log at this V. For four distinct ordered Grassmann generators θ1,...,θ4, write E(U)=Σ_(i<j) c_ij(U) θ_i θ_j with order adapted to these four selected generators (canonical reorder only changes known signs). Its degree-four log coefficient is EXACTLY the signed sum of three covariances:
    [θ1θ2θ3θ4]L_phys
      = Cov(c12,c34)−Cov(c13,c24)+Cov(c14,c23).         (15)
Indeed exp E's degree-four coefficient is its three pairings and subtracting half the square of Eν E gives their product-of-means terms. This is finite exterior algebra, involving no infinite log or convergence assumption. Cov here is bilinear, no complex conjugation.

For each x form the linear combination of 12 actual quartic coefficients according to the three axial vector components and the two antisymmetric differences per bond, with factor ε_b ε_b'/(4 L a²) and the corresponding signed combination. Call the result `T_x`. In (15) the first pairing sum is exactly Eν Ψ_b·Ψ_b' (each mean Ψ zero). In the other two pairings the quadratic kernel coefficients always connect the two different bond endpoint sets. Their coarse separation is at least R−1. From W5 compact Neumann word decay, including all mixed, eta-eta and chi-chi actual contacts, every such cross quadratic coefficient has absolute value ≤B_quad r^(R−1) with B_quad=L c_γ: the on-site contact cannot enter across distinct parents; factors √L and L and C signed unitary are paid, Q norm≤1 and cell-local. Thus each cross covariance has absolute value≤2B_quad² r^(2(R−1)); there are two cross pairings per monomial and twelve monomials in the linear combination. Therefore
    |T_x−Eν Ψ_b·Ψ_b'| ≤ [12 B_quad²/(L |a|²)] r^(2(R−1)). (16)
This uses a deterministic pointwise fermion coefficient bound, not posterior mixing.

Select any fixed R sufficiently large that the right side of (16) is at most 1/8. Then choose p sufficiently small for the earlier q_p length condition at this R and u≤1/1024, and β subsequently large enough for the fixed-e entropy/tail conditions, all independent of large allowed periods n. The averaged real part of Eν Ψ_b·Ψ_b' is ≥1/4, hence
    Re[(1/N)Σ_x T_x] ≥1/8.
At least one x has |T_x|≥1/8; by the triangle on its twelve coefficients at least one actual canonical physical mixed eta-chi quartic coefficient has absolute size at least
    L |a|²/24.                                         (17)
This coefficient spans the two bond endpoint sets at separation R−1 and is genuinely in the normalized **degree-four source logarithm** (not the scalar log Z). A deterministic quadratic reference subtraction, even if its full H-projected polynomial has generated higher degrees on nonembedded eta, does not change this root-only quartic: setting all other generators zero commutes with projection/log, and the deterministic root-only reference is a Gaussian with quadratic log. The lower bound is at fixed permitted physical source radii (if one attaches coefficient radii, multiply by their actual factors), with no radii modification.

The conditions order matters: fix actual geometry, choose generic admitted m (nonzero a), choose k first for (14), choose arbitrarily large but fixed R for (16), then choose a sufficiently small fixed p depending on these and R, and finally late β and sufficiently large torus periods. At any fixed p, the proven R range is finite. This supplies a source-specific actual low-energy correlation obstruction to an estimate claiming uniform smallness for all p/rough V at arbitrarily late β, but it is NOT a fixed prescribed-p infinite-distance counterexample or a statement at tuned critical m. It neither closes C15 nor refutes every possible local rough source cluster expansion with coupling-dependent constants and scales.

## 7. Finite symbolic and Lean checks

`FrustratedStiffness.lean` compiled exit 0 under Lean 4.36.0/Mathlib v4.36.0. Nine declarations `energy_coercive`, `stiffness_density`, `local_count`, `path_cauchy`, `dot_lower`, `correlation_reserve`, `source_error_reserve`, `quartic_triangle_reserve`, `wick_covariance_identity` print only propext, Classical.choice, Quot.sound. They formally check the finite stiffness coefficients, complete-square payment, path Cauchy reserve, polarization length condition, approximation margin and final quartic extraction algebra. The actual physical Haar/tag, compact operator nonzero channel and local comparison are source-pinned written analysis, not imported October Lean theorems.

`python3 -I -B verify_frustrated_stiffness.py` exit 0, exact finite checks on 100 arbitrary rational unit-quaternion comparator/actual link stiffness pairs and 400 adjoint axial errors, 34 periodic row-path inequalities, 4 literal large-m Wilson spin projector path coefficients at L=3,5,7,9, and 100 signed axial/Grassmann covariance algebra controls. These tests verify algebra/geometry, not the infinite-volume analytic resolvent or Gibbs phase claims. Sections 1–5 and 6.1–6.3 were separately reviewed PASS by astra_referee in an independent Astra context. The latter reviewed actual generic-m analytic channel, periodic seam rephase, embedded root H projection, all signed cross Wick pairings and constants, and independently enumerated L=3,5,7,9 path diagonals 1/27, −1/250, −1/686, −1/1458. Physical source convention is complete canonical F=I. No fixed-p infinite distance claim.
