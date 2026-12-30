# Actual local smooth growing-core suppression for every 0<alpha<1 by a small local low spectral rank

Source-only refinement of NP23542c3f actual local conditional Haar/determinant proof (same physical vacuum fd5 /47fa and same actual smooth local event, arbitrary admitted exterior). This replaces its full rank 12 V_R multiplying log(1/m) by an arbitrarily small fraction of the interior volume. It does NOT assume a physical full gap or a bound on original actual low-mode density; the required finite Dirichlet count is proved below from actual local weak caps. No physical occurrence or grade.

## 1. Original conditional local setting

Use exact NP23542 event E of all actual fundamental face chords ≤delta=C R^-2 in a fixed two-site buffered cube C_R^+, R∼a^{-(1-alpha)}, 0<alpha<1, V_R=R⁴, true fixed physical period n=d/a. Condition on all exterior raw links. For U in E with nonzero actual positive-sea density, vary each of its internal edges by a Haar ball of fixed radius eta>0 (eta chosen later arbitrary small, independent a). Endpoints U,U' agree outside internal edge set; all affected faces lie inside C_R^+, and throughout endpoint U' their chords ≤delta+4eta. Both are admitted with original uniform Wilson gap, every unchanged exterior link and gauge weight remains exact. The original selected bare beta slope 3/pi², physical mass m=a^k, k>max(1,2alpha) fixed, same law. We will use only actual real weighted density endpoints.

Original exact localized endpoint sign-resolvent estimate A of d8afa78 applies to this pair, with uniform exponential rate. Write X=D_m(U')−D_m(U), ||X||≤2. Let ell=C_{b,k} log(1/a) (rounded integer), b fixed small chosen later. Let P_big project to the full C_R plus outer ell buffer and P_in to inner cube excluding 3ell from every face of C_R. Since ell/R→0, this removes o(V_R) sites. By actual endpoint row/col localization, select constant C_{b,k} large enough that
 X=P_big X P_big + X_tail, ||X_tail||≤a^{k+8}.
The actual represented native site dimension is 12 per site. Define X_in=P_in X P_in, and X_boundary=P_big X P_big−X_in. Exact difference consists of terms with a left or right factor P_big−P_in, so rank X_boundary≤2 rank(P_big−P_in)=O(R³ ell)=o(V_R), norm≤4. No rank inference about exact ΔD beyond this exponentially small remainder.

## 2. Actual low-space approximation by local Dirichlet count

For either endpoint write H=D*D, positive contraction (GW), reducing chirality; no inference about spectral shape. Let P_B project to C_R trimmed by ell from its boundary, containing P_in with margin at least ell. Define actual H_B=P_B H P_B on this finite subspace, not an independently recomputed overlap. All true fine face reads within a neighborhood of B of width ell/2 have chord ≤delta+4eta; outside conventional admission cap. Original actual Wilson curvature Gårding7a152814 (or exact bceab bound and weighted PSD estimates) gives for u supported B
    ||D u||² ≥ c ||∇_U u||² − C(eta+delta+exp(−c ell/2))||u||².
Indeed original curvature weight is an exponential sum of true raw nearby face chords; split at ell/2 from the support, bounded incidence controls the inner max and exponential summation the outer cap. Constants absolute, same actual D, no derivative of a hard predicate. Hence for late N, H_B≥c ∆^D_{U,B}−C eta I (or retain delta negligible as well). Dirichlet Laplacian is genuine covariant 8I−adjacency killed at boundary. Its heat trace is bounded by C |B|(1+t)^−2 using actual ordered adjacency paths and infinite scalar return count (free Fourier integral), as earlier4b989 §2. Minmax at threshold 2 b² thus gives
    N_B(2b²) := rank 1_{H_B≤2b²} ≤ C V_R (b²+eta)^2.         (A)
Constants independent b,eta and period when small. No global nearzero multiplicity or actual interacting count inferred.

Let E=1_{H≤b²} global true spectral projector. We approximate E P_in by a bounded rank local map even though E need not be spatially local. Fix b with 0<2b²<1. For integer M large let
   p_M(t)=sum_{j=0}^{floor(1.5 b² M)} binom(M,j)t^j(1−t)^{M−j}.
For t∈[0,1], 0≤p_M≤1, it is the probability a binomial variable of parameter t has empirical fraction≤1.5 b². Standard Chernoff or Hoeffding exponential moment bound (bounded independent Bernoulli's) gives
   sup_{[0,b²]} |p_M−1| + sup_{[2b²,1]} |p_M| ≤C exp(−c_b M).
For example for M large the threshold differs from both interval endpoints by ≥b²/3; apply exponential Markov to the bounded Bernoulli moment generating function with optimized fixed parameter proportional b², yielding c_b>0. There is no analytic spectral projection interpolation on an unknown gap: the entire interval between thresholds is left unconstrained. The coefficient ℓ1 norm after expanding (1−t) terms is at most 3^M.

Choose M=C_{b,k}' log(1/a) so the two errors ≤a^{k+8}. For true absolute exponential kernel H, both row and column weighted sums ≤C_H at one fixed rate, uniformly all admitted fields. For each H^j P_in, compare to the embedded H_B^j P_in (include j=0 identically). Their genuine path product difference consists exactly of paths which exit B starting inside P_in, or output outside B; each has total distance at least ell. Consequently both row/column absolute sums of difference ≤C_H^j exp(−c ell), by pulling half the exponential from total path length and summing each ordered hop with the remaining rate. This does not need finite hopping or a new global inverse. Summing the polynomial coefficients,
    ||p_M(H)P_in−i_B p_M(H_B)P_in|| ≤(3 max(1,C_H))^M exp(−c ell).
Choose ell's fixed multiplier larger (still ell/R→0) to make ≤a^{k+8}. Here i_B is actual inclusion and P_in is understood in the appropriate restricted domain.

Now exact spectral calculus E p_M(H)≈E with op error ≤a^{k+8}. Split p_M(H_B) at 2b²; high part op norm ≤a^{k+8}. Thus
   E P_in = J_low + T,
   J_low = E i_B 1_{H_B≤2b²} p_M(H_B) P_in,
   ||J_low||≤1, rank J_low≤N_B(2b²), ||T||≤3 a^{k+8}.       (B)
All quantities from SAME endpoint, all constants uniform arbitrary exterior. This rank approximation is valid with unknown total global low multiplicity and arbitrary actual low-mode localization; it comes from polynomial locality and internal weak cap.

## 3. Determinant relative estimate with only small rank times log(1/m)

Exact GW gives |D_m|²=m²+(1−m²)H. Thus D_m^-1 commutes E, norm ≤m^-1, and ||D_m^-1(1−E)||≤C/b. Factor the actual determinant ratio D_m(U')=D_m(U)(I+D_m(U)^−1 X). Apply (B) for U:
 D_m^-1 X = A_tiny + A_hi + A_lo
with
 A_tiny = D_m^-1 [X_tail+T X_in], ||A_tiny||≤C a^8,
 A_hi = D_m^-1 (1−E) X_in, ||A_hi||≤C/b, rank≤12 V_R,
 A_lo = D_m^-1 [J_low X_in+X_boundary], ||A_lo||≤C/m,
         rank r_lo≤ C V_R(b²+eta)^2+O(R³ ell).
This follows by P_in X_in=X_in and the exact partition of E P_in; X_boundary bounded real but its rank costs all possible low inverse. Count includes actual whole native row space. Factor I+A_tiny first, determinant modulus ≤(1+C a^8)^(12 n⁴)≤exp(O(a⁴)). Left-multiplying A_hi,A_lo by (I+A_tiny)^−1 preserves their ranks and bounds up to2.

For T0=I+B_hi+B_lo with these transformed factors, write r≤rank B_hi+rank B_lo=O(V_R). The perturbation T0*T0−I has range contained in ran(B_hi+B_lo) plus ran(B_hi+B_lo)^*, hence rank≤2r. Therefore at most 2r singular values can exceed one. Also singular value Weyl/minmax for a rank-r_lo addition gives s_{j+r_lo}(T0)≤s_j(I+B_hi)≤C_b for every j≥1 in descending order; the first r_lo singular values ≤C_b+C/m≤C_b'/m. Hence
 |det T0| ≤(C_b'/m)^{r_lo} (C_b')^{2r}.
Any other singular value ≤1 costs nothing to this upper estimate. No inverse of I+B_hi assumed. The same bound swapping endpoints uses exactly the same local weak cube and all previous estimates for U'. The original positive Pfaffian is square root of determinant modulus, so
   p_m(U')/p_m(U) ≥
    exp[- C_b V_R − ( C (b²+eta)^2 +o(1)) k V_R log(1/a)] .    (C)
The o(1) pays the boundary r_lo/V_R and exponentially tiny factor; C independent b,eta,k except original absolute Gårding/count constants (fixed k outside, C_b fixed before cutoff). This is the essential improved exponent. Taking b,eta small fixed makes the coefficient of k log(1/a) arbitrarily small at any fixed k. No global positive-sea local-inverse assumption or p0 division.

## 4. Local charged pressure for all alpha

Apply exact NP23542 conditional Haar estimate: interior triangular spanning tree imposes a delta³ Haar cap on 3V_R−O(R³) independent former non-tree links. Thus event Haar volume ≤exp[-18(1−alpha)V_R log(1/a)+O(V_R)+o(V_R log(1/a))]. The fixed eta product ball around each event representative has Haar volume ≥exp[-C_eta V_R], actually gauges differ only inside; gauge density ratio ≥exp[-C(1+beta eta²)V_R] in true local positive collar. Multiply (C), integrate to lower-bound the same conditional internal normalizer at each event representative, then use Haar upper volume exactly as in NP23542 (no measurable choice or independent exterior measure). Integrate actual positive-sea exterior marginal:
 Pr_m(E) ≤ exp[-{18(1−alpha)−C eta²−C k(b²+eta)^2−o(1)}V_R log(1/a)].
For each fixed alpha∈(0,1), take k>max(1,2alpha), then b and eta positive sufficiently small to leave strict positive margin. All choices fixed before a→0; C_eta, C_b, C_{b,k} log margins harmless since R grows as positive power of inverse spacing. Original effective scalar bound same as NP23542 gives log(Z_m/Z0)≤P_N a^{2k−4}+O(1)=o(V_R), since k>2alpha and P_N=a^-o(1). On actual |nu|4,ker4 use p_m≥m²p_* exactly; hence
   Π_N(E) ≤rho² a² m^-2 (Z_m/Z0) Pr_m(E)
             ≤ exp[−c V_R log(1/a)].
A union over all n⁴ cube origins is still rapid. This covers any fixed 0<alpha<1 local smooth-core cap event even with arbitrary admitted rough exterior. It does not imply a general localized topology or zero-space concentration event satisfies that unrealistically tiny internal cap. The actual weak thermal core (plaquette ~beta^-1/2 not R^-2), histories and charge ancestor occurrence are not resolved. Sparse rough-exception variant requires a genuine modified Dirichlet count with rank or local curvature allowance on the rough sites; not inferred merely by counting exceptions in Haar. No grade.
