# Actual fixed-admission-cap Wilson chiral kinetic: exact midpoint-clover polarization and orbital positivity

Signed /root/d01_low. Source-only refinement of U10 bceab6a3 actual Wilson chiral expansion and ae76 compact opposite-gap source. Actual adjoint Wilson X=W+iΣγ_i s_i, Q=X†X, D=(I+XQ^-1/2)/2, W=Σw_i−1, w_i=(T_i−I)†(T_i−I)/2, s_i=(T_i−T_i†)/(2i), true covariant unitary T_i including AP seam. Native actual gauge_weight cap fundamental<1/120, adjoint δ≤1/60, Q≥1/2 on whole closed support. Here no weak-core δ→0 is assumed. New exact linear spin potential using half plaquette, NO first-order P_2⋅G endpoint remainder; explicit positive comparison still leaves odd-square and fixed discrete Sobolev price, no opposite-gap or physical suppression claimed.

## 1. Actual orbital lower with squared curvature and gradient error only

Put A_i=T_i−I and G(v)^2=Σ_i||A_i v||²=<v,Jv>, 0≤J≤16I, and
   O_rb=Σ_{i<j}(w_iw_j+w_jw_i).
The exact inner product calculation on every original finite torus is
 <v,(w_iw_j+w_jw_i)v>
   = (1/2) Re<A_i†A_i v,A_j†A_jv>
   = (1/2) Re<A_j A_i v,A_i A_jv>
                         +(1/2)Re<[A_j,A_i†]A_i v,A_jv>
   = (1/4)(||A_j A_i v||²+||A_i A_jv||²−||[A_j,A_i]v||²)
                         +(1/2)Re<[A_j,A_i†]A_i v,A_jv>.               (1)
Each commutator of two true adjacent unitary shifts, including inverse, has exact one true elementary adjoint plaquette difference times a unitary shift. It therefore has op norm≤δ. Since Σ_{i<j}||A_i v||||A_jv||≤(3/2)G², define the literal nonnegative multiplication W_2 by
   <v,W_2 v>=Σ_{i<j}||[T_i,T_j]v||²,
so W_2(x) is the sum of six corresponding true plaquette squared chords at the actual diagonal-shifted root. Then
   O_rb ≥ −(3δ/4) J − W_2/4,    0≤W_2≤6δ² I.                         (2)
This replaces the prior orbital P_2G bound by exact mixed-gradient positives plus genuine quadratic curvature. No coordinate gauge or smallness beyond actual cap used.

## 2. Exact midpoint clover removes linear endpoint-gradient error

For each i<j and orientation ε,η∈{±1}, set P=T_i^ε T_j^η, Qpath=T_j^η T_i^ε, and L=P Qpath† the actual loop multiplication at its true base. The principal root L^1/2 is the real adjoint rotation half angle (actual cap). Put
   B=L^1/2−L^-1/2, R=L^1/2 Qpath, C=(L^1/2+L^-1/2)/2.
B is real skew Lie-algebra rotation, ||B(x)||=||L(x)−I||≤δ exactly, while R is true unitary on the same diagonal endpoint (a proof transport prescribed by the actual loop), C=C† and C≥c_δ I, c_δ=√(1−δ²/4). Exact factor P−Qpath=B R. On the opposite orientation −ε,−η, P' = Qpath†, Qpath' = P†, L'=Qpath† L Qpath, R'=R†, B'=R†BR (transported actual local multiplication). This verifies paired oriented endpoint identities including reverse seam signs; diagonal transport carries the same product of AP signs on both paths.

Let M=γ_iγ_j B, Hermitian spin-color multiplication, ||M||≤δ. For a=v(x), b=(Rv)(x), exact polarization
  Re<a,M b>=(<a,Ma>+<b,Mb>−<a−b,M(a−b)>)/2.
Pair the reverse orientations inside the true sum
   S=Σ_{i<j}γ_iγ_j[s_i,s_j] = −(1/4)Σ_{i<j,εη} εη γ_iγ_j (P−Qpath).
Since B' = R†BR, the two endpoint quadratic terms give the SAME local summed multiplication after reindexing. Thus the exact midpoint quadratic identity is
 <v,S v>=<v,S_mid v>
       +(1/8)Σ_{i<j,εη} εη <(I−R)v, γ_iγ_j B (I−R)v>,
   S_mid(x)=Σ_{i<j}γ_iγ_j F_mid,ij(x),
   F_mid,ij(x)=−(1/4)Σ_{εη} εη B_{ij}^{εη}(x).                       (3)
Unlike replacing the transported slot by v(x) in a single unpaired term, this is a signed two-corner identity: the FIRST endpoint difference vanishes exactly. The midpoint clover is an actual skew adjoint Lie tensor, not a smooth reconstructed field or independent source.

To bound the remainder sharply, at each x use P v=L^1/2 b, Qpath v=L^-1/2 b. Exact identity
 (||a−L^1/2b||²+||a−L^-1/2b||²)/2
     = ||C^1/2(a−b)||²+||(I−C)^1/2 a||²+||(I−C)^1/2 b||²
     ≥ c_δ ||a−b||².                                                (4)
Thus the diagonal displacement sum for R is bounded by c_δ^-1 times the average true P/Qpath sums. These path sums have an exact total expressed in orbital kinetic form, not the loose four-edge Cauchy:
 Σ_{i<j,εη} ||(I−Qpath)v||²
 = Σ_{i<j} [8||v||²−8 Re<v,c_j c_i v>]
 = 12 G²−4<v,O_rb v>,                                               (5)
where c_i=(T_i+T_i†)/2=I−w_i. The same holds for P, since reverse multiplication has same real part. Inserting (4),(5) into (3),
   S ≥ S_mid − (3δ/(2c_δ)) J + (δ/(2c_δ)) O_rb.                     (6)
All coefficients depend only on the actual fixed cap. This keeps the useful orbital positive sign.

The actual chiral Pauli-color bound of bceab applies to this midpoint tensor, giving on chirality σ
   S_mid≥−V_σ,  V_σ(x)=√(8/3)|F_mid^σ(x)|,
and ||V_σ||∞≤4δ. Jensen and true four-corner incidence yield Σ_{x,ij}|F_mid,ij|²≤Σ_p r_{p,adj}²≤8Σ_p E_p,fund EXACT (no log/chord correction). The self/anti tensors are orthogonal. No assumption on actual chiral balance of the curvature.

## 3. Full positive comparison and finite fixed-cap square-root inequality

Write exact Q=I+O_rb+S+O, O=iΣ_i γ_i[W,s_i] the actual Γ-odd Hermitian multiplication/shift operator. Group (2),(6); on full spinor space let V be the block diagonal multiplication V_+⊕V_- and define
   e_δ=3δ/(2c_δ)+(1+δ/(2c_δ))·3δ/4,
   k_δ=(1+δ/(2c_δ))/4,
   L_δ=e_δ J+ V + k_δ W_2 ≥0.
Then the literal full operator order is
      Q ≥ I−L_δ+O.                                                   (7)
Every [w_j,s_i], i≠j, is a sum of four actual oriented transport commutators with absolute coefficient1/4: ||[w_j,s_i]||≤δ. The own i term vanishes exactly. Thus ||O||≤12δ. At actual δ≤1/60, c_δ≥.99, e_δ≤.038, k_δ≤.253, ||V+k_δW_2||≤.0671, ||L_δ||≤.6751, and ||L_δ||+||O||≤.8751<1. In particular the right side of (7) is genuinely positive even on arbitrary original rough admitted links, with no appeal to weak-core. Operator monotone square root gives sqrt Q ≥ sqrt(I−L_δ+O).

For any scalar t≥−.8751, exact
   sqrt(1+t)=1+t/2−t²/[2(1+sqrt(1+t))²] ≥1+t/2−.28 t².
Apply spectral calculus to t=−L_δ+O in the positive comparison. For a true chiral v, L_δ preserves Γ and O reverses it, so <v,Ov>=0 and ||(−L_δ+O)v||²=||L_δv||²+||Ov||² exactly. Thus
  1−sqrt Q in a chiral expectation ≤ (1/2)<L_δ>+.28(||L_δv||²+||Ov||²)
with 1 understood as ||v||². For an exact chiral overlap zero v the original polar identity G²/2=||v||²−<v,sqrt Q v> consequently gives
   G² ≤ e_δ G² + <v,(V_σ+k_δW_2)v>
                             +.56(||L_δv||²+||Ov||²).
Use ||Jv||²≤16 G² and ||(V+k_δW_2)v||²≤.0671 <v,(V_σ+k_δW_2)v> (on same chirality), with elementary two-term square≤2 times sum. The explicit uniform weakened numerical consequence is
   .935 G(v)² ≤ 1.076 <v,(V_σ+.253 W_2)v> +.56 ||O v||².            (8)
Indeed 1−.038−.56·32·.038²>.935 and 1+.56·2·.0671<1.076. No volume factor, first-order orbital/spin endpoint P_2 G, logarithm approximation or asymptotic small cap in this inequality.

For arbitrary true chiral u with d=||Du||, original exact polar identity adds 2Re<u,sqrt Q D†u> to G²/2. Since <u,D†u>=d² and ||D†u||=d by normality, the exact factor sqrt Q−I=(sqrt Q+I)^-1(Q−I) gives additive ≤2d²+C(G+P_2)d, with P_2 true enlarged finite-neighbor squared chord potential as bceab. Here Q−I=O_rb+S+O, ||O_rb u||≤CG from w_i=A_i†A_i/2, and ||(S+O)u||≤CP_2 from actual transport commutators. Thus (8) extends with the corresponding fixed factor additional C[d²+(G+P_2)d]. On a compact low patch with bounded actual energy and AP anchored scalar Sobolev, P_2≤C G, so d=o(G) pays this term. No need for a shrinking sup-cap for this step.

## 4. Remaining actual fixed-cap gap, not overclaimed

The odd term is genuinely quadratic in a finite microscopic curvature roster. Define P_o as the actual multiplication by squared chords with orientations/endpoint positions so <v,P_o v>=Σ_{i≠j,εη}||[T_j^ε,T_i^η]v||². Direct twelve-term and four-term Cauchy gives ||Ov||²≤3 <v,P_o v> and 0≤P_o≤48δ²I, with each unoriented physical face counted eight times in Σ_x P_o(x). This crude bound is not sufficiently sharp by itself to absorb the odd term at the actual charged pressure threshold; neither is a sharp asymptotic continuum Sobolev coefficient at fixed δ automatic. Equation (8) instead isolates these precise two residuals, with the linear midpoint chiral coefficient and positive orbital endpoint costs already explicit. At δ→0 with bounded local action it recovers the earlier small-cap regime, but the intended next target is a true odd-square gain or sharper discrete potential form at the actual fixed collar. No claim the fixed-cap near-micro charged subclass is excluded, no changed regulator, index sector, probability or score.
