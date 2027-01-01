# Literal native SU2 rooted predictor second jet, explicit finite spatial formula
Dec27, 944scope. Research only; computes actual quadratic predictor jet needed by passive weak2 clover covariance coefficient. No score/summability/full passive calibration.

Verified original PDF https://raw.githubusercontent.com/yang-mills-group/OpenAI-informal-20261115/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf pp37,70–73 by actual pdftotext. §7.1: patch Dy, p0=|Dy|, w actual J-fold centered L box. Frame minimizes p0^-2 sum_{x,z} av_pi s(h_x W_xz h_z^-1), W_xz=actual coordinate-order U path, root h_Ly=1. Reverse paths included with equal weights. Bond samples X_x=h_{y,x} U(straight from x to x+Le_i) h_{y+i,x+Le_i}^-1; Q_b minimizes weighted chord to samples. §8.7.2 p70 nearest group equation for each frame h_x:
  h_x=Proj_G [p0^-1 Σ_z av_pi h_z W_xz^-1].
P71 uniform mean-zero log representative ζ, Σ ζ_x=0, analytic unique; bond group mean nearest group point to Σ_x w_x X_x. P72 exact first derivative (8.35), weighted recenter then root normalization. All minimizing branches ignore tags (likelihood 1). Use these actual formulas on their strict joint germ, not fallback sampling.

## 1. SU2 nearest projection to order2 and true coordinate-path logarithms
Choose link log A_e in T_a=-iσ_a/2 coordinates. For SU2, average of unit quaternions is a real quaternion, nearest unit quaternion is its radial normalization on identity tube. Hence if U_j=exp(X_j^{(1)}+X_j^{(2)}+O(A³)) with homogeneous degree indicated and weights summing one, then log Proj_G Σw_j U_j=Σw_j(X_j^{(1)}+X_j^{(2)})+O(A³). Proof: U_j=1+X_j^(1)+X_j^(2)+½(X_j^(1))²+O(A³), the square is scalar, radial normalization changes scalar at this order, and log removes only scalar quadratic. This identity applies to actual chord and metric in §7.1 independent of scalar metric normalization.

For each actual oriented coordinate-order path γ, set I_γ(A)=Σ_i σ_i A_ei and J_γ(A)=½Σ_{i<j}σ_iσ_j[A_ei,A_ej]. BCH through degree2 gives log W_γ=I_γ+J_γ+O(A³), including backward bonds and repeated occurrences. Inverse gives both terms negative; average path reversal gives Ī_xz=−Ī_zx and J̄_xz=−J̄_zx, bars averaging actual orders.

## 2. Explicit uniform and rooted frame jets
Write uniform centered frame exp ζ_x with ζ=ζ1+ζ2+O(A³). The literal nearest-point equation p70 and SU2 quadratic projection above yield
 ζ1_x=−p0^-1 Σ_z Ī_xz,
 ζ2_x=−p0^-1 Σ_z [J̄_xz+½[ζ1_z,Ī_xz]].
Indeed log(h_z W_xz^-1)=ζ1_z−I +ζ2_z−J−½[ζ1_z,I]+O(A³), and Σ_z ζ1_z=Σ_z ζ2_z=0. The RHS of the ζ2 equation actually has mean zero: J antisymmetric, and Σ_x Ī_xz=p0 ζ1_z makes Σ_z[ζ1_z,Σ_x Ī_xz]=0. This verifies solvability under the actual uniform mean-zero convention and no missing common constant. First formula is literally November (8.35).

Actual rooted frame h_x=e^{-ζ_r} e^{ζ_x}, r=Ly, so write log h_x=R1_x+R2_x:
 R1_x=ζ1_x−ζ1_r,
 R2_x=ζ2_x−ζ2_r−½[ζ1_r,ζ1_x].
In particular both vanish at r exactly. Weighted-centered intermediate is optional: if use it, its common recenter has c1=−Σwζ1, c2=−Σwζ2 (BCH average commutator [c1,mean ζ1]=0), hence hatζ2_x=ζ2_x−Σwζ2−½[Σwζ1,ζ1_x]; subsequent root normalization returns the same R.

## 3. Explicit actual bond logarithm
For sample x on coarse positive bond b=(y,z), z=y+ei, x'=x+Le_i, let I_x,J_x be the actual straight fine path jets, and R^y_x,R^z_x' the rooted frame jets just obtained. The sample log through degree2 is
 P1_x=R1^y_x+I_x−R1^z_x',
 P2_x=R2^y_x+J_x−R2^z_x' +½([R1^y_x,I_x]−[R1^y_x,R1^z_x']−[I_x,R1^z_x']).
The actual nearest-group bond mean therefore has
 log Q_b(e^A)=Q_{r,b} A + Q^{[2]}_b(A)+O(A³),
 Q_{r,b}A=Σ_x w_x P1_x,    Q^{[2]}_b(A)=Σ_x w_x P2_x.
The first term is exactly Q1+d'ψ by November (8.35). These formulas specify all quadratic spatial coefficients from actual complete actual winding paths and smoothing probabilities. They are not bounds or unknown derivatives. Define the bilinear polarization Q^{(2)}(A,Z)=Q^{[2]}(A+Z)−Q^{[2]}(A)−Q^{[2]}(Z). The Lie brackets directly give a scalar oriented incidence kernel times ε_abc; no SU2 matrix integration left.

## 4. Physical affine derivative in left relative increment coordinates
On actual tree slice around stationary compatible affine external curvature B=εB_F use V_e=exp(g Z_e) V̄_e(ε), with A_F=A_tr B_F per November(8.36). Thus log V_e=g Z_e+εA_F,e+½gε[Z_e,A_F,e]+O(g²ε²+g²ε+gε²), in the relevant bidegree. The outgoing fluctuation must use the same left relative convention: log(Q(V) Q(V̄)^-1). Its coefficient g is Q_r Z, and gε is EXACT
 Q'_F Z = Q^{(2)}(A_F,Z)+½ Q_r[Z,A_F]−½[Q_r Z,Q_r A_F].
The first commutator is on fine positive links; second on the actual coarse positive bond. Correct orientation retained by original link log formulas; no root compensator silently dropped. At ε=0 original tree tangents carry Z=0 on tree links; A_tr B likewise zero there, so mixed bracket on tree is zero, and original same slice is respected.

On constant-curvature affine test, November(8.36) gives Q_r A_F=B_F, hence Q(V̄) differs from external coarse V only order ε². The actual block penalty βκ s(V Q^-1) has quadratic fluctuation Hessian κ Q_r^*Q_r in its own normalized metric; first ε derivative is
 H'_{Q,F}=κ[(Q'_F)^* Q_r+Q_r^* Q'_F].
Here Q'_F is exactly the map above, and the harmless scalar metric conversion to T_a units is the same one as C0 and κ. No residual×D²Q contributes at this bidegree. This works directly on the actual root-fixed fine slice, not by dropping longitudinal root covariance. If rewriting into transverse-plus-root variables, the entire summed frame change and its derivative accompany the source as before. Combine with the exact Wilson H' spatial matrix in E10-2-passive-clover-prefix-relocation-spatial-variance-dec27.md to obtain actual startup finite C'_F=−C0(H'_W+H'_Q)C0 on the fixed tree tangent, in original weak units. From the same literal predictor, derivatives can be computed for inherited classical fine action, but its action coefficients are different and not replaced by Wilson.

This completes the missing explicit native nonlinear predictor first affine derivative spatial matrix at startup. Remaining: actual numeric contraction over all regular tags/tree geometry and child/source path profiles, inherited canonical reference/high coefficients, actual finite-q wave graph weak2, and proof of all-level cancellation/telescoping; these are not solved by local formulas. Signed 944scope.
Notation binding: κ in H′_Q is November §7.1's fixed BLOCK-NOISE coefficient, not the separate collar slope κ in Startup (z=β_bare+2κ). Write κ_noise and κ_col, respectively, in any combined implementation. The T_a metric conversion multiplies both Wilson and block-noise Hessians by the same scalar. The actual collar fixed slope changes β_N/β_bare only at relative O(g²), not this first classical Gaussian drift coefficient.


## Flat Qr and native c0 direct Bloch implementation (actual deterministic tree chart)
The verified (8.35) additionally gives an explicit FAST spatial alias formula for the flat rooted Q rather than constructing p0² patch pairs. On the symmetric rectangular patch Dy with root at 0 let a_ν(k)=uniform patch 1D characteristic and b_ν(k)=actual J-fold smoothing 1D characteristic h_L(k_ν)^J. Both tensor products. For a plane wave A_µ(x)=e^{ik·x} A_µ, the signed path integral in direction µ along coordinate order π from x to u equals exactly
 [∏_{ν≺π µ}e^{ik_ν u_ν}] [∏_{ν≻π µ}e^{ik_ν x_ν}] (e^{ik_µ u_µ}−e^{ik_µ x_µ})/(e^{ik_µ}−1) A_µ.
The finite geometric formula includes decreasing segments by its signed difference; at k_µ=0 use the actual u_µ−x_µ moment. Hence the actual uniform-frame value at root is minus the uniform u average with x=0; the weighted mean frame is the same minus average also weighted x. Their difference ψ_µ(k) (November (8.35)) is
 ψ_µ(k)=(1/24) Σ_{π} [∏_{ν≺µ}a_ν]/(e^{ik_µ}−1) ·
       {−(a_µ−1)+(a_µ−b_µ) ∏_{ν≻µ}b_ν}.
This formula uses the original p0 uniform frame objective, not the distinct w of the coarse straight path. The actual straight-line Q1 multiplier in direction µ is b(k) Σ_{j=0}^{L−1}exp(ik_µ j), b(k)=∏b_ν. The rooted Qr multiplier on the coarse bond direction i is therefore
 (Qr)_{iµ}(k)=δ_iµ b(k)Σ_{j=0}^{L−1}e^{ik_i j} +(e^{iL k_i}−1) ψ_µ(k).
Signs follow directly from (8.35) and (8.36); root-centered gauge gradient d' at coarse positive bond is forward difference. All geometric singularities removable exactly by path formula; no unphysical p=0 inverse needed.

For identical admissible tree tags per coarse cell (a legitimate auxiliary periodic deterministic chart), use aliases k_l=(p+2πl)/L and orthonormal fine cell residue transform U_{xl}=L^-2 exp(ik_l·x), x the centered L-block. The actual unitary Bloch row for Qr is L^-2 times above multiplier (coarse counting vs L⁴ fine residues). Fine startup Wilson K is diagonal in aliases, K_l=|q(k_l)|² I−q(k_l)q(k_l)^*, q_µ=e^{ik_µ}−1. Let E embed the retained NON-TREE fine link coordinates in the complete cell and no tree coordinates (actual tree slice). Then exact one-color Gaussian matrix is
   c0(p)=[E* (U K_diag U* + κ_noise Qr_cell* Qr_cell) E]^-1,
   Qr_cell= [L^-2 Qr(k_l)]_l U*.
This is the literal positive rooted quadratic on the tree slice of November (8.37), not an inverse of singular transverse K. Actual J_plane symbol of the previous note is translation invariant on fine aliases, hence pullback E* U J_diag U* E gives the actual sign-definite holonomy trace contraction at each coarse p by ordinary finite matrix operations. Integrating actual common deterministic tree chart Bloch p is auxiliary evaluation only; to compute all original tags and full normalized coefficient one must either prove exact complete gauge-covariant source chart equivalence or explicitly perform original tag average. Individual decomposed summands need not be chart invariant. This formula now determines the literal flat conditional c0 spatial entries at specified ratios/patch/trees without numerical sparse position inverse; no total drift answer claimed.
Independent internal check of fast Qr symbol: Σ_µ ψ_µ(k)(e^{ik_µ}−1)=1−∏b_ν exactly. For each fixed order π the first sum −Σ_µ(a_µ−1)∏_{ν≺µ}a_ν=1−∏a; the second Σ_µ(a_µ−b_µ)∏_{ν≺µ}a_ν∏_{ν≻µ}b_ν=∏a−∏b by product telescoping. Thus Qr d=d′ exactly on each alias, as actual (8.35) requires. Floating complex check on 60 deterministic momenta across L=3,9,27 and J=6…10 gave max residual 5.56e−16; this is a consistency check, not actual coefficient quadrature or eligibility claim.
