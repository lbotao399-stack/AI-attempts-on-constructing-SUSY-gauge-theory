# Literal Step 06 block derivative and Step 07 quadratic averages (author exact 6bd1efd2)

Current author code: `Paper/Transport.lean` definitions `toCell`, `crossing`, `crossingSum`, `blockGauge`, `cellTransport`, `blockGluino`; `Paper/GaugeEnergy.lean` `bend`, `gaugeAverage`, `gaugeEnergy`; `Paper/GluinoGap.lean` `gluinoAverage`. Exact quadratic theorem `Paper.step07` independently replayed, standard three axioms. This note supplies a direct local mathematical bridge for the Step 08 normalization/measure work; no Step 08 proof claim.

## 1. Literal derivative rather than an assumed equality

Let x=3y, d in {-1,0,1}^4, p_d the literal ordered center-to-d path (coordinate order in toCell), and C_d=p_d + straight_i^3 + reverse(p_d), where the last path is translated to the neighboring cell. Write W_d(U) for its SU(2) transport, and X=A_e a Hermitian traceless Pauli field. The literal bend is U_e(t)=exp(i t X_e)U_e. For a positive edge the right-trivialized derivative of that edge is iX_e; for traversal of its inverse it is -i Ad_{U_e^{-1}}X_e. Product differentiation therefore gives, exactly at t=0,
    
    W_d'(0)=i L_d(A)W_d,
    L_d(A)=sum_{s in C_d} Ad_{prefix_s}(X_s^{oriented}).

All L_d are Hermitian traceless, linear in the actual fine field. This formula uses the actual ordered list, including the return tail. It is not just the central-line average.

The quaternionic sum S=sum_d W_d has S S†=r² I and r=(Tr S S†/2)^(1/2); by quaternionic polar uniqueness the true block Ubar=S/r when r>0. With W_0 the straight path, the local small plaquette condition ||U_p-I||≤ε gives ||W_d W_0†-I||≤C_3 ε: every rectangular loop obtained by deleting the two side tails bounds a finite collection of elementary plaquettes, so telescope products of group-unitary conjugates. Constants depend only on fixed b=3 and path length. Thus r≥81(1-C_3 ε)>0 for small ε, i.e. the exceptional fallback is excluded uniformly at every coarse link. Set B_d=W_d Ubar†. The derivative of the actual block has right-trivialized generator

    Xbar = -i Ubar' Ubar†
         = (1/r) sum_d L_d(A) B_d + i r'/r I,
    r'/r = Re Tr[(i/r) sum_d L_d(A) B_d]/2.

Equivalently, since Xbar is traceless Hermitian,

    Xbar = trless-Hermitian[(1/r) sum_d L_d(A) B_d].

At ε=0, B_d=I, r=81 and this becomes Xbar=(1/81)sum_d L_d(A) exactly. At nonzero ε the norm of the difference from the same transported-path mean is ≤C ε sum_{e in fixed crossing neighborhood} ||X_e||. This follows from B_d=I+O(ε), |r/81-1|≤C ε, and uniform finite path counts. A finite-range Schur sum over all coarse links bounds the operator norm of that difference uniformly in volume. This does not assume a continuum gauge or a choice of gauge measure.

## 2. Tree restriction and the correct root

On the tree gauge where the fine infinitesimal field vanishes on *both* center-to-d side paths in their respective cells, the two tail contributions are genuinely zero in L_d. The surviving average is

    Q_center(U,A)(y,i) =
      (1/81) sum_d sum_{k=0}^2
        Ad_{transport(center,p_d) transport(center+d,straight_i^k)}
        X_{center+d+k i,i}.

This is precisely the centered analog of `gaugeAverage 3`, not the existing corner-rooted/tree formula as a definitional equality. At the flat background both transported factors are I. Without the tree restriction there is a nonzero coarse coboundary: if a_d=Σ_{e∈p_d} oriented X_e, then

    Xbar(y,i) = (1/81)sum_d line_d(A)
                  + (1/81)sum_d a_d(y) - (1/81)sum_d a_d(y+i).

Its last two terms are the difference of cell path potentials, not an arbitrary additional operator. This matters to the true derivative even for ε=0. A correct quadratic comparison either adopts the centered spanning tree for Step 07 (rerun the finite-cell coercive proof with that tree) or proves a quantitative equivariant change of cell tree, including the coarse coboundary. Merely replacing the corner by the center in the old theorem without checking this term is not valid.

## 3. Literal gluino normalization

At flat U, the 81 sites in each literal Step 06 gluino cell are disjoint, and the adjoint transports are I. The coarse-to-fine row has coefficient 1/9 on each site; the corner `gluinoAverage 3` at its single nonzero cell row is the transported mean with coefficient 1/81. Hence, after reindexing the same 81 sites and the coarse row,

    Q_Step06 = 9 Q_Step07     (flat);
    Q_Step06^* Q_Step06 = 81 Q_Step07^* Q_Step07.

Under sufficiently small fine plaquette curvature, on fermionLinks(U), the difference after comparing the cell frames by their finite root transporter is O(ε) in operator norm, by the finite elementary holonomy argument and fixed support. Multiplying a positive block quadratic term by 81 does not reduce the real-part gap; using the exact root transporter preserves adjoint norms. The difference between the actual block quadratic term and the rescaled transported reference is bounded by ||Q_act^*Q_act-Q_ref^*Q_ref|| ≤ (||Q_act||+||Q_ref||)||Q_act-Q_ref||=O(ε), uniformly in volume. This yields stability of the positive gap once the reference cells are literally aligned; the same regularity/decay machinery can then be applied with adjusted constants.

## 4. Next native proof

Formalize the transport derivative by induction on the literal path, the small loop comparison, and normalized quaternionic polar derivative. Then either generalize the tree-gap proof from `Cells` and `GaugeCells` to the actual centered spanning paths or use the explicit cell-tree change with its coarse gradient term. The Gaussian/Pfaffian integration and nonlinear effective-density Hessian/interaction estimates of Step 08 remain mathematical obligations after this finite bridge. Existing Step07 is a strong exact quadratic theorem; this is its physical-source alignment, not a new claim about the full RG step.
### Essential antiperiodic seam qualification
`gluinoAverage` in the literal Step 07 code uses `gluinoLink cut U`, including a minus sign at the cut. `blockGluino` in Step 06 uses adjoint transports without an explicit seam sign. The above flat equality is literal after choosing the antiperiodic seam **between** the aligned cells (no within-cell path crosses it). For arbitrary cut, the signs within a contractible cell form an exact Z2 coboundary, removable by a fixed site-diagonal ±1 rephasing and one coarse root phase; the associated same-seam transformation of D and coarse variables must be included. This is not an equality of un-rephased matrices at an arbitrary seam. The Step07 theorem is uniform in the cut, allowing the compatible seam reference; verify the actual paper seam convention and source covariance separately before using this as part of Step08. 

### Independent review and direct seam repair (15:57)
The independent exact `Transport`/`GaugeEnergy` audit accepts the derivative and factor-nine scope but identifies two geometric refinements. On a globally flat configuration with nontrivial toron holonomy the tail difference is a **covariant** coarse coboundary (prefix transports become identity only in a local flat frame or trivial global background). The actual centered gauge cells are `3y+{-1,0,1}^4`, distinct from the corner cells `3y+{0,1,2}^4`; the actual centered **gluino** cells are `3x+{0,1,2}^4`, the same site set as the corner gluino cells, with different root. The literal target antiperiodic cut floor(3N/2) is congruent 0 (N even) or 1 (N odd) modulo 3, hence it can be inside the aligned gluino cells. Merely moving the sign in D transforms the literal unsigned block Q as well; no paired equivalence is assumed.

There is a direct fix using the exact finite cell tree. In signed tree coordinates v_d=T_signed(d)ψ_d, the unsigned literal Q has (after local root holonomy alignment, error O(ε)) the form `(1/9) Σ_d s_d v_d`. Because the AP signs factor over the four ordered coordinate directions and each axis has three sites, each one-dimensional sum of signs is ±1 or ±3. Thus `|Σ_d s_d|≥1` uniformly for *every* cut. Write v_d=v_root+δ_d with δ_d the sum of covariant tree differences. Then

    ||v_root|| ≤ 9 ||Q ψ|| + Σ_d ||δ_d|| .

The finite tree path and Jensen/Cauchy bounds give a uniform Poincare inequality with the actual unsigned Step06 Q and the signed AP difference energy, independent of the cut and volume. Local root holonomy O(ε) perturbation can be absorbed. The existing gluino overlap real-part bound and difference bound then provide the genuine candidate gap even when the cut lies in the cell; this is stronger and cleaner than rephasing D alone. Independent reviewer ACCEPTs the derivative note and this direct same-sign cell argument; exact native formalization still required.
