# Complete-source reconstruction for a heavy Wilson curvature repair

Research continuation for B08.3.3 and Issue 150. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root/halo_signed_comparison`. This note proves a full-source algebraic supplier and checks its exact placement against the current-normalized objective. It makes no scoring claim. The original signed gauge integral, Majorana orientation, all source degrees, all spinor outputs, and both antiperiodic temporal arcs remain.

## 1. A smooth repair on the full original field space

The original matrix is `D_W(-1/2)` from `current_and_ward.md`, equation (2). Its charge-conjugation multiple `C D_W(-1/2)` is skew. The fixed charge-conjugation matrix is unitary in the pinned conventions. The native covariant shifts include the antiperiodic seam.

At a site, sum the squared adjoint plaquette chord over every plaquette having at least one vertex within six graph links of that site. Denote this nonnegative scalar multiplication by `M`. It includes all six plaquette planes and all temporal plaquettes. For SU(2) its summand is the smooth polynomial

\[
\|I-\operatorname{Ad}U_p\|^2
=3-\operatorname{tr}_{\mathbf3}(\operatorname{Ad}U_p)
=4\left[1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2\right].
\tag{1}
\]

Here and below this scalar multiplies every original spin and color entry. It is not a restriction of the field space.

The full expansion in `Gap.lean`, `lap_pair_err`, `cross_bound`, and `gap`, has six paired-direction groups. The first error in each group expands into eight shifted elementary commutators with coefficient magnitude `1/4`, hence total two. Each of the other three errors expands into four such commutators with coefficient magnitude `1/4`, hence total one. Their total coefficient magnitude is thirty. A left or right surrounding word has length at most one; the elementary commutator has length two. Consequently the associated plaquette lies within the declared six-link neighborhood of its input site, also for inverse shifts and seam-crossing words. For this operator estimate, let `psi` be an arbitrary complex test spinor on the complete site-spin-color space. Unitarity of all surrounding transports gives

\[
\left|\langle\psi,\text{complete error}\,\psi\rangle\right|
\le30\|\psi\|\langle\psi,M\psi\rangle^{1/2}
\le\tfrac14\|\psi\|^2+900\langle\psi,M\psi\rangle.
\tag{2}
\]

The paired squares in the donor expansion remain nonnegative. Therefore

\[
D_W(-1)^\dagger D_W(-1)\succeq\tfrac34I-900M.
\tag{3}
\]

Applying the exact Young bound with coefficient `1/sqrt(3)` to `D_W(-1/2)=D_W(-1)+I/2` gives

\[
D_W(-1/2)^\dagger D_W(-1/2)
\succeq
\left(1-\tfrac{\sqrt3}{2}\right)I
-900\left(1-\tfrac1{\sqrt3}\right)M.
\tag{4}
\]

Thus the full smooth positive repair

\[
V=900\left(1-\tfrac1{\sqrt3}\right)M
\tag{5}
\]

gives a uniform squared gap `1-sqrt(3)/2`, for every original gauge background. The curvature does not have to be small.

For completeness, at `N>=36` the number of plaquettes in a fixed plane appearing in `M(x)` is exactly

\[
4\left[\binom{10}{4}+2\binom94+\binom84\right]=2128.
\tag{6}
\]

Indeed, the two coordinates in the plaquette plane have two nearest positions each and generating series `2/(1-z)`. The remaining two coordinates have series `(1+z)/(1-z)`. Summing graph radii through six gives the coefficient of `z^6` in `4(1+z)^2/(1-z)^5`. The six planes and the maximum chord squared four give `0<=M<=51072`.

### A repair vanishing on uniformly small local curvature

Set the threshold to `tau=(1/120)^2`. Choose a smooth scalar function with values in `[0,1]`, zero for arguments at most `tau/2` and one for arguments at least `tau`. Calling that scalar function `b`, the alternative

\[
V=900\left(1-\tfrac1{\sqrt3}\right)M b(M)
\tag{7}
\]

satisfies

\[
D_W^\dagger D_W+V
\succeq
\left[1-\tfrac{\sqrt3}{2}-\tfrac1{16}\left(1-\tfrac1{\sqrt3}\right)\right]I
\succ\tfrac12\left(1-\tfrac{\sqrt3}{2}\right)I.
\tag{8}
\]

This uses `0<=M-Mb(M)<=tau`. The strict final inequality is equivalent to `7 sqrt(3)>11`, whose square is `147>121`. If domination of `60(1-1/sqrt(3))` on every old bad-plaquette halo is also wanted, add `60(1-1/sqrt(3))b(M)` to (7); it only improves (8). Both versions retain the complete original field and vanish where `M<=tau/2`.

## 2. Full matrices used only in the source identity

Write `A=C D_W(-1/2)` inside this algebraic calculation. For either repair above, define the following full auxiliary matrices; none is a new physical field or source law:

\[
\begin{aligned}
Q&=(A^\dagger A+V)^{-1}A^\dagger,\\
L&=I-QA=(A^\dagger A+V)^{-1}V,\\
K&=Q-Q^T+QAQ^T=Q-LQ^T.
\end{aligned}
\tag{9}
\]

The transpose in (9) is the ordinary transpose required by the original Grassmann pairing, not Hermitian adjunction. In particular `K^T=-K` exactly.

The bounds in (4) imply, for (5),

\[
\|Q\|<4,\qquad \|D_W(-1/2)\|\le\tfrac{15}{2},
\qquad\|L\|<31,\qquad\|K\|<128.
\tag{10}
\]

To check the first bound, writing the positive inverse in (9) on both sides of `A^dagger A` shows `QQ^dagger<16I`. Each complete directional hopping combination has norm one, hence the second bound is `7/2+4`. The last two follow from `L=I-QA` and `K=Q-LQ^T`. These estimates have no volume factor or large-curvature factor. For (7), the weaker but still uniform bounds `||Q||<6`, `||L||<46`, `||K||<282` follow from (8).

The principal all-source identity below actually holds for every full matrix `Q`, with the last two definitions in (9). The positive repair makes its chosen coefficients everywhere smooth and bounded; it is not needed to justify continuation of the Berezin algebra through a zero Pfaffian.

## 3. Entire generating identity, with the original odd-source sign

Use the original oriented measure `d_C lambda=d lambda/Pf(C)`. Put all external odd sources on the left, as required by the original Ward source convention. Define its complete, unnormalized generating polynomial by

\[
\mathcal Z_U(\eta)=
\int d_C\lambda\,
\exp\!\left[-\tfrac12\lambda^TA\lambda+\eta^T\lambda\right].
\tag{11}
\]

When `A` is invertible, the convention in the original Berezin equation (13) gives

\[
\mathcal Z_U(\eta)
=\frac{\operatorname{Pf}A}{\operatorname{Pf}C}
\exp\!\left[-\tfrac12\eta^TA^{-1}\eta\right].
\tag{12}
\]

The minus sign is necessary: the coefficient of two left external sources is minus the ordered two-Majorana coefficient.

Direct multiplication, retaining every full matrix, gives

\[
A^{-1}=K+LA^{-1}L^T.
\tag{13}
\]

Indeed `L^T=I+AQ^T`; expanding `LA^{-1}L^T` yields `A^{-1}+Q^T-Q-QAQ^T`. Equations (12)-(13) prove

\[
\boxed{\quad
\mathcal Z_U(\eta)
=\exp\!\left[-\tfrac12\eta^TK\eta\right]
\mathcal Z_U(L^T\eta).
\quad}
\tag{14}
\]

Each coefficient in (14) is polynomial in the entries of the skew matrix `A` and the arbitrary matrix `Q`. The identity holds for every invertible skew `A`, so it holds identically for every skew `A`, including every kernel dimension. This argument does not assume that a singular original Wilson configuration can be deformed through nonsingular gauge configurations. It does not divide any actual coefficient by its Pfaffian. The normalization `1/Pf(C)` is unchanged on both sides.

For any list of the original gauge-dependent source rows, substitute the corresponding linear combination of external sources in (14). Thus each uncontracted source row is changed to its full row times `L`; every pair selected for contraction contributes its skew `K` pairing. No row is removed without its exact contact.

For a source list of length `2k`, take any even subset of positions, pair it with its complete Pfaffian `K` contraction, and retain the full original cofactor of all unpaired `L`-transformed rows. The sign is the sign of the permutation placing the selected positions first, both lists in their original order. If the selected positions are `i_1<...<i_(2j)`, that sign is

\[
(-1)^{\sum_{r=1}^{2j}i_r-j(2j+1)}.
\tag{15}
\]

The empty subset gives the complete cofactor with every row transformed; the full subset gives the vacuum Pfaffian times its complete contraction. This is an identity of undivided cofactors, not a Gaussian replacement of the signed theory.

### The cubic insertion and its external current

For clarity, let `P(F_1,...,F_4)` denote the unnormalized original ordered four-source cofactor at this one fixed gauge background, and write `K_ij=F_i K F_j^T`. The four-source coefficient of (14) is exactly

\[
\begin{aligned}
P(F_1,F_2,F_3,F_4)={}&
(K_{12}K_{34}-K_{13}K_{24}+K_{14}K_{23})P()\\
&+K_{12}P(F_3L,F_4L)-K_{13}P(F_2L,F_4L)
 +K_{14}P(F_2L,F_3L)\\
&+K_{23}P(F_1L,F_4L)-K_{24}P(F_1L,F_3L)
 +K_{34}P(F_1L,F_2L)\\
&+P(F_1L,F_2L,F_3L,F_4L).
\end{aligned}
\tag{16}
\]

The original point-split cubic term in `current_and_ward.md`, equations (18)-(19), is a finite linear combination of these ordered four-source coefficients after multiplication by the complete external current. Hence all three vacuum pairings, all six two-source terms, and the complete four-source term remain. No coincident Fierz deletion or source-degree truncation is used. All original spinor coefficients remain outside these exact row pairings.

The two-source case is `P(F_1,F_2)=K_12 P()+P(F_1L,F_2L)`. Its `K` term is generally nonlocal in time. It cannot be discarded merely because the original local Ward contact is separated from `t=N/3`.

## 4. Every differentiated coefficient remains

For an original even link derivative `X`, the unnormalized fixed-gauge Berezin integral obeys, for every complete ordered polynomial,

\[
X\int d_C\lambda\,e^{-\lambda^TA\lambda/2}O
=\int d_C\lambda\,e^{-\lambda^TA\lambda/2}
\left[XO-\tfrac12\lambda^T(XA)\lambda\,O\right].
\tag{17}
\]

The source and curvature coefficients in `XO` are differentiated in full. On including the original Wilson gauge weight, its ordinary gauge-force derivative is retained as well.

Differentiating (9) is everywhere legitimate. With the inverse in that display understood literally, its derivative is

\[
X(A^\dagger A+V)^{-1}
=-(A^\dagger A+V)^{-1}
\left[(XA)^\dagger A+A^\dagger(XA)+XV\right]
(A^\dagger A+V)^{-1}.
\tag{18}
\]

The resulting exact identities are

\[
\begin{aligned}
XL&=-(XQ)A-Q(XA),\\
XK&=XQ-(XQ)^T+(XQ)AQ^T+Q(XA)Q^T+QA(XQ)^T,\\
X(FL)&=(XF)L+F(XL),\\
X(F_iKF_j^T)&=(XF_i)KF_j^T+F_i(XK)F_j^T+F_iK(XF_j)^T.
\end{aligned}
\tag{19}
\]

Apply (17) to both sides of every coefficient of (14), using (18)-(19). This retains the derivative of the original Gaussian density, each original source row, the repair coefficients, and every contact. It therefore applies to the differentiated-density and cubic source terms in the complete canonical Ward map. Passing that unchanged full polynomial through the already established canonical source map preserves this equality; products of normalized canonical linear sources must not be substituted for the full polynomial, because the original coincident contacts then change.

## 5. Why this does not yet become a small multiplier at the current cut

The available positive current form is a norm of the original complete column `T^((t-2)/2) T_Phi T^((N-t-2)/2)`, divided by its own original squared norm. The known curvature bound applies to a scalar gauge multiplier at that reflected potential-centered cut.

In (14)-(16), `L` acts on the underlying Majorana row before the complete source map. Its inverse in (9) depends on all four-dimensional links. It contains all temporal plaquettes and spreads a source across temporal cuts. The quadratic form involving a row and `V` at that stage is an insertion in the fermionic row indices; it is not scalar multiplication by `V` on an already propagated complete current column. The difference remains even if the spatial scalar multiplier estimate is arbitrarily small. The proved spatial current estimate controls the 1680 plaquettes in the three-dimensional radius-six neighborhood on one fixed cut. The four-dimensional sum `M` also contains spatial-orientation plaquettes at other times; these require a comparison of cuts in addition to the separate missing estimate for temporal-orientation plaquettes.

The companion `smooth_repair_long_arc.md` proves this explicitly in original field configurations: for the full everywhere-positive repair (5), `||L||` can tend to zero while the complete separated `L`-cofactor remains at least one half of the original current cofactor. The two antiperiodic images are retained. The repair (7), vanishing below a curvature threshold, avoids that particular smooth-field example. To use it, the unpaid estimate is the transport of its surviving full row coefficients and contacts to the actual current cut with their conditional signed normalization. The scalar current halo bound alone does not perform this transport.

The inverses in (9), and the smooth threshold in (7), also make the individual reconstructed gauge coefficients nonpolynomial. The finite linkwise polynomial degree of an original undivided cofactor therefore does not transfer unchanged to each reconstructed term. A use of the existing absolute cofactor tail must retain its original polynomial envelope and explicitly bound these complete additional coefficients. This is independent of the exact, finite fermionic source-degree identity proved here.

## Verification and immutable sources

`verify_complete_source_repair.py` computes the complete Grassmann generating polynomial, with left external sources, in nine real rational fixtures having two, four, and six original Majorana variables and every even rank, followed by two genuinely complex rational fixtures. The complex fixtures use Hermitian adjunction in `A^dagger A` and its derivative, ordinary transpose in the contact, noncommuting `Q`, and complex source rows; they distinguish these two operations. The program checks (14) at nonzero and zero Pfaffians, all source coefficients, and the full derivative with simultaneous variations of the skew density, positive repair, and every source row. It also checks the rational geometry, symbolic partial fraction and spin coefficient derivative, periodic flux at every plaquette including its corner, and an exact both-image spinor norm comparison with `exp(E_v)=9/4`, `v=7/72`, `N=1080`. These finite algebra checks do not stand in for the all-dimension proof or an interacting gauge integral.

Distinct internal agent `/root/halo_source_transport` independently reviewed Sections 2-4, including the two-variable odd-source sign, all nine contracted four-source terms, every differentiated matrix term, and polynomial continuation with arbitrary `Q`. It found no algebraic issue and explicitly did not infer a source-to-cut comparison.

- Original Wilson action, full currents, Berezin contacts, point-split cubic term, and odd-source convention: `n1/research/stage30_20261124/wilson/ward/current_and_ward.md`, commit `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
- Primary November complete Wilson expansion: `yang-mills-group/OpenAI-chiral-20261115`, commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`, `YM/CF/Operator/Gap.lean`, blob `db71bd3e8cf38dc64154e75552717e434acbc64d`; `YM/CF/Lattice/Frame.lean`, blob `e422816d1e2a14c432510e05d4921517252b0fbc`. Both files were independently fetched and read for (2)-(4).
- Native heavy-mass and full-source normalization: `n1/research/november_b08_ward_sign_20261202/heavy_admissible_supplier.md`, commit `2c176c5f0366f673052eabea30a6cc0397d39f59`, blob `3395fa2771eaea6160afb00b53dac63b8bf98953`.
- Complete source-plane current form and its operator-placement boundary: same directory and commit, `negative_mass_source_plane_coercivity.md`, blob `2a8f3caa952f006a14ecb0e413dc485b4f856846`.
- Complete canonical ordered score/density residual: `n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md`, commit `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, blob `3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7`.

The smooth 900-weight repair was obtained by the coordinating `/root` and independently checked here against the primary source. The all-source factorization, complete derivative check, and long-arc fixture were derived by `/root/halo_signed_comparison`. No formal-proof-assistant build, outside review, or criterion completion is claimed.
