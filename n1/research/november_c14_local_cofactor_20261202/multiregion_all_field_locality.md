# Complete multiple-region source locality on every original gauge history

## Domain, provenance and new statement

Wilson–Majorana C14/C18, continuing PR #291 after `f9b86c00db02c463a7e0a8752ebb57c4b0ba2754`. Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, `/root/ward_mass`. The already published `multiregion_cofactor_bound.md` and its verifier are frozen.

Keep the original thermal regulator and the **fixed-negative-mass** interval

\[
3\mid N,\qquad N\ge36,\qquad \beta=4\log N,\qquad
m=-d,\qquad0<d_0\le d\le1/2592.
\tag{1}
\]

The lower endpoint `d_0` is fixed and positive. The regular reference, its original Pfaffian orientation and its uniform gap are the ones in [the sparse Wilson–Majorana elimination](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/sparse_wilson_majorana_endpoint.md), at the immutable PR #268 commit `34fc34ff52a87cc1167109fe04b976ed222040a9`. All PR #268 inputs here retain their status as pinned unmerged supplier premises; this packet does not certify that whole PR.

The immediate antecedent is [saturated_odd_source_locality.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/saturated_odd_source_locality.md), whose all-field theorem treats two odd source regions. The [clipped-source theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_clipped_source_locality.md) already uses multiple-region parity with a different positive weight. The result below applies that parity argument to the **regular reference's complete analytic source border**, keeps its damping factor, and provides explicit constants and the exact original signed-normalization conversion. It does not change to the clipped law.

For `2r` original ordered elementary gluino rows, partition their supports into disjoint regions at mutual periodic graph distance at least `L>0`. Suppose exactly `2h` regions contain odd numbers of rows. Let `R` be the full row matrix, `p_R` its undivided charge-normalized source coefficient, and `p_*` the regular reference vacuum. With the same reduced matrix `D` as the antecedent, the result is

\[
\boxed{
|p_R|
\le |p_*|\exp\!\left[-\frac7{64}\operatorname{Tr}(D^\dagger D)\right]
\left(\frac{20}{g}\right)^r
\sqrt{\det(RR^\dagger)}
\exp[-\theta\alpha hL],
\quad
\alpha=\log(1+g/64),\quad
\theta=\frac{\log(5/4)}{\log(5/2)}.}
\tag{2}
\]

Here `g` is any uniform lower singular bound for the regular matrix with `0<g<=1`. The cited curvature reference supplies `g=d/[4(10+V_max)]`; the uniform choice on the whole interval is `d_0/[4(10+V_max)]`. The operator norm and nuclear norm below have their usual finite-matrix meanings. No restriction on the active-set geometry is assumed in (2), and the original physical Pfaffian may vanish. The constants in (2) are explicit for every source degree; there is no hidden source-count constant.

## 1. Exact analytic family, with all regular contacts

Use the inherited matrices

\[
H=\gamma_5D_m,\qquad G=H+iJJ^\dagger,\qquad
A_*=C\gamma_5G,\qquad B=iC\gamma_5,
\]

where the real site inclusion `J` carries the complete twelve-component mask at every active site. The symbol `D` below denotes the reduced active contraction, distinct from the Wilson matrix `D_m`:

\[
D=iJ^\dagger G^{-1}J,\qquad
K(z)=-(I-zD)B^{-1},\qquad
u=J^TA_*^{-1}R^T,\qquad F=RA_*^{-1}R^T.
\tag{3}
\]

The full source function is the entire function

\[
f(z)=\exp\!\left[\frac{z-1}{2}\operatorname{Tr}D\right]
\frac{\operatorname{Pf}\begin{pmatrix}K(z)&u\\-u^T&F\end{pmatrix}}
     {\operatorname{Pf}K(0)}.
\tag{4}
\]

The exact bordered shear in the cited sparse-source proof gives

\[
f(1)=p_R/p_*.
\tag{5}
\]

The regular block `F` in (4) is retained throughout. It contains the complete regular source contractions, including those within a region. The nonlinear prefactor in (4) is an analytic device whose value is one at the physical endpoint. Neither the original gauge measure nor the final source polynomial is changed.

The identity `G-G^dagger=2iJJ^dagger` gives

\[
-\operatorname{Im}G^{-1}
=G^{-1}JJ^\dagger G^{-\dagger}
=G^{-\dagger}JJ^\dagger G^{-1}.
\]

Therefore

\[
\|G^{-1}J\|,\ \|J^\dagger G^{-1}\|\le g^{-1/2},\qquad
D^\dagger D=DD^\dagger=\operatorname{Re}D,\qquad
(I-2D)^\dagger(I-2D)=I.
\tag{6}
\]

Thus `D` is normal, its eigenvalues satisfy `Re q=|q|^2<=1`, and `K(0)` is unitary skew. Each eigenvalue of `D` has even multiplicity: the identity

\[
\left[\frac{\operatorname{Pf}K(z)}{\operatorname{Pf}K(0)}\right]^2
=\det(I-zD)
\]

forces even multiplicity for every nonzero eigenvalue, and the even dimension gives the same conclusion for zero. With one eigenvalue `q_j` per pair,

\[
\frac{\operatorname{Pf}K(z)}{\operatorname{Pf}K(0)}
=\prod_j(1-zq_j),\qquad
S=\sum_j|q_j|^2=\tfrac12\operatorname{Tr}(D^\dagger D).
\tag{7}
\]

The orientation is fixed by the value one at zero. Empty active matrices obey these formulas with empty products one.

## 2. The outer circle and singular source saturation

Rows with linear dependence give `p_R=0` by exterior alternation. Otherwise orthonormalize the rows separately within each region. Disjoint supports make the resulting full row matrix orthonormal. Restoring the original rows multiplies the absolute result by `sqrt(det(RR^dagger))`; no source is omitted.

For the orthonormal rows, (6) gives `||u||<=g^(-1/2)` and `||F||<=g^(-1)`. In an active border with `2j` columns, its magnitude is at most their exterior volume times the product of the largest `dim(K)/2-j` paired singular values of `K(z)`. This follows by a unitary congruence adapted to the column span and the determinant bound for the complementary compression; it includes singular matrices and vanishes when there are too many independent columns.

On `|z|<=5/4`, using `log|1-w|<=-Re w+|w|^2/2`, every omitted list of `j` pairs obeys

\[
\left|e^{(z-1)\operatorname{Tr}D/2}\right|
\prod_{a\ \mathrm{retained}}|1-zq_a|
\le\exp\left[-\frac7{32}S+\frac54j\right].
\tag{8}
\]

Expand (4) over all even subsets of the source slots attached to active columns. A size-`2j` subset costs at most `g^(-j)` for its active exterior volume and `g^(-(r-j))` for the remaining regular Pfaffian. There are at most `2^(2r)=4^r` subsets. Hence

\[
|f(z)|\le
\left(\frac{4e^{5/4}}{g}\right)^r
\exp\left[-\frac7{32}S\right],\qquad |z|\le5/4.
\tag{9}
\]

Every regular pairing and every saturated active coefficient occurs in this expansion. No inverse of the physical active matrix `K(1)` is used.

## 3. An explicit inner covariance bound

Let the distance weight be `T(x)=exp(alpha dist(x,A))` for any union `A` of source supports. It commutes with the sitewise charge and mask. The eight nearest-neighbor Wilson hops give

\[
TGT^{-1}=G+E,\qquad
\|E\|\le8(e^\alpha-1)=g/8.
\]

The resolvent identity and (6) imply

\[
\|(G+E)^{-1}\|\le\frac8{7g},\qquad
\|(G+E)^{-1}J\|,\ \|J^\dagger(G+E)^{-1}\|
\le\frac8{7\sqrt g},
\]

\[
\|TDT^{-1}-D\|
\le\frac8{7\sqrt g}\frac g8\frac1{\sqrt g}=\frac17.
\tag{10}
\]

The antiperiodic signs have modulus one and are retained in this estimate. Since `||D||<=1`, on `|z|<=1/2` the weighted inverse of `I-zD` has norm at most

\[
\frac1{1-(1/2)(1+1/7)}=\frac73.
\]

On this inner disk `K(z)` is invertible. The exact full source covariance in its Schur formula is

\[
R\left[A_*^{-1}-A_*^{-1}J K(z)^{-1}J^T A_*^{-1}\right]R^T.
\tag{11}
\]

At zero distance weight the full lattice matrix inside brackets has norm at most

\[
g^{-1}+g^{-1/2}\,2\,g^{-1/2}=3/g.
\tag{12}
\]

After distance weighting its norm is at most

\[
\frac8{7g}+\frac8{7\sqrt g}\frac73\frac8{7\sqrt g}
=\frac{88}{21g}.
\tag{13}
\]

The onsite unitary charge factors in `K(z)^(-1)=-B(I-zD)^(-1)` do not change these bounds. Consequently the block of (11) between any two unions of distinct source regions has norm at most `(88/(21g)) exp(-alpha L)` when the unions are disjoint. This statement uses the full covariance, including the regular contact contribution in (11).

## 4. All odd regions and the factor `h`

Write `F_z` for (11), and `F_z^0` for its region-diagonal part. The norm of the latter is at most `3/g`. Assign each region independently to either side of a bipartition with probability one half. Every ordered pair of distinct regions lies on the first and second sides with probability one quarter. Thus the off-diagonal matrix is exactly four times the average of its first-to-second rectangular blocks. The collective bound (13) gives

\[
\|F_z-F_z^0\|\le\frac{352}{21g}e^{-\alpha L}.
\tag{14}
\]

This finite sign average is an identity for a fixed covariance matrix, not a probabilistic assumption about gauge fields or active sites.

For fixed `z` in the inner disk consider

\[
\operatorname{Pf}\bigl(F_z^0+w(F_z-F_z^0)\bigr).
\]

Every perfect matching has at least `h` cross-region edges: each of the `2h` odd groups needs an odd number of outgoing edges, and an edge meets at most two odd groups. The polynomial therefore has a zero of order at least `h` at `w=0`. All same-region contacts are included in `F_z^0`. Cross-region regular contacts and active propagation are both included in `F_z-F_z^0`.

On the circle `|w|=exp(alpha L)`, (12)–(14) give

\[
\|F_z^0+w(F_z-F_z^0)\|
\le\frac3g+\frac{352}{21g}=\frac{415}{21g}.
\]

The Pfaffian of a `2r`-dimensional skew matrix of norm at most this number has magnitude at most its `r`-th power. Divide the polynomial by `w^h` and apply the maximum principle at `w=1`. Multiplying by the inner vacuum factor, bounded by the `j=0` case of (8), yields

\[
|f(z)|\le
\left(\frac{415}{21g}\right)^r
\exp\left[-\alpha hL-\frac7{32}S\right],
\qquad |z|\le1/2.
\tag{15}
\]

Hadamard's three-circle inequality at radii `1/2`, `1`, `5/4` gives inner weight

\[
\theta=\frac{\log(5/4)}{\log(5/2)}.
\]

Both constants in (9) and (15) are smaller than `20/g`: `415<420`, while `e<3<(4/3)^4` gives `e^(1/4)<4/3` and hence `4e^(5/4)<16`. For the first inequality, the exponential series and `n!>=2^(n-1)` for `n>=2`, with a strict inequality at `n=3`, give `e<1+1+sum_(n>=2)2^(-(n-1))=3`. Their weighted geometric mean is therefore bounded by `20/g`. Applying (5), restoring the complete Gram volume, and substituting `S=Tr(D^dagger D)/2` proves (2). Zeros of the analytic function are allowed throughout.

## 5. Integration on the actual reference and signed physical laws

Keep the same original Wilson gauge action and define exactly the reference partitions already used in the antecedent:

\[
Z_* =\int e^{-\beta E}|p_*|\,dU,\qquad
Z_{7/32}=\int e^{-\beta E}|p_*|
       e^{-7\operatorname{Tr}(D^\dagger D)/64}\,dU.
\tag{16}
\]

If the Gram volume of the original rows is bounded by `G_R`, integration of the **absolute undivided original coefficient** gives

\[
\boxed{
\frac1{Z_*}\int e^{-\beta E}|p_R|\,dU
\le\frac{Z_{7/32}}{Z_*}
     \left(\frac{20}{g}\right)^rG_R e^{-\theta\alpha hL}.}
\tag{17}
\]

No active-component probability or independence estimate is needed. It is also permissible to retain the field-dependent Gram volume inside the expectation under the damped positive reference instead of taking `G_R`.

Let `Z_N` denote the original signed physical partition. Its positivity on (1) is the positive physical transfer trace, with the exact comparison

\[
Z_N(-d)\ge(1-d)^{6N^4} Z_N(0)>0
\]

from [signed_mass_transfer_boundary.md, equations (4)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md). Thus the exact physical conversion is

\[
\boxed{
\frac1{Z_N}\int e^{-\beta E}|p_R|\,dU
\le\frac{Z_{7/32}}{Z_N}
     \left(\frac{20}{g}\right)^rG_R e^{-\theta\alpha hL}.}
\tag{18}
\]

For two **independent** histories with original source lists `R_1,R_2`, their row counts `2r_1,2r_2`, odd-region counts `2h_1,2h_2`, and separations `L_1,L_2`, Fubini and (18) give

\[
\frac1{Z_N^2}\iint e^{-\beta E(U)-\beta E(V)}
             |p_{R_1}(U)p_{R_2}(V)|\,dU\,dV
\le
\left(\frac{Z_{7/32}}{Z_N}\right)^2
\left(\frac{20}{g}\right)^{r_1+r_2}
G_{R_1}G_{R_2}
e^{-\theta\alpha(h_1L_1+h_2L_2)}.
\tag{19}
\]

Each term of the original Ward determinant retains this independent-history form and its original sign. An absolute upper bound does not assign its sign. The fixed-slice Ward case has one odd source region at each slice in each history, so `h_1=h_2=1`; (19) then reproduces the earlier exponent, with explicit constants. The new gain is for complete higher source words with more odd regions. The theorem covers slice-supported rows as well as local or smeared rows; it does not assume four-dimensional broad smearing.

## 6. Remaining physical normalization and acceptance

The exact factor `Z_(7/32)/Z_N` in (18)–(19) is essential. The pinned [curvature_reference_normalization_cost.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/curvature_reference_normalization_cost.md) proves a growing normalization cost at the fixed negative endpoint. This packet supplies no compensating upper bound for that ratio at the physical Ward signal scale. It also does not extend the fixed `d_0` constants to a mass tending to zero.

Accordingly (17) is an integrated improvement for the actual regular-reference measure and (18) is its exact signed-physical conversion with the full unpaid factor displayed. It does not prove an interacting Ward root, the negative endpoint, an admissible common RG trajectory, or completion of C14/C18. No score change is requested.

The source manifest records all inspected immutable blobs. The rational verifier checks the explicit constants, complete active borders including singular endpoints, complete regular contacts, higher odd-region onset, the finite bipartition identity, and the exact two-history factorization. Those finite checks support the displayed identities; the all-field bounds are the analytic proof above. No Haar integration or Lean build is claimed.
