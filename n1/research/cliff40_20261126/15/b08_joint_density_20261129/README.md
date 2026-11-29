# Joint density-contact Ward identity and surviving linked comparison

29 November 2026, America/New_York. Human operator: Li Botao.
Integration author: ChatGPT, GPT-6 Astra Pro, `/root`.
Scientific authors: `/root/joint_density_ward` and `/root/joint_signed_estimate`.
Separately tasked nonauthor internal AI reviewer: `/root/joint_density_acceptance`.
This is internal AI review, not external human refereeing or formal proof certification.

Task `cliff40-15`, [Issue 149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), original Wilson–Majorana B08.3.
Input [PR 217](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/217),
commit `0526b68bcbda5f14e04fa2bf17830ec7f1f7c818`,
tree `719fcfb630dc29118ee95f2e5df4770c7e7a2876`.
The separate [PR 218](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/218)
mass lane at `c8b274878f901690f7f3a9e6861bcdaba3c1fdf3` is not imported or modified.

**Result.** The two complete density contacts have an exact joint Ward identity in the original spinor frame and original physical-cut pairing. The boundary rows supply the complementary source, so their sum returns the original linked source exactly. This identity does not cancel the whole linked mark. The companion calculation follows the surviving spatial and temporal coefficient transports and tests their placement against the actual complete current. No signed smallness estimate or new scored leaf is claimed.

## 1. Original field family and normalization

Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{1}
\]

All original gauge links, all `6N^3` canonical modes and all `2^(6N^3)` occupations remain. Periodic gauge links, the antiperiodic fermion seam and the integrated temporal holonomy retain their original placement. The complete denominator is

\[
\boxed{
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
}
\tag{2}
\]

Both thermal arcs, both bond orientations, both original Majorana source orders and the one-half average of the two conjugate source placements are retained. The complete electric/magnetic interference remains in numerator and denominator.

## 2. The two contacts form one original Wilson source

The inherited complete canonical density is `F_m^can`; `c` and `(c^dagger)^T` are its full annihilator and creator columns. The matrices `B_m` and `A_can` are the original spatial Wilson and pairing matrices, with `B_m^T=B_m` and `A_can^T=-A_can`. Eliminating the inverse spatial matrix from the complete Gaussian conjugation gives

\[
\begin{aligned}
F_m^{\mathrm{can}}c
&=B_mcF_m^{\mathrm{can}}
+A_{\mathrm{can}}^\dagger F_m^{\mathrm{can}}(c^\dagger)^T,\\
(c^\dagger)^TF_m^{\mathrm{can}}
&=B_m^TF_m^{\mathrm{can}}(c^\dagger)^T
-A_{\mathrm{can}}cF_m^{\mathrm{can}}.
\end{aligned}
\tag{3}
\]

Here `v` below is the scalar spatial gauge weight. Assembling the two equations with the **original** coherent Majorana dictionary gives

\[
\boxed{
\begin{pmatrix}
\epsilon[vF_m^{\mathrm{can}},(c^\dagger)^T]\\
[c,vF_m^{\mathrm{can}}]
\end{pmatrix}_{\!a}
=-vF_m^{\mathrm{can}}\!\left[
\left(\left[B_m-I+\frac12\sum_i\gamma_i(T_i-T_i^\dagger)\right]\lambda\right)_a
\right].
}
\tag{4}
\]

The `T_i` in (4) are the original spatial adjoint shifts, distinct from the color generator `T_j` in the linked coefficient. The source map acts on the entire polynomial. All four original spinor outputs remain; the creator and annihilator pairing signs are not interchanged. The [Ward manuscript](ward/joint_density_contact_ward.md), equations (2)–(6), gives the full density, fixed Clifford frame and derivation.

The original Wilson operator satisfies

\[
\begin{aligned}
\left[B_m-I+\frac12\sum_i\gamma_i(T_i-T_i^\dagger)\right]\lambda
={}&D_W(m)\lambda-\lambda\\
&+\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda.
\end{aligned}
\tag{5}
\]

The temporal shifts in (5) are the actual covariant shifts, including the fermion seam sign. In the original separated Berezin pairing, the complete linked bosonic coefficient has zero fermion derivative and the opposite current has disjoint fermionic support. The full `D_W(m)lambda` term therefore vanishes there, without inverting `D_W` or dividing by a background Pfaffian.

This replaces the entire contact source in (4), inside that pairing, by

\[
\left(\lambda-
\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda\right)_a.
\tag{6}
\]

The linked gauge coefficient remains at the original marked strip. The neighboring gluinos are inserted at their actual boundary slices. All past and future spatial links are explicitly transported into the middle temporal frame before differences are taken. Equation (6) does not shift the whole marked current, change a thermal arc or put a boundary gluino into a middle-slice density.

The full magnetic complement stays in the same signed identity; its complete expression with the outgoing and incoming linked coefficient is [Ward equation (11)](ward/joint_density_contact_ward.md).

## 3. The boundary term prevents a false cancellation

The retained boundary rows obey

\[
\begin{pmatrix}
\epsilon(c^\dagger)^TvF_m^{\mathrm{can}}\\
vF_m^{\mathrm{can}}c
\end{pmatrix}_{\!a}
=vF_m^{\mathrm{can}}\!\left[
\left(\left[B_m+\frac12\sum_i\gamma_i(T_i-T_i^\dagger)\right]\lambda\right)_a
\right].
\tag{7}
\]

The same separated equation of motion replaces (7) by the complementary temporal-neighbor sum. Adding it to (6) gives exactly

\[
\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda
+\lambda-
\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda
=\lambda.
\tag{8}
\]

The original full linked coefficient and its factor `-1/2` are unchanged. Thus moving the two density contacts by the Ward identity alone returns the original mark. It gives no whole-term smallness.

The physical charge resolution from PR 217 remains valid: a charged intermediate state can contain spin three halves, and it is retained until the exact final physical return removes it. No intermediate physical restriction is inserted in (3)–(8).

A subsequent gauge derivative differentiates the linked coefficient, the Wilson-stencil coefficient and the full density. The density derivative contains the complete quadratic fermion force. Its product with the linear marked source and opposite complete current retains the original four-gluino contribution, as displayed in [Ward equation (12)](ward/joint_density_contact_ward.md).

## 4. The surviving coefficient comparison

The [companion calculation](comparison/transported_linked_coefficient.md), equation (3), moves the full spatial Wilson stencil onto the actual linked coefficient by periodic covariant summation. It retains its Wilson term, minus covariant divergence and plus covariant curl. The curl carries `gamma_0 gamma_i gamma_l`; the magnetic source carries `gamma_i gamma_l`. The original spinor readout and full density cannot be replaced by a scalar Clifford trace.

An exact test uses constant noncommuting original links

\[
U=W=V,\qquad
W_{x,1}=\frac{3I+4i\sigma_1}{5},\qquad
W_{x,2}=\frac{3I+4i\sigma_2}{5},\qquad W_{x,3}=I.
\tag{9}
\]

The linked coefficient and its covariant differences then vanish, while the complete four-leaf clover is

\[
F_{12}(W)=-\frac{288i}{625}\sigma_3=\frac{576}{625}T_3,
\qquad F_{13}(W)=F_{23}(W)=0.
\tag{10}
\]

Thus the contact-plus-magnetic source is not a pointwise zero. This says nothing about cancellation after physical integration or large `N`. It selects the integrated comparison that is pursued next in the companion manuscript, rather than another local cancellation ansatz.

Every magnetic clover leaf is transported by its complete four-edge ordered telescoping identity. Moving a central endpoint conjugation toward the external cut has **two** exact errors. In the inherited notation `mathcal O`, which here is the entire displayed linked coefficient times the original gluino, including its dependence on both external gauge configurations, those errors are

\[
\begin{aligned}
&(vF_m^{\mathrm{can}})^{1/2}[K,U_l]
vF_m^{\mathrm{can}}[\mathcal O]U_l^{-1}K
(vF_m^{\mathrm{can}})^{1/2}\\
&\quad+(vF_m^{\mathrm{can}})^{1/2}U_lK
vF_m^{\mathrm{can}}[\mathcal O][U_l^{-1},K]
(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{11}
\]

Here `U_l` is link multiplication. Its middle value is `W_l`; its exterior values are the actual `U_l,V_l`. The commutator kernels contain respectively `K(U,W)(W_l-U_l)` and `(W_l^{-1}-V_l^{-1})K(W,V)`. The [full formula and actual source](comparison/transported_linked_coefficient.md), equation (9), specify these factors before the original color trace and complete physical integration. Inverse transport retains its opposite order. Neither term in (11) is silently evaluated at the central link or identified with the whole physical mark.

The original positive-cut moments act on the already formed complete-current column in (2). The terms (11) still contain the full intervening source. Their signed sum with the Wilson, divergence and curl sources, magnetic complement and retained boundary source has not been placed under those moments. Bounding separate unmarked columns would introduce a different uncontrolled signal ratio. No such comparison is claimed.

## 5. Temporal comparison and its remaining product terms

The source difference in (6) contains both temporal differences:

\[
\lambda-\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda
=-\frac12(T_0+T_0^\dagger-2I)\lambda
+\frac12\gamma_0(T_0-T_0^\dagger)\lambda.
\tag{11a}
\]

The first-difference term in (11a) is retained. Examining a complete-current second difference does not estimate that term or identify the native source shift.

For a literal complete-current difference, the exact product rule is more explicit. The original `F_{mu nu}` is the complete clover curvature and `chi=chi^E+chi^B` is the inherited complete current. At the interior marked slice, with each neighboring field transported to `(x,t)`,

\[
\begin{aligned}
&\sum_x[\chi_a(x,t+1)-2\chi_a(x,t)+\chi_a(x,t-1)]\\
={}&\sum_{x,\mu<\nu,j}(\gamma_\mu\gamma_\nu)_{ab}
\Biggl[\Bigl(\operatorname{Ad}U_0(x,t)F_{\mu\nu}(x,t+1)
-2F_{\mu\nu}(x,t)\\
&\hspace{35mm}+\operatorname{Ad}U_0(x,t-1)^{-1}F_{\mu\nu}(x,t-1)\Bigr)^j
\lambda_b^j(x,t)\\
&\quad+\Bigl(\operatorname{Ad}U_0(x,t)F_{\mu\nu}(x,t+1)\Bigr)^j
\Bigl(\operatorname{Ad}U_0(x,t)\lambda(x,t+1)-\lambda(x,t)\Bigr)^j_b\\
&\quad+\Bigl(\operatorname{Ad}U_0(x,t-1)^{-1}F_{\mu\nu}(x,t-1)\Bigr)^j
\Bigl(\operatorname{Ad}U_0(x,t-1)^{-1}\lambda(x,t-1)-\lambda(x,t)\Bigr)^j_b
\Biggr].
\end{aligned}
\tag{12}
\]

Both neighboring-source product terms in (12) remain. The neighboring electric clovers also use their actual links at `t-2,t+2`. Replacing the original three-slice linked coefficient by this complete-current difference therefore leaves explicit curvature-coefficient and source-product mismatches. Adding and subtracting (12) is valid; deleting those mismatches is not.

Even the literal current difference has an additional quantitative requirement. In the inherited spectral representation of the positive physical transfer, let `lambda_r,lambda_s>0` be its eigenvalues and retain the complete matrix element of `T_chi^E+T_chi^B`. Its original-cut normalized second-difference pairing is exactly

\[
\frac{\displaystyle\sum_{a,r,s}
\lambda_r^{t-2}\lambda_s^{N-t-2}
\left|(T_{\chi_a^E}+T_{\chi_a^B})_{rs}\right|^2
\left(\frac{\lambda_r}{\lambda_s}+\frac{\lambda_s}{\lambda_r}-2\right)}
{N^3Z_Nc_2(t)}.
\tag{13}
\]

The original one-half average gives the same symmetric multiplier. Expanding it leaves the nonnegative thermal powers `(t-1,N-t-3)`, `(t-3,N-t-1)` and `(t-2,N-t-2)`; their minimum is at least nine. The established full-source Hilbert–Schmidt bounds therefore ensure finite traces without applying an inverse transfer to an arbitrary vector. No smallness estimate for the multiplier `lambda_r/lambda_s+lambda_s/lambda_r-2` is proved here from the existing first logarithmic energy moments. This identifies an unproved comparison, not an impossibility theorem. Equations (12)–(13) are analytic identities, not additional primary finite check groups.

## 6. Remaining original acceptance

The unresolved requirement is a signed bound for the surviving **whole** linked pairing, after the actual gauge integrations, relative to (2) at the prescribed `beta_N=4 log N`. No positive probability interpretation of the source-bearing functional is used. No independently bounded unmarked column, pure Gauss cancellation or isolated scalar subtraction is substituted for that estimate.

The exact source identity does not establish either original physical numerator sign or actual admissible masses or controlled residuals. The full interacting `N=36` integral was not executed. Under the unchanged acceptance,

\[
\boxed{\frac{1011}{25}+0=40.44},\qquad
40.45-40.44=\frac1{100}.
\tag{14}
\]

The requested hundredth is not a new scoring leaf. The ledger, criteria, weights and both assessments remain unchanged. The separately attributed review checks the new results at their proved scope.

## 7. Exact verification and separate review

Author executions passed **two plus three equals five new exact check groups**, using Python 3.12.14 and SymPy 1.14.0. Their single generated receipts are [the Ward receipt](ward/joint_density_contact_ward_checks.json) and [the comparison receipt](comparison/transported_linked_coefficient_checks.json).

| Group | Exact executed scope |
|---|---|
| Complete Gaussian contacts | All six canonical modes and 64 occupations; 24 Gaussian rows, 24 nonzero contact rows and four whole-spinor/boundary recombinations; both mass-cap endpoints and three noncommuting rational SU(2) links. |
| Original temporal source sewing | 96 ordered coherent/Fock comparisons, 192 separated Ward/neighbor equations, four antiperiodic seams and eight coincident contacts at periods 36 and 39; all 64 occupations on the declared one-site flat-spatial fixture. |
| Covariant linked coefficient | All 384 entries of the four-output, 96-source-variable identity on eight periodic sites, with symbolic affine mass dependence and both linked orientations. |
| Ordered clover transport | 384 face-transport comparisons including four clover leaves and their inverse paths on both slabs; exact static non-Abelian clover (10). |
| Complete ordered cut transport | 216 full 128-by-128 auxiliary-color/Fock block comparisons, all 64 occupations, all 12 Majorana source rows, both endpoint transport orientations and nontrivial dependence on both external configurations. |

The last fixture uses a complete positive paired Gaussian density. Its nonzero errors are uncontracted color/Fock errors; they are not asserted to give nonzero final physical signed expectations. Each finite check audits the stated algebra and source placement. None evaluates the original interacting gauge integral or proves a cutoff-uniform relative estimate.

The [separate nonauthor AI review](reviews/distinct_acceptance_review.md) assesses the analytic claims and records independent read-only replays of the final checkers. The optimized comparison checker caches identical complete Fock products; its mathematical comparisons and expected receipt are unchanged from the successful initial author execution. Reviewer and hosted replays add no new primary groups.

The [source registry](source_registry.json) pins 31 inherited scientific and acceptance inputs. The packet runner verifies their immutable bytes, the frozen packet, the review's seven scientific-file hashes and the append-only discussion boundary. It captures the declared receipt writes during replay, so it writes no repository files:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_joint_density_20261129/verify_packet.py --replay
```

Hosted execution results, exact submitted head and checkout provenance are recorded in the pull request after execution. Bookkeeping tests remain separate from these five finite mathematical groups and from scientific acceptance.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
