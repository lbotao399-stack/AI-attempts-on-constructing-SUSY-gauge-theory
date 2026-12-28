# Physical rough-sector costs, local normalization, and exact copies

Authors: OpenAI ChatGPT, GPT-6 Astra Pro, `/root`,
`/root/posterior_route`, `/root/physical_lower`. Operator: Shaoyang Guo.
Input main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`; PR #249
`2a303587ee6011021006905c0d2c222cb59a3f65`. Existing #142 owner unchanged.

## 1. The same physical conditional law throughout

Use the exact normalized law of
`w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md`
(1)--(5), on its stated positive-body domain:

\[
 d\mu_V(U,t)=\rho_k(U)f_k(U)\,
 S.\mathrm{likelihood}(U,t)\,
 S.\mathrm{noise}_{\beta}(S.\mathrm{prediction}(U,t),V)\,dU,
 \quad Z(V)=\sum_t\int d\mu_V=\rho_{k-1}(V)>0,
 \quad d\nu_V=d\mu_V/Z(V).                                      \tag{1}
\]

Every probability below includes the real tag sum and this denominator.
In particular `p_E=mu_V(E)/Z(V)` is not a bare Gaussian warning probability.
All hard events are fixed measurable events; no boundary of a flag is
differentiated. Auxiliary Gaussian flags first need an exact enlarged
law with (1) as marginal. Extra coarse-field dependence of that lift
would also require its extra scores in any derivative statement.

Retain the complete original coefficient norm
`sum_(I,A,alpha) h^|I| rho^(A+alpha) |F_(I,A,alpha)|`, all Majorana
coordinates and original odd/commuting sources, contacts and saturation.
For a complete amplitude define

\[
 M_E(F;V)=Z(V)^{-1}\sum_t\int_E |F(U,t)|_{h,\rho}\,d\mu_V.
                                                                  \tag{2}
\]

The local kernel theorem below retains the original `StepData` and
`Branches` hypotheses and applies to any positive incoming body.
The explicit physical Pfaffian/contact results specialize to the same
all-compact first input as #249: `W_k=0`, raw centered ratio three,
`|m|<=1/108`, original thermal seam, all twelve spin/color components,
original local odd-source rows `F=I`, and physical factors `3,sqrt(3)`.
The gauge integration is still interacting. No later effective input or
signed body is admitted by this specialization.

The imported all-compact theorem is
`w2_fermion_block/uniform_block/gap_decay_and_calendar.md` (5),(10);
positivity and the full physical source identity are in its
`body_soul/reality_and_complete_sources.md` and the normalized-conditional
source above. The finite-rank comparison is
`conditional_measure/determinant_gauge/local_pfaffian_reweight_and_invoice.md`
(1)--(12). These are inherited inputs, not new results claimed here.

## 2. Local comparison of the actual, tag-summed October kernel

The exact October source is
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
`YM/RG/Block.lean` defines the actual site/bond tag products, prediction,
noise and density; `YM/RG/Measurable.lean` proves the normalized tag sums.
`YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Reach.lean`,
`Emblems.frames_agree` and `Emblems.choices`, prove the needed locality
on both minimizing and rough branches. Exact blobs are in provenance.json.
These source declarations are read inputs; no new Lean theorem is claimed.

Put `c=beta*S.kernel.penalty>=0`, `z=S.penaltyZ(beta)>0`,
`r_pred=predReach(S.patch)`. Suppose U and U' differ only on a finite
set D of positive fine links. Use the source's periodic coarse separation:

\[
 A_D=\{x:\exists e\in D,\ \mathrm{sep}(x,\mathrm{parent}(e.\mathrm{origin}))
                 \le r_{\rm pred}\},
\quad
 B_D=\{b:\exists e\in D,\ \mathrm{sep}(b.\mathrm{origin},
       \mathrm{parent}(e.\mathrm{origin}))\le r_{\rm pred}+1\}.       \tag{3}
\]

Every coarse bond incident to A_D belongs to B_D. The source's
`AgreeNear` uses the parent of the positive fine-edge origin, exactly as
in (3); crossing edges have not been discarded.

For site tags s write `a_x(U,s_x)=frameMass_x(U,s_x)`. First sum each
bond tag with the two endpoint site tags held fixed:

\[
 J_b(U,s_x,s_y;V)=\sum_r \mathrm{predictorMass}_b(U,s_x,s_y,r)
       z^{-1}e^{-c\,\mathrm{price}(V_b\mathrm{prediction}_b^{-1})}.
\]

Because the actual predictor masses sum to one, and `0<=price<=2`,

\[
 z^{-1}e^{-2c}\le J_b\le z^{-1},\qquad
 K^{\rm g}(U,V)=\sum_s\prod_x a_x(U,s_x)\prod_bJ_b(U,s_x,s_y;V).    \tag{4}
\]

The Reach lemmas make all a_x outside A_D and all J_b outside B_D
identical for U and U'. Every outside J_b reads only outside site tags.
For fixed outside tags factor their common nonnegative product O. The
remaining inside sum is

\[
 I_U(s_{\rm out})=
 \sum_{s_{A_D}}\prod_{x\in A_D}a_x(U,s_x)
                   \prod_{b\in B_D}J_b(U,s_x,s_y;V).
\]

The independent site-tag product has total mass one, including unused
tags and zero masses. Hence
`z^(-|B_D|) exp(-2c|B_D|) <= I_U <= z^(-|B_D|)`, and the same holds
for U'. Summing O and comparing gives the new local inequality

\[
 \boxed{e^{-2c|B_D|}\le K^{\rm g}(U',V)/K^{\rm g}(U,V)
                         \le e^{2c|B_D|}.}                       \tag{5}
\]

No ratio of tag masses is taken. In particular this proof survives
zero likelihood choices; a pointwise comparison at one fixed tag would
not. Positivity of each noise factor and the total tag mass one give
`K>0`. The normalization z is retained and cancels between identical
factors in the two kernels.

The actual union satisfies

\[
 |B_D|\le\min\{N,\ 4(2r_{\rm pred}+3)^4|D|\},                  \tag{6}
\]

where N is the number of positive coarse bonds. This follows by bounding
each periodic ball by the corresponding four-dimensional integer box.
Overlapping footprints are not treated as independent. Equation (5)
is a finite-change estimate; it does not say log K is a local activity
or establish decay of normalized correlations.

## 3. Actual physical rough probabilities, including correlations

For the first physical input take the ordinary incoming Wilson weight

\[
 \rho_k(U)=C_0\exp[-\beta_f\sum_p(1-\operatorname{Re}\operatorname{tr}U_p/2)],
 \qquad \beta_f\ge0.
\]

Here beta_f denotes precisely the coefficient of the original plaquette
price, so no gauge-action normalization is changed. The bare block body
`f=3^(-6V_c) Pf(CM)/Pf(C)>0`, `M=D_W+Q^TQ`, retains its full scalar.
The U-marginal of (1) is `Z^-1 rho_k f K^g dHaar`.

Choose a plaquette p and one of its links e on fine periods at least
three. The Haar-preserving involution `T_e:U_e -> -U_e` leaves every
adjoint transport, D_W, Q, f and thermal sign unchanged. It changes
the sign of `a_p=Re tr(U_p)/2`. A positive link belongs to six
plaquettes; the Wilson action change has absolute value at most twelve.
Define

\[
 d_e=12\beta_f+2c|B_{\{e\}}|,\qquad \ell_e=(1+e^{d_e})^{-1}.
                                                                  \tag{7}
\]

Equation (5) gives the full-density comparison
`exp(-d_e) <= [rho_k f K](T_e U)/[rho_k f K](U) <= exp(d_e)`.
For `E_p={a_p<0}`, write its two actual unnormalized sector integrals
as Z_- and Z_+. The trace-zero surface is Haar null, hence also nu-null;
the physical density is positive, finite and absolutely continuous.
Change variables by T_e:

\[
 e^{-d_e}Z_+\le Z_-\le e^{d_e}Z_+,\qquad Z=Z_-+Z_+,
 \qquad
 \boxed{\ell_e\le p_{E_p}=Z_-/Z\le1-\ell_e.}                    \tag{8}
\]

The same statement holds after fixing every link outside e. By (6),
ell_e has a positive volume-independent lower bound at fixed couplings
and patch. It may be extremely small; no cutoff-independent bound is
claimed along running couplings. This is a bound in the actual physical
posterior. The cancellation of f here follows from center invariance,
not from removing the fermion body from the law.

Since `chord(U_p)^2=2(1-a_p)`, E_p lies in the fundamental rough region
for a chord threshold at most one. It is not identified with a particular
auxiliary Gaussian `WarningAt` category. The enlarged-law/chart supplier
is still needed for that identification.

There is also a joint version without factorization. Choose target
plaquettes p_1,...,p_j and distinct links e_i such that e_i belongs only
to p_i among the targets. For each subset S of their indices let
`D_S={e_i:i in S}` and let `P_odd(S)` be the actual fine plaquettes
traversed an odd number of times by the selected links. Put

\[
 d_S=2\beta_f|P_{\rm odd}(S)|+2c|B_{D_S}|,\qquad d_\varnothing=0.
\]

The center flips map the all-negative sign sector onto all 2^j sectors.
Their sector-integral ratios to the all-negative sector lie in
`[exp(-d_S),exp(d_S)]`. Therefore

\[
 \boxed{\bigl(\sum_S e^{d_S}\bigr)^{-1}
       \le\nu_V(a_{p_i}<0\text{ for every }i)
       \le\bigl(\sum_S e^{-d_S}\bigr)^{-1}.}                     \tag{9}
\]

The true denominator is the sum of these correlated sector integrals.
Both plaquette overlaps and kernel-footprint overlaps remain in d_S.
No product of marginal warning probabilities appears.

## 4. A positive witness for the averaged original source contact

This part works for any fixed event E in (1), on the stated all-compact
first-step domain. Let `G=M^-1`. The imported gap is `Re M>=1/108`.
In each direction the two Wilson projectors are orthogonal and commute
with the unitary gauge shift, so their combined forward/backward shift
is unitary. Consequently

\[
 \|M\|\le9+|m|\le973/108,\qquad
 \operatorname{Re}G=G^*(\operatorname{Re}M)G
        \ge\frac{108}{973^2}I.                                  \tag{10}
\]

This identity does not assume M normal. Integrating in the same positive
law gives `Re int_E G dnu >= (108/973^2) p_E I`.

Let Pi_2 extract the eta-degree-two coefficient of the original R_k,
at chi=J=0, and put

\[
 A_E=\mathbb E_{\nu_V}[1_E R_k],\quad
 B_E=\Pi_2 A_E=-\tfrac12\eta^T
             \left(\int_EG\,d\nu_V\right)C^{-1}\eta.             \tag{11}
\]

This is a coefficient projection of the full source family. It provides
a lower bound on the original complete norm, and is not a redefinition
of that family. In a parent cell X there are `81*12=972` fine eta
coordinates. Let T_E,X be the within-cell block of the antisymmetric
matrix in (11). The original C is unitary, antisymmetric and intracell;
in particular each entry has absolute value at most one. Thus

\[
 972\frac{108}{973^2}p_E
 \le\operatorname{Re}\operatorname{tr}(T_{E,X}C_X)
 \le|\operatorname{tr}(T_{E,X}C_X)|
 \le2\sum_{i<j\in X}|(T_{E,X})_{ij}|.
\]

The unchanged weight of every quadratic eta monomial is rho^2. We obtain
the actual, post-integration lower bound

\[
 \boxed{\|B_{E,X}\|_\rho\ge b\rho^2p_E,\qquad
 b=\frac{52488}{946729}>\frac1{20}.}                              \tag{12}
\]

For any predetermined collection S of cells the within-cell monomials
are disjoint, hence `||B_E||_rho >= b |S| rho^2 p_E`. Taking all cells
costs V_c. Combining (8) with (12) gives a positive lower at every root
for a real rough event, uniform in volume at fixed beta_f,c,patch.

This explains why the root-cell count in #249's whole masked-source
price cannot be deleted. If that whole object is assigned to one full
support, its outgoing support weight multiplies the lower too. No
assertion is made that all valid local decompositions require that
assignment. A centered cumulant, or deletion followed by renormalization
on E^c, subtracts another term and can cancel this witness. For an
effective contact `T+Delta`, the immediate extension subtracts
`||int_E Delta dnu||`; an actual bound on this correction is required.

## 5. Exact copy costs, with both normalizations

After the projection used in (11), R_k has body one and no eta-linear
term. For every n>=1 the following are exact in the same physical law:

\[
 \Pi_2\mathbb E[(1_E R_k)^n]=nB_E,\qquad
 \Pi_2(\mathbb E[1_E R_k])^n=np_E^{n-1}B_E.                      \tag{13}
\]

The indicator is idempotent in the first formula; the integrated body
is p_E in the second. Define the positive-factorial copy generating
series, including its empty term, for t>=0:

\[
 H_{\rm same}(t)=\mathbb E\exp(t1_E R_k),\qquad
 H_{\rm int}(t)=\exp(tA_E),\qquad p=p_E.
\]

These are explicitly defined diagnostic functionals, not an assertion
that a W5 forced atom is `1_E R_k`. A single-label hard-core gas is
`1+w`; here the exponent describes the positive multiplicities of W5
(34). For a constant nonnegative scalar amplitude a, replace t by ta;
a configuration-dependent or signed amplitude requires its own joint
moments and normalization. No actual atom's amplitude is set to one
without an identity. A zero-body soul atom also has
a different leading degree: its second copy starts at degree four.

The exact body and quadratic terms are

\[
 \Pi_0H_{\rm same}=1-p+pe^t,\quad\Pi_0H_{\rm int}=e^{tp},\qquad
 \Pi_2H_{\rm same}=te^tB_E,\quad\Pi_2H_{\rm int}=te^{tp}B_E.
                                                                  \tag{14}
\]

The physical Z(V) remains in p and B_E. The source-zero denominators
in (14) must also be retained. Their normalized quadratic difference is

\[
 \boxed{\Pi_2\left(\frac{H_{\rm same}}{1-p+pe^t}
                   -\frac{H_{\rm int}}{e^{tp}}\right)
   =t\frac{(1-p)(e^t-1)}{1-p+pe^t}\,B_E.}                       \tag{15}
\]

Since these normalized expressions have body one, their quadratic log
difference is the same expression (with the sign reversed for -log).
Equations (12),(15) give the explicit physical lower cost

\[
 \|\text{(15)}\|_\rho\ge
 b|S|\rho^2t\frac{p(1-p)(e^t-1)}{1-p+pe^t}.                     \tag{16}
\]

For the center rough event, use the actual ell_e in (8):

\[
 \|\text{(15)}\|_\rho\ge
 b|S|\rho^2t\frac{\ell_e(1-\ell_e)(e^t-1)}
                       {\ell_e+(1-\ell_e)e^t}>0
       \quad(t>0,\ \rho>0,\ S\ne\varnothing).
                                                                  \tag{17}
\]

Thus an interchange of these two operations has a true physical
source cost, even after both scalar normalizations. The raw unnormalized
difference is `t(e^t-e^(tp))B_E`; it would overstate the normalized
large-t growth. Equations (15)--(17) concern the exact diagnostic above,
not a no-go for W5 or its connected cancellations. In fact the original
#142/W5 theorem correctly uses already integrated activities.

All multiplicity tails are also explicit. For m>=1 let
`T_j(z)=sum_(k>=j) z^k/k!`. The unnormalized quadratic tails are
`t T_(m-1)(t) B_E` and `t T_(m-1)(tp) B_E`, respectively. Their
difference retains the true p and every factorial. The projected
identities converge coefficientwise in the finite eta algebra; no
analytic convergence for an infinite commuting-source family is inferred.

For several configuration-level labels, the usable upper invoice retains
their joint moments. If `|F_i|<=a_i` on fixed E_i, then for a finite
family and `s_i>=0`, complete-norm submultiplicativity gives

\[
 \mathbb E_\nu\left[\exp\Bigl(\sum_i s_i1_{E_i}|F_i|\Bigr)-1\right]
 \le\sum_{\varnothing\ne I} \frac{\mu_V(\bigcap_{i\in I}E_i)}{Z(V)}
                         \prod_{i\in I}(e^{s_i a_i}-1).           \tag{18}
\]

For random unbounded prices, retain the exact expectation on the left
instead. L1 control of each label alone does not supply its repeated
moments. Conversely a product of already integrated activities is
legitimately bounded by the corresponding product of their separate
actual L1 prices. Neither operation is substituted for the other.

## 6. A sharp source-weighted upper with the physical denominator

Fix a link region D and exterior omega. In the first-step domain the
inherited finite-rank bound supplies

\[
 \operatorname{osc}_{D}f\le\kappa_D,
 \qquad\kappa_D=973^{4|D|+12|C(D)|}.                             \tag{19}
\]

Here `osc f=sup f/inf f` on the fiber, and C(D) is the actual set of
raw cells whose paths use D. The preceding source already proved (19).
Let P_omega be the true conditional reference proportional to
`rho_k(U) K^g(U,V) dHaar_D`; the actual conditional is
`f P_omega/P_omega(f)`. This comparison has not replaced the interacting
reference by a Gaussian warning law.

Alternatively, (5) gives an explicit comparison to probability Haar on
the link fiber. Let P_hit(D) be the union of fine plaquettes meeting D.
On that fiber the full physical U-density has oscillation at most

\[
 \boxed{R_D=\kappa_D
   \exp[2\beta_f|P_{\rm hit}(D)|+2c|B_D|],\quad
       |P_{\rm hit}(D)|\le6|D|.}                               \tag{20}
\]

The union is used once, not once per overlapping event. This charges
the Wilson action, actual Pfaffian and actual kernel. It is meaningful
at fixed original geometry and couplings; large constants are visible.

For tag-dependent E or F, first form

\[
 \overline X(U;V)=\sum_t
 \frac{S.\mathrm{likelihood}(U,t)S.\mathrm{noise}_\beta
                      (S.\mathrm{prediction}(U,t),V)}{K^{\rm g}(U,V)}
                         1_E(U,t)|F(U,t)|_{h,\rho}.              \tag{21}
\]

This is the exact conditional average over tags. Do not compare the
joint law to Haar times uniform tags: some tag masses vanish. If E,F
are U-only, (21) is just `1_E|F|`. In the following theorem use
`P=P_omega, R=kappa_D`, or `P=Haar_D, R=R_D`, and `X=overline X`.

**Normalized source-weighted bound.** Let P be a probability, X>=0
P-integrable, and the positive tilt w have `sup w/inf w<=R`, `1<=R<infinity`.
There is a unique nonnegative u satisfying

\[
 \boxed{u=PX+(R-1)P[(X-u)_+],\qquad
                \frac{P(wX)}{Pw}\le u\le R\,PX.}              \tag{22}
\]

Divide w by its positive infimum to put it in [1,R]. Then
`P[w(X-u)] <= PX-u+(R-1)P[(X-u)_+]=0`; division by the actual Pw
proves (22). The function `u-PX-(R-1)P[(X-u)_+]` is continuous and
strictly increasing, is nonpositive at zero and nonnegative at R PX.
This also proves existence and uniqueness. The bound is sharp from
oscillation information alone: take w=R above u and w=1 below u.
That extremal tilt need not itself be a physical Pfaffian.

For a proposed allowance d, the exact sufficient admission test is

\[
 \boxed{PX+(R-1)P[(X-d)_+]\le d
       \quad\Longrightarrow\quad P(wX)/Pw\le d.}               \tag{23}
\]

This retains source-weighted tails rather than postulating a source
supremum. For `X=a1_E`, with `p_0=P(E)`, the bound specializes to
`a R p_0/[1-p_0+Rp_0]`; the matching event lower is
`p_0/[p_0+R(1-p_0)]`. The full R must be paid before using a Haar
probability as a reference input. For a true conditional L2 moment,
one also has `P(wX)/Pw <= (R+1)/(2 sqrt(R)) sqrt(PX^2)` by
`w^2<=(R+1)w-R` and Cauchy--Schwarz.

Apply (22) separately on each exterior fiber, then integrate over the
**actual tilted exterior marginal** of (1):

\[
 \boxed{M_E(F;V)\le\int u_\omega(V)\,d\nu_V^{\rm exterior}(\omega).}
                                                                  \tag{24}
\]

This is the second, independent route to a usable upper invoice.
At later positive effective steps a bound on the complete actual body
oscillation must be established; (19) cannot be copied from a bare step.
No signed-body probability comparison is asserted.

## 7. Direct insertion and the remaining physical estimate

For a proved finite restoration `F_rest=sum_j epsilon_j 1_Ej F_j`, set
`U_rest=sum_j |epsilon_j| int u_(omega,j) dnu_V^exterior`, including
every original multiplicity. #249's actual-law estimate therefore gives,
for `1<=r<=4`,

\[
 \boxed{\sum_{b_1,\ldots,b_{r-1}}e^{a_s H}
           \prod_iw_{b_i}\,
  |\operatorname{cum}_{\nu_V}(F_{\rm rest},s_{b_1},\ldots,s_{b_{r-1}})|_{h,\rho}
 \le e^{a_sH} C_r c^{r-1}W^{r-1} U_{\rm rest},}
                                                                  \tag{25}
\]

where `(C_1,C_2,C_3,C_4)=(1,2,6,26)`, `W=sum_b w_b`,
`w_b=(1+sep(b.origin,o))^power`, and H is the actual safe full-support
covering number. If a smaller support is not proved, use the whole
lattice. Sum any separate roots explicitly. For configuration-level
copies, (18) or the full repeated-moment integral must supply their
price before applying (25); powers of singleton masses do not suffice.
An infinite family requires the displayed absolute sum to be finite.

All ordered score contacts remain as in #249. With `W_j=sum_b w_b^j`,
its first three derivative prices for V-independent amplitudes are
`P_1=2cW_1`, `P_2=2cW_2+6c^2W_1^2`,
`P_3=2cW_3+18c^2W_1W_2+26c^3W_1^3`.
Multiply the corresponding `threshold^m P_m` by U_rest only when the
entire restoration amplitude and events are V-independent and the
auxiliary lift contributes no extra scores. For V-dependent amplitudes
retain every amplitude-derivative term in the normalized-conditional
source (11), with its own admitted price; any extra lift scores and
contacts must also be included.
For coefficientwise Healthy suprema, apply (22)--(24) coefficientwise
first, and keep the original sum of suprema; no interchange with a
supremum of the summed norm is made. No score-position summability is
produced by (25).

For already supplied local activities, the separate exact multiplicity
sum in `restoration_bound.md` improves the original W5 tail. Its c is
the complete physical Hit constant and its q is the inherited unforced
cluster ratio, not p_E and not a bare warning probability.

The missing input remains specific: an exact chart/enlarged-law identity
for the six actual warning categories, plus complete source-weighted
conditional data passing (23), actual gauge-read supports and ordered
jets on the effective trajectory. These must yield the physical Hit/Ready
budgets before the improved copy theorem can close a step. The source
endpoint bound, positivity alone, a bare q, or our diagnostic R copies
cannot replace those inputs. No frozen criterion, score or owner is changed.
