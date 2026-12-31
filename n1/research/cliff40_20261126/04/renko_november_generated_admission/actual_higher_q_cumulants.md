# Fixed-degree actual mass-trace cumulants in the admitted distance window

Independent written derivation for Issue #138 / C15, PR #274, requested head
`02772c7d56e2b3d85d3972703c3eb7b7e15a5421`. This is a local research result,
not a change of the original regulator or an all-degree C15 admission.

Human workstream owner: Renko6626. Derivation by a separately delegated
OpenAI Codex mathematical agent; integration and review by distinct
Codex agents. Last checked: 2026-12-02 (Asia/Shanghai). All files are
local deliverables. No repository ownership, score or criterion changed.

## 1. Exact scope and inputs

Use exactly the first bare `L=3`, `W=0`, real `V=I` Wilson--Majorana
posterior `nu_I` in `pinned_chart_mass_covariance.md` §2: the complete tag
sum, its original normalized denominator at zero mass-source shift,
the oriented positive bare Pfaffian, all spin/colour components, the same
AP seam, original compatible forest and collars, fixed positive branch
cutoffs and `p>0`, and the same real signed mass `|m|<=gamma=1/108`.
All constants below are uniform over the eligible finite tori and this
mass interval, with the fixed-stage geometric choices retained.

The proof uses the following source statements, all read at the full
assigned head `02772c7d56e2b3d85d3972703c3eb7b7e15a5421`:

* [Pinned-chart mass covariance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/pinned_chart_mass_covariance.md) (7)--(9): the actual good-cube
  Hessian, weighted covariance inequality, and deterministic first and
  second derivative envelopes of the actual trace.
* [Localized mass covariance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/localized_pinned_mass_covariance.md) (2)--(8): cancellation of
  exterior-only guarded factors before normalized differentiation,
  uniform mixed score derivatives, and comparison to ONE common
  identity-exterior law on a restricted cube.
* [Actual posterior alarm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/posterior_mass_alarm_shell.md) (7),(9): actual same-law constants
  `K_0,K_1` and the one-cell alarm estimate. No conditional worst-exterior
  alarm estimate is used.
* [Pointwise quadratic mass trace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/pointwise_quadratic_mass_trace.md) (7): the actual pointwise quadratic
  trace estimate. It gives an independent route to full-law moments;
  the restricted-cube moments used below are proved from the actual
  derivative envelopes, so there is no transfer of an unconditional
  moment estimate to an auxiliary conditional measure.
* [Weighted root hull](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02772c7d56e2b3d85d3972703c3eb7b7e15a5421/n1/research/cliff40_20261126/04/renko_november_generated_admission/weighted_root_hull_note.md) (14)--(20): the literal commuting mass
  source, Pfaffian signs, contacts, and original mass weights `tau_y`.

Let `R=M^{-1}` and `q_y=Tr(P_y R)/2`, with `q_y^0` the deterministic
same-mass all-identity value. Distances are the coarse periodic nearest
neighbour metric. Write `X_y` for a source's cell. Repeated labels and
coincident sites are allowed everywhere below.

Choose the enlarged stencil radius `r_0` and the good cube width `h`
exactly as in the localized proof; correspondingly use its admissible
`0<s<=s_0`. Put

    t_h = 4 sin^2(h/2),   b_* = t_h/(2 K_1),
    beta_adm = max(1, beta_0, 2 K_0/t_h).

Any additional fixed source-admission thresholds are retained. Define
`V_t=((1+exp(-t))/(1-exp(-t)))^4` for `t>0`.

**Theorem.** For every fixed integer `n>=3` there is an explicit finite
stage constant `K_{n,s}` given in §6 such that, on every eligible torus,

    beta >= beta_adm,
    R_Y := max_{i,j} d(X_{y_i},X_{y_j}) <= b_* beta/(2s)

imply

    |cum_{nu_I}(q_{y_1},...,q_{y_n})|
      <= K_{n,s} beta^{-n} exp[-s R_Y/(n-1)].                 (T)

The statement is the actual `q` cumulant, not the complete nth commuting
mass derivative. The latter distinction and the exact third derivative
are recorded in §8. No spatial independence of original gauge fields,
no extrapolation from pair mixing, and no all-distance theorem are used.

## 2. Gaussian-scale coordinates in the common identity-exterior cube

First work in the auxiliary law `pi` on the restricted interior cube
with identity exterior. Its complete full-field Pfaffian is retained.
The cube covariance inequality is

    |Cov_pi(F,G)| <= 2/(beta g)
       ||W grad F||_2 ||W^{-1} grad G||_2,                    (C)

with `W_i=exp[s d(c_i,E)]` for any cell set `E`. The source proof applies
to every smooth pair, hence to products. The same proof applies after
adding any REAL LINEAR coordinate tilt `t x_i` to the exponent: the
Hessian and its spatial conjugation are unchanged. The cube is compact,
so all tilted denominators are finite and positive.

A common colour rotation by pi about an appropriate coordinate axis
flips `x_i` and preserves the cube, identity exterior, action, Haar
Jacobian and Pfaffian. Thus `E_pi x_i=0`. For
`psi(t)=log E_pi exp(t x_i)`, applying (C) to `x_i,x_i` in the tilted law
gives `psi''(t)<=2/(beta g)`. Integration from zero proves

    E_pi exp(t x_i) <= exp[t^2/(beta g)].

Chernoff and layer-cake integration therefore yield, for every `p>=1`,

    ||x_i||_p <= c_p beta^{-1/2},
    c_p = (2/sqrt(g)) [2 Gamma(p/2+1)]^{1/p}.                 (2.1)

This argument supplies the moment estimate under the actual auxiliary
law being used; it does not assume that the alarm theorem remains valid
under conditioning.

## 3. Actual quadratic amplitude and gradient moments

Let `H^y_{ij}` be the right side of the Hessian estimate (9) in the
pinned-chart proof for the exact inverse (`n=infinity`):

    H^y_{ij} = B_2 [ exp(-b(d_i+d_ij+d_j))
                    + 1_{d_ij<=2} exp(-2b d_i) ],
    d_i=d(X_y,c_i).

The `b,B_2` here are the explicit constants in that source, not the
alarm exponent `b_*`. Use the following infinite-lattice majorants:

    H_1 = sup_y sum_{i,j} H^y_{ij},
    H_{2,s}^2 = sup_y sum_i exp(2s d_i) (sum_j H^y_{ij})^2.    (3.1)

All sums count at most `N_0=12L^4` real free-link coordinates per cell.
They are finite and period-independent: the perimeter is at least
`d_i+d_j`, and `s<=s_0<b`; the contact term has only finitely many `j`
per `i`. To eliminate any supremum over tori, one can and henceforth
does use these closed upper bounds as the constants in (3.1), with
`N_2=5^4`:

    H_1 = B_2 N_0^2 [V_b^2 + N_2 V_{2b}],
    H_{2,s} = B_2 N_0^{3/2}
      [V_b sqrt(V_{2b-2s}) + N_2 sqrt(V_{4b-2s})].           (3.1a)

Indeed the row sum at `i` is at most
`B_2 N_0[V_b exp(-b d_i)+N_2 exp(-2b d_i)]`; summing it or applying
Minkowski to its weighted square sum proves (3.1a). The torus
displacement sums are bounded by the `Z^4` sums. These are numerical
stage constants, not unproved mixing assumptions.

At the full identity field `grad q_y(0)=0`: the same common pi rotations
flip each individual derivative while leaving the invariant scalar
unchanged. For any restricted-cube field, the segment `tx`, `0<=t<=1`,
stays in that cube with identity exterior. The fundamental theorem of
calculus gives the pointwise bounds

    |partial_i q_y(x)| <= sum_j H^y_{ij}|x_j|,
    |q_y(x)-q_y^0| <= (1/2) sum_{i,j} H^y_{ij}|x_i x_j|.       (3.2)

Let `a_y=q_y-q_y^0` and

    A_p = (H_1/2)c_{2p}^2.

Minkowski, Holder and (2.1) imply

    ||a_y||_p <= A_p beta^{-1},
    ||partial_i q_y||_p <= c_p beta^{-1/2} sum_j H^y_{ij}.    (3.3)

Both statements include coincident sources. The pointwise quadratic
estimate plus the alarm moments similarly gives full-law
`||a_y||_p=O_p(beta^{-1})`, but that separate fact is not needed to
justify (3.3).

## 4. Product covariance, followed by an exact cumulant identity

For a nonempty labelled set `A` of size `k`, put
`P_A=prod_{a in A} a_{y_a}` and `Y_A={X_{y_a}:a in A}`. The product rule,
Holder with exponent `2k`, and Minkowski in the coordinate square sum
give

    || exp[s d(c_i,Y_A)] partial_i P_A ||_{L^2(pi;ell^2_i)}
      <= G_k beta^{-(k-1/2)},
    G_k = k c_{2k} A_{2k}^{k-1} H_{2,s}.                    (4.1)

Indeed each differentiated factor contributes (3.3); each of its other
`k-1` factors contributes `A_{2k}/beta`; the exponential distance to
`Y_A` is no larger than the weight for that differentiated factor.

For two disjoint nonempty labelled sets `A,B`, with `k=|A|, l=|B|`,
the triangle inequality gives

    exp[-s d(c_i,Y_A)]
      <= exp[-s d(Y_A,Y_B)] exp[s d(c_i,Y_B)].

Using (C) and (4.1) now PROVES, rather than assumes,

    |Cov_pi(P_A,P_B)|
      <= (2/g) G_k G_l beta^{-(k+l)}
                        exp[-s d(Y_A,Y_B)].                 (4.2)

To pass to a cumulant, take a minimal spanning tree on the `n` labelled
root cells (zero-length edges for duplicate cells are harmless). Remove
one of its longest edges, obtaining a nonempty cut `A|B`. The cut
property of an MST says that every cross-cut distance is at least this
edge length. The tree path joining a diameter pair has at most `n-1`
edges. Therefore

    d(Y_A,Y_B) >= R_Y/(n-1).                                (4.3)

For `R_Y=0` an arbitrary nontrivial cut suffices.

Let `m(T)=E_pi P_T` and `m^0(T)=m(T cap A)m(T cap B)`. These `m^0` are
the moments of the independent product of the TWO vector marginals,
introduced solely as an algebraic comparison; this is not a change in
the physical measure. Its full mixed cumulant is zero, since its formal
logarithmic moment generating function is a sum of a function of the
`A` variables and a function of the `B` variables. Thus, EXACTLY,

    cum_pi(a_1,...,a_n)
     = sum_{partitions P of [n]} (-1)^{|P|-1} (|P|-1)!
          [ prod_{T in P} m(T) - prod_{T in P} m^0(T) ].      (4.4)

For a block crossing the cut, its moment difference is (4.2) applied to
the two subproducts. For any other block the difference is zero.
Telescope the difference of the two finite products in (4.4).

For explicit constants put

    A = max(1, max_{integer 1<=p<=2n} A_p),
    c = max_{integer 1<=p<=2n} c_p,
    C_* = 2 n^2 c^2 H_{2,s}^2 / (g A^2),
    S_n = sum_{k=1}^n k! StirlingSecond(n,k).

Each ordinary or independent comparison block moment has modulus at
most `A^{|T|} beta^{-|T|}`, and each crossing difference at most
`C_* A^{|T|} beta^{-|T|} exp[-s R_Y/(n-1)]`. Consequently

    |cum_pi(q_1,...,q_n)|
      <= S_n C_* A^n beta^{-n} exp[-s R_Y/(n-1)].             (4.5)

Cumulants of order at least two are unchanged by deterministic shifts,
as follows directly from the formal logarithmic generating function;
hence `q` has replaced `a` in (4.5). This is the full mechanism omitted
by a mere appeal to two-point mixing.

## 5. Return to the unchanged actual posterior

Let `Y={X_{y_i}:1<=i<=n}`, fix its first root `x_1`, and take

    Omega = B_d(x_1,R_Y+a),
    Omega^+ = B_d(x_1,R_Y+a+2r_0),
    a = ceil(2 R_Y + (2n/s) log beta) + 1.                  (5.1)

Let `G` be the original event that every free link in `Omega^+` has all
three chart coordinates in `(-h,h)`. Condition on the actual uniform
tag samplers, the exterior links, and `G`. Exactly as in the localized
source proof, exterior-only factors cancel from the SAME conditional
ratio before differentiation. The remaining interior density keeps
the entire oriented Pfaffian. Every retained gauge stencil is good,
so the source's weighted covariance inequality and mixed-score
derivative envelope hold even if links farther away are rough.

The localized proof's comparison of three moments extends verbatim to
the FINITE family `P_T`, `empty != T subset [n]`. For audit, quantitative
constants for this extension are given next.

Take `U=12/gamma`, so `|a_y|<=U` on all compact fields. Let `B_q` majorize
the source's first derivative constant `B_1` and its compact exterior
unit-tangent counterpart, both at rate `2b`. The latter may be chosen
explicitly as `24 gamma^{-2} m_1^{tan} exp(2 alpha)`, since the exact
resolvent derivative has two compact Combes--Thomas legs;
`m_1^{tan}` is the maximum finite-stencil operator derivative under a
unit-speed link-group tangent. Here `alpha>b`, and the finite tangent
conversion on the good chart is included. Put

    J_s = [N_0 V_{4b-2s}]^{1/2},
    C_{1,k} = k U^{k-1} B_q J_s,
    C_{2,k} = k U^{k-1} B_q.

These bound the weighted interior `L^2` gradient and the exterior
derivative respectively. Let `H,H'` be the actual mixed-score constants
in localized (5). A concrete common constant is

    E_s^2 = N_0 sum_{z in Z^4} exp(2s|z|_1)
      [ H 1_{|z|_1<=r_0}
        + H'(1_{|z|_1<=2}+exp(-2 alpha[|z|_1-2]_+)) ]^2.

It bounds the relevant weighted mixed-score gradient by
`E_s(beta+1) exp[-s d(c_j,Y)]`. Define

    D_k = C_{2,k} + (4/g) C_{1,k} E_s,
    E_k = 4 L^4 ell_* n D_k V_{s/2},
    E = max_{1<=k<=n} E_k/U^k,                              (5.2)

where `ell_*` is the fixed maximum length of the source's good-collar
chart path or compact group path to identity, measured in the derivative
units just chosen. Normalized differentiation is exactly

    D_j E_v P_T = E_v D_j P_T - Cov_v(P_T,D_j Phi_v).

The above bounds, `(beta+1)/beta<=2`, and replacement of exterior links
one at a time prove

    |E_v P_T - E_pi P_T| <= E_{|T|} exp(-sa/2).              (5.3)

The count is at most `4L^4` free links per cell, and
`sum_{outside Omega} exp[-s d(c_j,Y)] <= n V_{s/2} exp(-sa/2)`.
This proves (5.3) directly; it is not a higher-moment assumption.
The identity-exterior law `pi` is the SAME for every subset `T` and is
independent of all unused tag uniforms. If the ball is the whole torus,
the exterior comparison cost is actually zero.

Average (5.3) over the true exterior/uniform marginal conditional on
`G`, then restore `G^c`. The original alarm theorem gives

    p_bad := nu_I(G^c)
      <= [2(R_Y+a+2r_0)+1]^4 exp(-b_* beta),                (5.4)

and hence, with both moments using the original source functions,

    |m_nu(T)-m_pi(T)|
      <= U^{|T|}[E exp(-sa/2)+2p_bad].                     (5.5)

Every uncentered product in both measures has modulus at most
`U^{|T|}`. Apply the partition formula and telescope its products once
again. This yields

    |cum_nu(a_1,...,a_n)-cum_pi(a_1,...,a_n)|
      <= S_n U^n [E exp(-sa/2)+2p_bad].                    (5.6)

All changes of means and of normalization are present in this moment
identity. No separately normalized moment is substituted without its
error, and the auxiliary law disappears from the final statement.

## 6. An explicit final constant

Under the window `R_Y<=b_* beta/(2s)` and `beta>=1`, (5.1) gives

    exp(-sa/2) <= beta^{-n} exp(-s R_Y),
    2(R_Y+a+2r_0)+1 <= L_n beta,
    L_n = 3b_*/s + 4n/s + 5 + 4r_0.

Let

    x_n = max(1, 2(n+4)/b_*),
    T_n = x_n^{n+4} exp(-b_* x_n/2)
        = sup_{x>=1} x^{n+4} exp(-b_* x/2).

Since `s R_Y/(n-1)<=b_* beta/2`, (5.4) implies

    p_bad <= L_n^4 T_n beta^{-n} exp[-s R_Y/(n-1)].

Combining (4.5) and (5.6) proves (T) with

    K_{n,s} = S_n [ C_* A^n + U^n(E + 2 L_n^4 T_n) ].       (6.1)

The displayed constants are deliberately conservative. Every input is
an explicit finite-stencil supremum, lattice sum, or elementary number
already fixed by the actual source geometry. No bound is claimed
uniformly in `n`; in particular this is not an all-degree radius result.

## 7. Paying an n-source anchored hull at the original weights

Fix once a deterministic metric MST for each source multiset, with
deterministic tie-breaking, and a deterministic shortest nearest-neighbour
path for each tree edge. Let `Gamma` be their union (a singleton for
coincident cells). Its total path length is at most `(n-1)R_Y`, and

    coverNumber(B,Gamma) <= 2(n-1)+(n-1)R_Y/B,
    diam(Gamma) <= (n-1)R_Y.                               (7.1)

To see the cover bound, cover each edge path by centres spaced `B`
steps apart plus its final endpoint, at most `2+length/B` balls per
edge. The union of these balls is connected because incident edge
paths have common endpoints. This is precisely the original cover
convention; connectedness of the CENTRE set is not imposed.

Retain the original nonnegative `kappa,mu`, integer `B>=1` and original
`tau_y`, with finite `tau_*=sup_y tau_y`. Put

    lambda = kappa/B + mu,
    delta_n = s/(n-1) - (n-1)lambda.

The following sufficient price condition is tested on those unchanged
parameters:

    delta_n>0, equivalently lambda < s/(n-1)^2.             (7.2)

For each nondecreasing fine-site tuple `y_1<=...<=y_n`, let `m_y` denote
its multiplicities, and attach the Taylor weight
`(prod_i tau_{y_i})/(prod_y m_y!)`. Define the anchored hull sum by
summing these weighted absolute cumulants, times the original
`exp(kappa coverNumber+mu diam)`, over tuples whose chosen `Gamma`
contains the anchor, restricted to `R_Y<=b_* beta/(2s)`.

Theorem (T) and (7.1) give the upper bound

    H_n^{window} <= tau_*^n L^{4n} exp[2kappa(n-1)]
       K_{n,s} V_{delta_n/[2(n-1)]}^n beta^{-n}.             (7.3)

Here is the full anchor count. If `o in Gamma`, then
`d(o,X_1)<=(n-1)R_Y`; also
`sum_{i=2}^n d(X_i,X_1)<=(n-1)R_Y`. Therefore

    exp(-delta_n R_Y)
     <= exp[-t d(o,X_1)] prod_{i=2}^n exp[-t d(X_i,X_1)],
    t=delta_n/[2(n-1)].

Summing the right side over all ordered cell tuples costs `V_t^n`.
There are at most `L^{4n}` fine-site tuples per cell tuple. Dropping
the canonical ordering and the multiplicity factorial only enlarges
the positive sum, so (7.3) retains every collision with its correct
physical Taylor factorial. Path-interior anchors are included.

If the whole torus has diameter `D<=b_* beta/(2s)`, every tuple lies in
the window, and (7.3) pays the COMPLETE fixed-n `q`-cumulant source hull.
On arbitrarily large tori it pays just the stated restricted tuples.
Failure of (7.2) means that this payment is unavailable at the original
weights; those weights are not modified. The hull records source
locations and connecting geometry, not a complete determining gauge
read or a common complex source germ.

In particular, for fixed positive `lambda`, (7.2) permits only
`n<1+sqrt(s/lambda)`. These fixed-degree estimates therefore do not
justify summing all degrees at the original source radii. This is an
explicit limitation of the proven rate and price, not a counterexample
to the actual higher-degree theory. The companion
`actual_mass_analytic_disc.md` controls all commuting mass degrees on a
small total-source ball, but supplies no spatial root sum to remove
this limitation.

## 8. Exact distinction from the complete commuting mass response

For a compact field put, as a formal source germ,

    ell_U(delta) = (1/2) Tr log(I+R Delta),
    Delta = sum_y delta_y P_y.

The original oriented Pfaffian ratio has this logarithm near zero, or
equivalently this formal expansion; the actual full normalized mass
moment is `M(delta)=E_nu exp(ell_U(delta))`, with the original zero-shift
denominator. Define its first three conditional derivatives:

    ell_y = q_y = (1/2)Tr(R P_y),
    ell_yz = b_yz = -(1/2)Tr(R P_y R P_z),
    ell_yzw = c_yzw
      = (1/2)Tr(R P_y R P_z R P_w + R P_y R P_w R P_z).

The `b_yz` equals the original Pfaffian exchange/contact polynomial in
the pinned source convention. Cyclicity of trace gives these formulas
with all signs and factors even when some or all labels coincide.
Formal differentiation of `log E exp(ell)` gives exactly

    partial_y partial_z partial_w log M(0)
      = cum_nu(q_y,q_z,q_w)
        + Cov_nu(q_y,b_zw) + Cov_nu(q_z,b_yw)
        + Cov_nu(q_w,b_yz) + E_nu c_yzw.                    (8.1)

For the relative logarithm against the deterministic identity replica,
replace the last term by `E_nu c_yzw-c_yzw^0`; every covariance of the
deterministic reference vanishes. When `y=z=w`, (8.1) reads
`cum_3(q_y)+3 Cov(q_y,b_yy)+E c_yyy`; the Taylor coefficient is this
derivative divided by `3!`. The general multiplicity factorial is
`prod_y m_y!`.

More generally, with `ell_B` its labelled mixed conditional derivative,

    partial_1...partial_n log M(0)
      = sum_{partitions P of [n]} cum_nu(ell_B : B in P).    (8.2)

The theorem proves precisely the all-singleton term of (8.2).
The other cycle/contact terms and their mixed cumulants require their
own estimates. A full mass response cannot be identified with (T).
Neither a complete mixed canonical physical-source theorem nor the
terminal signed Berezin denominator is asserted by this note.

## 9. Verification status

The analytic result is the written argument above, conditional only on
the explicit actual input theorems listed in §1. This independent agent
inspected and replayed the parent's `outputs/verify_higher_mass_source.py`
with `python -I -B`; it exited zero with **1173 exact checks passed**:

* 9 rank-twelve saturation checks and 18 oriented Pfaffian checks;
* 27 complete mass-derivative/collision identities through degree six;
* 4 full third-response identities, with nonzero mixed and singleton
  terms retained;
* 16 pairwise-independent negative controls (zero pair covariances do
  not force a zero third cumulant);
* 15 independent-cut cumulant cancellations through degree six;
* 1082 wrapping MST cut and anchor-reserve checks;
* 2 rational analytic-disk majorants for the companion mass-disc result.

These finite rational algebra/metric fixtures do not certify the
uniform physical analytic assumptions or perform gauge integration.
The complete written product-covariance proof supplies the mathematical
step beyond pair mixing. No Lean formalization or external referee
approval is claimed.

The separate internal AI review is delivered as `higher_mass_native_review.md`.
The November [Crop/Pack contract](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31-L76)
also requires actual gauge determining support on a common complex
domain. This source-hull estimate does not supply that distinct clause.
