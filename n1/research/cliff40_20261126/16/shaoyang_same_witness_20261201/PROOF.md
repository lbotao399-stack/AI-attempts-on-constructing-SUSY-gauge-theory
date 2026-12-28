# B08 and C14: one witness, with the normalizations kept

Human operator: Guo Shaoyang. Primary author: OpenAI ChatGPT, GPT-6 Astra Pro.
Source audits: separately tasked internal AI agents `b08_source_audit` and
`c14_source_audit`. The changed-base-law bound and its minimal fixture were
independently derived by `independent_glue_review`. This is not external human
refereeing or formal verification. Exact source commits and blob hashes are in
`sources.json`; the separate review identifies its own scope.

## 1. What can and cannot presently be joined

This packet audits [#241][p241], [#242][p242], [#245][p245], [#246][p246],
and [#247][p247] at the complete commits in the manifest. They are open-PR
inputs, not automatically accepted premises. The base is
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`. Original B08 and C14 acceptance
statements are unchanged; the main-pinned map and the separately archived
PR166 map are distinguished in the receipt. No score or owner is changed.

Let

\[
d=1/2592,\quad \ell=\log N,\quad c=3/25,\qquad
J_N=[\max(-d,-c/\ell),d].
\]

The following are differences in *hypotheses*, not contradictions between the
individual theorems.

| Input | Mass and coupling actually covered | Law, source weights and conclusion |
|---|---|---|
| #241, `bridge.md` §§0,2–4 | An admitted chart at fixed **output** coupling, original bare mass in `[-d,d]`; original physical mass is `N mathfrak m_N` | Same-law complete-source matching is an explicit missing hypothesis. The coordinate root is not identified with the Ward root. |
| #242, README §§1–3 | `3|N`, `N>=36`, `t=N/3`, `|m|<=d`, **bare** `beta=4 log N` | Full thermal current form: all common momenta, both arcs, both coherent mixed legs. Its `delta/W` bound applies on `P=0`. Zero-gap weight stays in `c2`. |
| #245, `correlated_history.md`, `margin_and_tails.md` | Covariance identity at a finite regulator; the imported cutoff rate only on `J_N` and the logarithmic bare path | Positive `q` is gauge-only; full undivided fermion amplitudes are observables. Two exterior covariances remain. The cutoff error is relative to **untruncated** `c2^2`. |
| #246, README §§0–3 | Fixed `k>=2`, `3^k|N`; conditional scalar root `m=-alpha_k g^2+O_k(g^3+exp(-c_k N))` | Tagged-history base density, fixed identity terminal field, positive clipped comparator. All ordered coefficients and saturation are retained at the actually admitted `r_k`. No unconditioned Ward-root identification. |
| #247, `signed_projection.md` §§1,4 | `J_N`, `beta=4 log N`, original thermal sources | Exact signed numerator projection and a pointwise-majorant obstruction. Neither integrated endpoint sign is supplied. |

The original time prescription agrees: periodic gauge field, spatial periodic
and temporal antiperiodic Majorana field. A periodic intermediate reference in
the conditional-root proof carries an explicit seam comparison; it is not a
replacement boundary condition. The common conditional geometry would add
`3^k|N`, not just `3|N`. Even `N` is a condition of the cited clover/sign
counterexamples, not of every joining statement here.
When an auxiliary history is retained, its law/source identifiers must bind
every kernel penalty, noise stiffness, normalization and field rescaling.
The same depth and the label "October history" do not determine these data.

There are three separate normalization distinctions:

1. #241 uses `P=s2*tau1-s1*tau2` for a normalized numerator; #247 uses `P`
   for a raw polynomial and `p=P/Z^2`. They are not equal by their names.
2. #242's `delta/W` and #245's `delta/c2^2` require the additional factor
   `W/c2^2` to be compared. Strict positivity of this factor gives no numeric
   lower bound against a nonzero error.
3. N14's coupling is `b=g^-2`, whereas the original convention is `B=4/g^2`.
   Multiplying by four converts units. It does not identify the original law,
   the extracted output coupling, or a fixed-output graph with `B=4 log N`.

## 2. A shorter exact B08 connection: the vacuum cancels in the correct ratio

Use #245's original finite regulator. Write

\[
q(dU)=e^{-\beta A(U)}dH(U)/Z_g,\qquad s_Z=Z_g/Z,
\]

where `Z` is the original **signed physical** vacuum, assumed nonzero wherever
normalized readouts are used. Let `a_i(U)`, `t_i(U)`, `b_i(U)` be the complete
undivided Berezin amplitudes for the original `c_i`, `tau_i`, and defect `b_i`.
Here the use of `b_i` follows #247's numerator, not #245's temporary name for
the tau amplitudes. Put `A_i=E_q a_i`, `T_i=E_q t_i`, `B_i=E_q b_i`. Thus

\[
c_i=s_Z A_i,\quad \tau_i=s_Z T_i,\quad b_i^{\rm phys}=s_Z B_i.
\]

For any two-replica probability `pi` with **both** marginals `q`, define

\[
\begin{split}
K_D={}&E_\pi(a_1(U)t_2(V)-a_2(U)t_1(V))\\
 &-\operatorname{Cov}_\pi(a_1(U),t_2(V))
  +\operatorname{Cov}_\pi(a_2(U),t_1(V)) .
\end{split}\tag{1}
\]

Covariance is bilinear, including for complex amplitudes. Expansion gives
`K_D=A1*T2-A2*T1`. Define `K_B=B1*T2-B2*T1` by the same corrected formula,
and `K_P=K_B+m K_D`. The inherited full Ward identity then gives, exactly,

\[
\boxed{\frac{\delta}{c_2^2}=\frac{K_D}{A_2^2},\qquad
\frac{p_{\rm Ward}}{c_2^2}=\frac{K_P}{A_2^2}.}\tag{2}
\]

Indeed both numerators acquire `s_Z^2` and `c2=s_Z A2`. Equation (2) does
not need a numerical lower bound for `Z/Zg`. It still requires the original
nonzero normalizer and `c2>0` from the applicable physical input. It does not
bound C14's absolute-to-signed source quotient.

For the retained two-history integral in #223/#245, apply the same retained
indicator to each complete amplitude in each replica. Keep the original
`q` and **untruncated** `A2`. Then

\[
\frac{\delta_R}{c_2^2}=\frac{K_{D,R}}{A_2^2}.
\]

Suppose the full joint retained term has modulus at least `M`, the modulus of
the difference of its two covariance terms is at most `R_cov`, and
`0<A2<=U2`. If the actual same-mass error is
`|delta-delta_R|/c2^2<=epsilon`, then the executable sufficient test is

\[
\boxed{M-R_{\rm cov}>\epsilon U_2^2
\ \Longrightarrow\
\frac{|\delta|}{c_2^2}\ge
\frac{M-R_{\rm cov}}{U_2^2}-\epsilon>0.}\tag{3}
\]

Proof: reverse triangle in (1), divide by positive `A2^2`, and subtract the
declared error. If only individual covariance bounds are available, their sum
is a valid `R_cov`. Complete conditional amplitudes under a shared exterior
must still be averaged and corrected; conditional independence of interiors
does not remove either covariance.

The analogous signed retained `K_P` endpoints, with their absolute errors,
give the endpoint inputs without a separate physical-vacuum lower-bound
supplier. If a retained calculation instead divided by `Z_R`, its determinant
first needs the factor `(Z_R/Z)^2`. Dividing by a truncated `c2_R` changes the
quantity and invalidates (3). Taking real parts separately before multiplying
complex amplitudes also changes the quantity.

The inherited logarithmic error exponent `-5/2` has no numerical onset in
these inputs. The checker therefore does not turn it into a finite-`N`
`epsilon`. No original Haar integral has been evaluated by this packet.

## 3. Source transport that keeps the original radius

### 3.1 An exact change of reference is not a change of physical law

Let `d gamma` be one fixed base density, `p_vac` its oriented physical
Pfaffian, `p_c>0` a comparator, and

\[
M_r=\max_I r^{|I|}|p_I|,\quad
q=d\gamma/Z_g,\quad \nu_c=p_c\,d\gamma/Z_c.
\]

All original ordered coefficients, collisions and saturated minors enter
`M_r`; in particular `M_r>=|p_vac|`. On the **same** base density,

\[
E_{\nu_c}(f/p_c)=(Z_g/Z_c)E_q f.\tag{4}
\]

Thus gauge-only and clipped positive references can be exactly compatible.
The actual open issue is the bottom-level density/conditioning/source map,
not the names `q` and `nu_c`.

### 3.2 A quantitative bound when the base law really changes

Keep identical `p_vac,p_c,M_r` on one space. Let `nu` and `mu` be the
normalized positive comparator laws for two base densities and suppose

\[
0<l\le d\mu/d\nu\le u,\qquad
a=E_\nu|p_{\rm vac}|/p_c\ge a_0,\quad
s=E_\nu(M_r-|p_{\rm vac}|)/p_c\le s_0,\quad
b=2E_\nu(-p_{\rm vac})_+/p_c\le b_0.
\]

All bounds are at one mass, radius, regulator and complete source dictionary.
The new target partition divided by its own comparator is bounded below by

\[
D_0=l a_0-\frac{l+u}{2}b_0.
\]

If `D0>0`, then

\[
\boxed{\frac{\int M_r\,d\gamma_{\mu}}
                 {\int p_{\rm vac}\,d\gamma_{\mu}}
\le 1+\frac{u(s_0+b_0)}{l a_0-(l+u)b_0/2}.}\tag{5}
\]

To prove it, split `A_+=a-b/2` and `A_-=b/2`. The target signed vacuum is
at least `l A_+-u A_-`. The target source excess plus twice its negative
Pfaffian part is at most `u(s+b)`. Divide and use monotonicity in the supplied
bounds. This sign split improves the cruder denominator `l a0-u b0`.
At `l=u=1`, (5) is exactly #246's unchanged-radius budget. No inverse of
`p_vac` is introduced, including at its zeros. Section 4 attains (5).

A more local comparison can instead supply

\[
\delta_p=Z_c^{-1}\int |p_{\rm vac}|\,|d\gamma'-d\gamma|,
\qquad
\delta_M=Z_c^{-1}\int M_r\,|d\gamma'-d\gamma|.
\]

For upper bounds on these errors and `a0-b0>delta_p`, triangles and the
same monotonicity give

\[
\boxed{\frac{\int M_r d\gamma'}{\int p_{\rm vac}d\gamma'}
\le\frac{a_0+s_0+\delta_M}{a_0-b_0-\delta_p}.}\tag{6}
\]

These are **source-weighted** measure errors. Unweighted total variation
does not supply them without an additional envelope. If the source map
changes, use the actual complete contact/row map, such as #246's `K(U;r,rho)`,
inside the expectation. Its good-field value or a smaller radius cannot be
silently substituted.

### 3.3 Removing terminal conditioning requires the correct outer law

An identity-terminal law and the unrestricted terminal integral do not have
an automatically bounded density ratio on the same space. A possible exact
route is disintegration, *if it is supplied for the original law*:

\[
d\gamma=\lambda(dv)d\gamma_v(x),\quad
Z_c(v)=\int p_c(v,x)d\gamma_v(x),\quad
\pi_c(dv)=\frac{Z_c(v)\lambda(dv)}{\int Z_c(w)\lambda(dw)}.
\]

At one common mass, compute conditional `a(v),s(v),b(v)` with that same
`p_c` and complete sources. Fubini gives

\[
a=E_{\pi_c}a(v),\quad s=E_{\pi_c}s(v),\quad b=E_{\pi_c}b(v).\tag{7}
\]

Uniform bounds on **all** terminals, or certified weighted integrals on the
covered and uncovered terminal sectors, can therefore feed #246. A bound at
the identity terminal alone cannot. The outer law is `pi_c`, not bare
`lambda`; the verifier includes an exact case in which the two averages give
different ratios. Formula (7) provides source control, not matching of a
conditional scalar zero to the original Ward zero.

## 4. Strict minimal counterexamples to the proposed substitutions

### 4.1 Two points and one Majorana pair: the same radius does not fix the law

Take `Omega={+,-}`, `I=[-d,d]`, and a two-coordinate skew form with oriented
Pfaffians

\[
p_+(m)=1/4,\qquad p_-(m)=m.
\]

The full source polynomial after Berezin integration is `p+eta1 eta2`.
Its saturated coefficient is exactly one, including at `p=0`. At unchanged
`r=1/2`,

\[
M_r=\max(|p|,r^2)=1/4\quad\hbox{throughout }I.
\]

Use `p_c=1` and change the base law from
`nu=(3/4,1/4)` to `mu=(1/4,3/4)`. Both normalized positive laws have the
same support and density ratio `(1/3,3)`. At **the identical mass** `m=0`,

\[
(a_\nu,s_\nu,b_\nu)=(3/16,1/16,0),\qquad
(a_\mu,s_\mu,b_\mu)=(1/16,3/16,0),
\]

and hence

\[
\boxed{C_\nu=4/3,\qquad C_\mu=4.}\tag{8}
\]

Both signed partitions stay positive on all `I`:
`Znu=3/16+m/4`, `Zmu=1/16+3m/4`. Negative `m` retains a genuinely negative
Pfaffian sector; zero `m` retains the saturated zero mode. Formula (5) gives
exactly `4` at zero, and is also attained at the negative endpoint.

| Mass | Actual `Cnu` | Actual `Cmu` | Bound (5) |
|---|---:|---:|---:|
| `-1/2592` | `2592/1943` | `864/215` | `864/215` |
| `0` | `4/3` | `4` | `4` |
| `1/2592` | `2592/1945` | `864/217` | `7768/1945` |

Two atoms are minimal for two distinct normalized laws. One Majorana pair is
minimal for nontrivial fermionic saturation. This is a minimal **inference**
counterexample with those properties, not a Wilson gauge-field construction.
It changes the base law; it does not challenge the compensated identity (4).

### 4.2 Perfect source control does not match a terminal scalar root

Take two terminal values `v=0,1` of equal probability, an internal pair
`xi1,xi2`, retained pair `chi1,chi2` and original source pair `eta1,eta2`.
Use the exact Berezin polynomial

\[
\int d\xi\,e^{\xi_1\xi_2+\eta_1\xi_1-\eta_2\xi_2+
                         F_v(m)\chi_1\chi_2}
=(1+\eta_1\eta_2)(1+F_v(m)\chi_1\chi_2),
\]

where `F0=m+d/4` and `F1=m+3d/4`. Integration orientation is
`integral xi1 xi2=1`. The full four-external-variable coefficient maximum at
`r=1/2` is exactly one on `I`, since `|Fv|<=7d/4<1`. The direct retained
term, its source contact and the highest source monomial are all present.
There is no cancellation of the vacuum. Nevertheless,

\[
m_{v=0}=-d/4=-1/10368,\qquad
m_{\rm integrated}=-d/2=-1/5184,
\]

and the integrated quadratic coefficient at the conditional root is `d/4`.
Because `(chi1 chi2)^2=0`, the integrated coefficient and its logarithmic
quadratic coefficient agree exactly. Two terminal states are again minimal
for this mismatch. This refutes root matching from source control alone.
Neither scalar in this toy algebra is asserted to be an original Wilson
Ward mass.

## 5. The actual mass and coupling windows give additional arithmetic gates

The inherited conditional root theorem has

\[
|m+\alpha_k K/\ell|\le e_N,\qquad
e_N\le C_k[(K/\ell)^{3/2}+e^{-c_kN}],\quad \alpha_k>0.
\]

For a given certified error let `h_N=min(d ell,c)` and `A=alpha_k K`.
The **whole** root enclosure is contained in `J_N` exactly when

\[
\boxed{A+e_N\ell\le h_N.}\tag{9}
\]

Its upper endpoint automatically stays below `d` under this condition.
The enclosure is strictly below `J_N` exactly when

\[
\boxed{A-e_N\ell>h_N.}\tag{10}
\]

Between these outcomes the enclosure alone does not determine actual root
membership. With a certified interval `[alpha_lo,alpha_hi]`, use `alpha_hi`
in (9) and `alpha_lo` in (10). The program checks this interval arithmetic
exactly and supplies rational bounds for `log(integer N)` by the positive
atanh series with a geometric remainder.

As `N` grows at fixed depth, `e_N ell -> 0`. Subject to the input theorem's
own thresholds, strict `alpha_k K<c` guarantees eventual inclusion and
strict `alpha_k K>c` guarantees eventual exclusion. Equality leaves the
remainder sign relevant. This is not an assertion that the actual constants
satisfy either strict inequality. The inherited lower bound
`alpha_k>=61/(81 Lambda_k)` is not an upper bound for the inclusion test.

The original convention `beta=4/g^2`, combined with B08's
`beta=4 log N`, forces `K=1`. It cannot be made small independently to pay
the conditional source tail. The inherited small-error mechanism is

\[
V_k e^{-c_0/g^2}=3^{-4k}N^{4-c_0/K}.
\]

`c0/K>4` makes this sufficient upper bound tend to zero. At equality the
all-volume bound may remain finite; below it a growing upper bound does
not prove growth of the true ratio. No numerical `c0>4` certificate at
`K=1` is supplied by #246. The smaller radius in the inherited individual
coefficient theorem is not the unchanged-radius supremum with arbitrary
spectators.

### An actual conditional-law obstruction to a kernel-independent window claim

The main-pinned [stiffness-response theorem][stiffness] is an additional
inherited input, not a result rederived here. Multiplying all October gauge
noise penalties by a fixed `rho>0`, with each exact kernel normalizer kept,
gives a conditional shift `alpha_k(rho)` that diverges as `rho` decreases to
zero. Fully integrating those normalized histories leaves every original
raw physical Ward amplitude unchanged. The conditional scalar root still
has the expansion used above, at each fixed `rho`.

This yields a strict joining corollary. Fix `k>=2` and `eta>0`, then choose
one fixed allowed `rho` with `alpha_k(rho)>=c+2 eta`. Such a choice exists
by the inherited divergence. On `g^2=1/log N`, take sufficiently large
admissible `N` so that the root theorem applies and

\[
e_N\ell\le\eta,\qquad
(\alpha_k(\rho)+\eta)/\ell\le d.
\]

Then its **actual conditional** root satisfies

\[
\boxed{-d\le m_{\rm sc}\le-(c+\eta)/\ell<-c/\ell,\qquad
       m_{\rm sc}\notin J_N.}\tag{12}
\]

The first inequality follows from the lower enclosure, and the last two
from the upper enclosure. This disproves the assertion that *every* such
conditional kernel root automatically fits the B08 supplier window, even
though the fully integrated original physical Ward functional is unchanged
by the kernel choice. All thresholds depend on the chosen fixed `rho`.
It does not locate the pinned/default-stiffness root, provide a numerical
stiffness, disprove physical tuning, or assert a uniform C14 budget at the
chosen stiffness. In particular no small-`K` source estimate is transferred
to `K=1` by this argument.

As an actual-domain check, the inherited negative-Pfaffian field at `N=432`
has mass `-9820671690445/10^17` in `J_432`, and `9|432`. This packet verifies
the membership with rational log bounds. Its sign theorem is inherited,
not recomputed here. Therefore the common bare cap cannot be made
pointwise positive by dropping negative Pfaffians. This supplies no negative
sector probability and no integrated obstruction at a tuned root.

## 6. The shortest conditional root connection needs regularity only at zeros

Fix one finite regulator and a continuous original parameter path on a
compact original-mass interval `I`. For a fixed-output claim, the path must
be an actually admitted fixed-output graph; otherwise the conclusion is
only on the declared path. Assume:

1. The complete **raw** original numerator is continuous with strict
   opposite endpoint signs (or a positively rescaled numerator with its
   normalizers justified).
2. On every candidate zero, the same-law C14 bounds give positive `Z` and
   the required original-radius source quotient. All source maps and
   contacts are covered at that same mass.
3. On those zeros, #242's actual full-current form has `W>0` and
   `rho=B/G <= (1-kappa)^2`, `0<kappa<=1`.

Then IVT supplies a zero `m*`; #242 applies at that very zero and gives

\[
\delta(m_*)\ge\kappa W(m_*)>0,\qquad
\mathfrak m_N(m_*)=0,
\]

with the declared C14 bound at the same witness. A corrected retained
determinant certificate (3) on the candidate zeros is an alternative to
item 3, not an additional prerequisite. If a nonzero cutoff error is to
be paid by the `rho` route, its additional quantitative test is

\[
\kappa\,[W/c_2^2]_{\rm lower}>\epsilon.\tag{11}
\]

There is no need for `delta!=0` away from the numerator zeros to prove
this bounded existence statement. In contrast, #241's global chart and
Schur/uniqueness conclusions have stronger hypotheses and are not imported
from it. The example `P=m^3`, `hat_delta=1` has a regular quotient at the
zero but zero slope there. An exact root also does not establish a uniform
cutoff family, fixed physical coupling, or every C14 physical-resolution
and scale quantifier. An approximate residual must still pay `N R_N`;
`R_N=1/N` fails the physical zero-mass limit.

## 7. Executable boundary and the next useful physical input

`witness.py` checks exact covariance, normalization, mass-window and source
comparison arithmetic. `--candidate` enforces a common declared law, mass
interval, coupling path, boundary, full source/contact dictionary and radius,
then checks signed intervals and sufficient numeric margins. Its successful
status is **conditional intake**, never a proof of the physical declarations.
Continuity, positivity of the original current and comparator, and exact
same-law source representation must be explicitly cited theorem inputs;
the program does not prove these citations. Missing or empty declarations
are rejected. In particular a positive upper bound on `A2` cannot substitute
for its required strict positivity.
The included passing candidate is explicitly auxiliary. `--actual` reads the
five pinned inputs and rejects the missing physical intake; the two determinant
routes are treated as alternatives. Byte checking is separate from mathematics.

The shortest next original-model supplier is a signed endpoint certificate
using (2), together with either (3) or a zero-set current-relative bound,
on one admitted coupling path. The C14 supplier must then cover the same
physical zero set with the same source radius, through (4), (5), (6), or (7)
with actual constants and actual source maps. The present five PRs do not
supply that joint set of quantities. No B08/C14 acceptance is requested.

[p241]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/04194252743676671b7a84dc607601f5f37af3db/n1/research/cliff40_20261126/16/shaoyang_bridge_20261201/bridge.md
[p242]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fbf6871ce7471c00c9fff0694faa8bd5a1161cc2/n1/research/cliff40_20261126/15/shaoyang_thermal_midband_20261201/README.md
[p245]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6e08bd5efbb9995ed377675402aa3961b269e509/n1/research/shaoyang_b08_denominator_20261201/correlated_history.md
[p246]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5bb30e5900fd62b7ee42264d974b0359404d75d/n1/research/cliff40_20261126/11/shaoyang_negative_common_domain/README.md
[p247]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6cdea086509eac8902e4d9802f6fa7638901c949/n1/research/shaoyang_b08_endpoints_20261201/signed_projection.md
[stiffness]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e071c72aa4c73ff5faa50a160e38365ca1f70cc9/n1/research/stage45_october_stiffness_response_20261128/october_stiffness_and_ward.md
