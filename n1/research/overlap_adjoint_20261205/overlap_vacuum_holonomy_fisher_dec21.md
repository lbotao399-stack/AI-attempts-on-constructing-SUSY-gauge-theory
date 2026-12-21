# Fisher transfer to the vacuum first mark and terminal quadratic

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**e0fa8ca00a0ed2c63d676ae1d869b29e3b59bb98**.

Merged PR #715 bounded the flat original-vacuum first-quartet mark and gave an
unrestricted-law transfer under a pointwise bounded log-density remainder.
This note replaces that strong comparison by one scalar residual Fisher
estimate.  It uses one power of the original massless vacuum law, retains the
physical determinant zero, and keeps the accidental low-mode displacement as
a separate cost.

## 1. Uniform curvature of the one- and two-loop vacuum reference

On the Weyl interval `0<theta<pi`, PR #715 uses

\[
 d\nu_c(\theta)=Z_c^{-1}e^{-U_c(\theta)}d\theta,
\]

\[
 U_c(\theta)=-2\log\cos(\theta/2)-4\log\sin(\theta/2)
             +cW_1(\theta),                                    \tag{1}
\]

\[
 W_1(\theta)={\pi^2\over12}-{\theta^2\over2}
                 +{\theta^3\over3\pi}.                         \tag{2}
\]

The one-loop value is `c=1`; the complete finite-colour two-loop comparator
has `35/36<c<1` for every admitted `N>=36`.  Direct differentiation gives

\[
 U_c''(\theta)={1\over2}\sec^2(\theta/2)
                +\csc^2(\theta/2)
                +c\left(-1+{2\theta\over\pi}\right)
 \ge {1\over2}.                                                \tag{3}
\]

Thus the physical Haar factor, the fourth-order massless determinant zero and
the complete one-/two-loop thermal potential form a uniformly strongly
log-concave probability measure.  The endpoint divergences in (1) are
favorable and can be obtained by monotone restriction to compact subintervals.

The Bakry--Emery logarithmic-Sobolev theorem for a probability density with
`U''>=kappa` states

\[
 \operatorname{Ent}_{\nu_c}(g^2)
 \le {2\over\kappa}\int |g'|^2d\nu_c.                          \tag{4}
\]

We use it only in this one-dimensional form.  A proof by the heat-flow
interpolation is reviewed in M. Ledoux,
[Analytic and Geometric Logarithmic Sobolev Inequalities](https://doi.org/10.5802/jedp.79),
Sections 1--2.  With `kappa=1/2`, apply (4) to `g=sqrt(f)`:

\[
 \operatorname{Ent}_{\nu_c}(f)
 \le \int {f'(\theta)^2\over f(\theta)}d\nu_c(\theta).          \tag{5}
\]

The statement extends by approximation to nonnegative densities with weak
derivative and finite right side.

## 2. From residual Fisher information to safe holonomy mass

Let `P_0^Theta` be the complete holonomy pushforward of the original massless
vacuum law.  Assume it is absolutely continuous with respect to the two-loop
reference and write

\[
 f_N={dP_0^\Theta\over d\nu_{c_N}},\qquad
 S_N=\partial_\theta\log f_N,
\]

\[
 I_N=E_0[S_N(\Theta_N)^2]
    =\int {f_N'^2\over f_N}d\nu_{c_N}.                          \tag{6}
\]

Zeros are allowed; if the weak Fisher integral is infinite the conclusions
below become vacuous rather than discarding a sector.  Equations (5) and (6),
followed by Pinsker's inequality in the event-supremum convention, give

\[
 \sup_E|P_0^\Theta(E)-\nu_{c_N}(E)|
 \le\sqrt{\frac12\operatorname{Ent}_{\nu_{c_N}}(f_N)}
 \le\sqrt{I_N\over2}.                                         \tag{7}
\]

For the safe interval `A=[pi/2,pi]`, PR #715 proved
`nu_c(A)>7/10`.  Hence

\[
 \boxed{\quad
 P_0\{\Theta_N\in A\}>{7\over10}-\sqrt{I_N\over2}.
 \quad}                                                        \tag{8}
\]

Unlike the two-sided comparison of PR #715, (8) requires no pointwise bound
on the log-density remainder.  It does require the full quadratic residual
score, which is stronger than pressure or bounded-test force information.

## 3. Exact combination with accidental-mode displacement

Retain PR #715's actual least scaled height `z_1`, flat height
`z_N^fl(Theta_N)` and localized downward displacement

\[
 \Delta_N=(z_N^{\rm fl}(\Theta_N)-z_1)_+,
 \qquad V_N=E_0[1_A\Delta_N^2].                                \tag{9}
\]

On `A`, the flat height is greater than `3/2`; therefore

\[
 P_0\{\Theta_N\in A,z_1<1\}\le4V_N.                           \tag{10}
\]

Whenever `z_1>=1`, the bounded first-quartet mark of PR #714 obeys
`B_N<=2/5`; globally it is at most one.  Combining (8)--(10) gives the
unrestricted original-vacuum inequality

\[
 \boxed{
 E_0B_N\le {29\over50}
       +{3\over5}\sqrt{I_N\over2}+{12\over5}V_N.}              \tag{11}
\]

In particular,

\[
 \boxed{
 \sqrt{I_N\over2}+4V_N\le{7\over20}
 \quad\Longrightarrow\quad E_0B_N\le{79\over100}.}            \tag{12}
\]

This is a direct sufficient criterion for the strict mean margin required by
PR #714.  It separates a holonomy-law discrepancy from accidental spectral
displacement and does not demand that either vanish.

## 4. Direct terminal-top fixed-threshold event

The same method applies without removing charged saturation.  PR #696's
one-loop terminal-top reference retains the two exactly saturated resonant
quartets and has density

\[
 d\tau_b^{\rm ref}(\theta)=\widehat Z_b^{-1}
 \cos^2(\theta/2)F_b(\theta)e^{-W_1(\theta)}d\theta,             \tag{13}
\]

\[
 810000\le F_b(\theta)\le4097^2.                               \tag{14}
\]

Use the strongly log-concave base density proportional to
`cos^2(theta/2)`.  Its potential has second derivative
`sec^2(theta/2)/2>=1/2`, so its logarithmic-Sobolev coefficient in the
normalization of (4) is four.  The perturbation is
`W_1-log F_b`.  Since `osc W_1=pi^2/6`, PR #696's exponential estimate and
(14) give

\[
 \exp\{\operatorname{osc}(W_1-\log F_b)\}
 <{6\,4097^2\over810000}<125.                                  \tag{15}
\]

The Holley--Stroock bounded-perturbation lemma therefore gives, for any
probability density `h` relative to `tau_b^ref`,

\[
 \operatorname{Ent}_{\tau_b^{\rm ref}}(h)
 \le125\int {h'^2\over h}d\tau_b^{\rm ref}.                    \tag{16}
\]

Let `P_b^top` now be the holonomy pushforward of the **complete unrestricted
terminal-top law**, including charged saturation and every accidental-kernel
component in the full denominator for this chosen terminal-top coefficient.
Here "complete" does not claim control of arbitrary independent source/contact
insertions or every other source-image family.  If

\[
 h_b={dP_b^{\rm top}\over d\tau_b^{\rm ref}},\qquad
 I_b^{\rm top}=\int {h_b'^2\over h_b}d\tau_b^{\rm ref},          \tag{17}
\]

then Pinsker and PR #696's safe-arc bound for
`S=[pi/4,3pi/4]` give

\[
 P_b^{\rm top}(S)>{1\over2000}
                   -\sqrt{125I_b^{\rm top}\over2}.             \tag{18}
\]

The charged spatially constant formula in PR #696 is not the global flat
least singular value.  Use instead the all-mode certificate, equation (7) of
the holonomy-variance note.  For the flat terminal quadratic `A_b^fl` and
`theta in S`, take `eta=pi/4` to obtain

\[
 a_b^{\rm fl}(\theta):=s_{\min}(A_b^{\rm fl}(\theta))
 \ge\left[1+{65536\over(\pi/4)^2}\right]^{-1/2}>{1\over342}.   \tag{19}
\]

The last inequality uses `pi^2>9` and
`1+1048576/9<342^2`.  Let
`a_b=s_min(A_b)` be the least singular value of the **actual** terminal
quadratic under the complete top law, and define

\[
 \Gamma_b=(a_b^{\rm fl}(\Theta_b)-a_b)_+,
 \qquad
 V_b^{\rm top}=E_b^{\rm top}[1_S\Gamma_b^2].                   \tag{20}
\]

On `S`, the event `a_b<1/684` forces `Gamma_b>1/684`.  Consequently

\[
 \boxed{
 P_b^{\rm top}\{a_b\ge1/684\}
 >{1\over2000}-\sqrt{125I_b^{\rm top}\over2}
                  -467856V_b^{\rm top}.}                       \tag{21}
\]

In particular,

\[
 \boxed{
 \sqrt{125I_b^{\rm top}\over2}+467856V_b^{\rm top}
 \le{1\over4000}
 \Longrightarrow
 P_b^{\rm top}\{a_b\ge1/684\}\ge{1\over4000}.}              \tag{22}
\]

Since `A_b=s_bD_b` with `s_b<1`, the event in (22) also gives
`s_min(D_b)>=1/684` for the actual terminal operator.  Equation (22) is a
conditional fixed-threshold implication under the unrestricted terminal-top
law.  Its absolute-continuity, Fisher and displacement premises remain
unproved; the result is an exact reduction, not closure of normalization.

## 5. One-power prediction identities and the signed-Hessian interface

Let two conditioning sigma algebras obey `F subset G`.  With the conditional
predictors of the residual score, exact orthogonality gives

\[
 \begin{aligned}
 I_N={}&E_0[\operatorname{Var}(S_N\mid G)]\\
 &+E_0[\{E_0(S_N\mid G)-E_0(S_N\mid F)\}^2]\\
 &+E_0[\{E_0(S_N\mid F)\}^2].                                  \tag{23}
 \end{aligned}
\]

The middle term is the variance of the conditional mean discarded on passing
to `F`.  It cannot be removed.  The localized displacement has the parallel
three-term identity already proved in PR #715.  Thus every variance and every
discarded predictor is retained under one power of `P_0`.

Replacing `S_N`, `P_0`, `F`, and `G` by the terminal-top relative score,
complete top law, and its nested conditioning algebras gives the identical
three-term decomposition of `I_b^top`.  Hence the direct terminal theorem
(22) does not discard a conditional-mean variance either.

For terminal-top conditioning algebras `F_top subset G_top` with `S`
measurable in `F_top`, the localized displacement also obeys

\[
 \begin{aligned}
 V_b^{\rm top}={}&E_b^{\rm top}[1_S\operatorname{Var}(\Gamma_b\mid G_{\rm top})]\\
 &+E_b^{\rm top}[1_S\{E_b^{\rm top}(\Gamma_b\mid G_{\rm top})
                    -E_b^{\rm top}(\Gamma_b\mid F_{\rm top})\}^2]\\
 &+E_b^{\rm top}[1_S\{E_b^{\rm top}(\Gamma_b\mid F_{\rm top})\}^2]. \tag{24}
 \end{aligned}
\]

Thus the terminal displacement budget also retains the variance of every
discarded conditional mean.

For a smooth positive density, integration by parts also gives the exact
relative-score identity

\[
 I_N=-E_0\left[\partial_\theta S_N
                 +S_N\partial_\theta\log {d\nu_{c_N}\over d\theta}
          \right],                                             \tag{25}
\]

provided the boundary flux vanishes; finite Fisher energy and the endpoint
vacuum zeros give the approximation form.  Equation (25) is the
one-dimensional signed-Hessian interface.  It isolates a quantity that a
future use of merged PR #709 would need to control only after a separate
conditioning and pushforward argument.  PR #709 itself does not currently
supply the holonomy Fisher bound.  Absolute values must not be taken before
the chiral and thermal cancellations.

Merged PR #711 proves that pressure and uniformly bounded `C^1` test forces
do not control this Fisher energy: its oscillatory density has bounded test
response but Fisher energy growing quadratically.  Therefore (6) is a genuine
additional estimate to be proved, not a consequence silently imported from
existing pressure or first-force estimates.

## 6. Running gain and chiral use before blocking

If the matched one-/two-loop trajectory gives the residual score amplitude

\[
 \|S_N\|_{L^2(P_0)}\le C\beta_N^{-3/50},                        \tag{26}
\]

then

\[
 I_N\le C^2\beta_N^{-3/25}.                                   \tag{27}
\]

The square root in (11) restores exactly the translated
`beta_N^{-3/50}` gain.  A persistent noncontact score contribution must carry
at least `beta_N^{3/50}` cyclic growth at fixed relative strength to defeat
it.  The two-loop trajectory note translates this to the corresponding
`(log N)^{3/50}` growth, with bounded matching remainders.

Chiral and symplectic identities enter before blocking through the physical
fourth-order vacuum zero in (1), complete quartet counting in `B_N`, and the
protected local anomaly-multiplet exclusion of such cyclic growth, under the
bounded original-vacuum norm and operator-identification hypotheses stated in
that note.  They do
not identify the full residual score or the ordered low-height displacement
with that local protected insertion.  Multilocal neutral mixing, physical
source images and contacts must still be controlled.

## 7. Stress tests and scope

* **Thermal resonance:** the reference density vanishes to fourth order there;
  its potential becomes more convex, not singular in the Fisher theorem.
* **Accidental kernels:** they are not inferred rare from holonomy; their costs
  remain explicitly in `V_N` and `V_b^top`.
* **Charged saturation:** inverse source factors cancel the vacuum zero.  They
  are excluded from (1)--(12) but retained in the separate bounded-perturbation
  reference and complete-law reduction (13)--(22).
* **Pressure:** even exact pressure control supplies neither `I_N` nor `V_N`.

The proved new results are the uniform curvature (3), the exact
Fisher-to-mark implication (11)--(12), and the unrestricted terminal-top
reduction (21)--(22).  Absolute continuity and finite Fisher energy for both
physical pushforwards, the boundary-flux/weak approximation used in (25), and
both displacement estimates are unproved.  Hence no terminal-top
least-singular probability is yet established.  The compensated `Q_N` mean,
source-image bounds beyond the complete top-law pushforward, C14--C18, coupled
trajectory, interacting limit, gate, ledger and score remain open.

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_vacuum_holonomy_fisher_dec21.py
```

for curvature, quadrature, entropy--Fisher, transfer and nested-prediction
checks.  The finite synthetic likelihood tests do not prove the physical
Fisher or displacement estimates.
