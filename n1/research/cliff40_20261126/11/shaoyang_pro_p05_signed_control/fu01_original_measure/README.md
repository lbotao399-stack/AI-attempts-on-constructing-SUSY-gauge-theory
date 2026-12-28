# C14 FU01: actual normalized reweighting and the remaining signed loss

Human operator: Guo Shaoyang. Authors: ChatGPT GPT-6 Astra Pro, root and the
three separately attributed agents in the proof files. This continues
PR #256 on its original branch. Only this new directory is written;
the shared index, main, scores, ownership and prior P05 files are unchanged.

## What this round establishes

**There is now an original-law local reweighting bound independent of N:
the conditional density range is at most 81.** It retains the original
signed denominator and every canonical source coefficient. It also gives
a very small actual integral upper bound for the already-certified negative
neighborhood and its full gauge-plus-center orbit. The remaining negative
sector has no new bound sufficient for the requested global ratio or
scale-uniform conclusion. The spatial-ramp bottleneck for the full C14
ratio is not closed.

| New result | Exact statement | What is still needed |
|---|---|---|
| Actual one-link reference | Conditional mean of w is one; conditional sup(w)/inf(w)<=81 for every exterior, N>=3 and the full negative mass cap | Signed conditional Pfaffian/cofactor moments and their actual exterior expectation |
| Known negative neighborhood | At N=432, beta=4 log432, both its negative-loss and canonical-source contributions divided by the physical Z are <10^(-5000000000000), uniformly for 0<=t<=1/2592 | The rest of the negative sector and complete physical source dictionary |
| Full gauge-plus-center orbit of that neighborhood | The same actual contributions are <10^(-3300000000000); a direct all-site SU(2) net pays for all gauge and link-center choices | Coverage of the remaining negative sector; a physical source-map multiplier remains explicit |
| A slice-measurable change of law | The signed vacuum marginal obeys (E[P given the slice])_-=0; E[P_- given the slice] need not vanish | The deleted-slice denominator and conditional source-excess tail |
| Actual global density obstruction | After exact center integration, every box still has b/a>=cosh(beta)^(3V)>=N^(9V) at beta=4 logN | The joint signed tail; wide range alone does not refute the optimized dual |

All original Wilson gauge factors, periodic gauge/spatial boundary,
antiperiodic Majorana time seam, charge orientation Pf(CD)/Pf(C), zeros
and saturation are retained. The uniform statement concerns the *local
conditional density*, not a uniform global source quotient.

## 1. Same physical witness and exact normalization

Inputs are #256 at 84406798eefa2d598621201d330361614a3e9d10,
#246 at e5bb30e5900fd62b7ee42264d974b0359404d75d and
#260 at cdb55837522bedf2bc352cfccf98e98823350bd8.
Main was read at e071c72aa4c73ff5faa50a160e38365ca1f70cc9;
the frozen rubric remains b1ad828db63243a62941cc7416fe970710ffc654.
Related issues #145 and #14 retain their existing ownership and scope.

Write V=N^4, physical m=-t, 0<=t<=1/2592. On the common #260
beta=4 logN witness also require t<=3/(25 logN). No unknown physical Ward
root or critical-trajectory containment is inferred.

Choose only an auxiliary positive mass s=t+4/V and the original
positive Pfaffian p_s. Let
$$
d\mu_s=Z_s^{-1}e^{-\beta S}p_s\,dU,\qquad
P=p_{-t}/p_s,\qquad M=\mathcal M_{1/2}/p_s.
$$
The inherited all-degree lemma gives
$$
-1\le P\le1,\qquad |P|\le M\le1.
$$
For one original link u and its actual exterior eta, let Q_eta be the
pure Wilson heatbath and pi_s the actual exterior marginal of mu_s.
Then
$$
d\nu=\pi_s(d\eta)Q_\eta(du),\qquad
w={p_s(\eta,u)\over E_{Q_\eta}p_s(\eta,u)},\qquad
E_\nu(w\mid\eta)=1,\qquad w\,d\nu=d\mu_s,
$$
so the requested quantities are exactly
$$
E_\nu(wP)=Z_{-t}/Z_s,\qquad
{E_\nu(wM)\over E_\nu(wP)}
={\int e^{-\beta S}\mathcal M_{1/2}\,dU\over Z_{-t}}.
$$
No partition function, outside density or conditional mass root is
replaced by one. The physical mass remains -t.

The new rank-eight single-link estimate proves
$$
{\sup_u p_s(\eta,u)\over\inf_u p_s(\eta,u)}
 \le(1+2q_N)^4\le81,\qquad
q_N={3\over4}+{1\over Vs}\le1.
$$
Consequently 1/81<=w<=81 and the conditional endpoint ratio is <=81,
not 81^2. Across different exteriors only the former global interval is
proved. The exact same-law conditional supplier is given in
[normalized_dual.md](normalized_dual.md); the physical proof is
[density_bounds.md](density_bounds.md).

For the full physical transport/contact dictionary, write its raw
envelope as mathcal M_T and use M_T=mathcal M_T/p_s in these formulas.
Its coefficients and source radius stay inside the expectation;
the canonical bound M<=1 is not assigned to M_T.

## 2. A completed upper bound on the original negative patch

Keep the already-certified product neighborhood around the original
N=432 field, with fundamental link radius
epsilon=9/3200000000000000. Its old inertia proof is imported, not rerun.

Every actual full-link conditional of mu_s satisfies
$$
\mu_s(U_\ell\in B_\epsilon\mid U_{\ne\ell})
\le3240(1+24\log N)^{3/2}\epsilon^3 .
$$
These bounds can be iterated without independence. At N=432 the right
side is <10^-36, hence the product patch has mu_s probability
<10^(-5015306502144). The true signed thermal denominator satisfies
$$
Z_s/Z_{-t}\le
\exp\!\left({12Vt+24\over1-t}\right)
<\exp(162000000)
$$
throughout 0<=t<=1/2592. Therefore
$$
\frac{\int_{\mathcal B_\epsilon}e^{-\beta S}(-p_{-t})_+\,dU}{Z_{-t}}
\le
\frac{\int_{\mathcal B_\epsilon}e^{-\beta S}\mathcal M_{1/2}\,dU}{Z_{-t}}
<10^{-5000000000000}.
$$
This first bound concerns the fixed-center 4V-link product ball in the
actual interacting law. Its sign is known throughout only the inherited
tiny mass interval; the upper bound on its negative part holds on the
entire displayed cap. For a different full physical envelope the
corresponding bound retains kappa_B=sup_B M_T=sup_B(mathcal M_T/p_s).
No claim is made for the entire event p<0.

The new CPU certificate also evaluates an actual pure-gauge temporal-link
heatbath moment at the original field:
145.6422135857<kappa<145.6422135858 and
0.979613357<E[(hhat dot q)^2]<0.979613358.
The signed global cofactor coefficients have not been integrated by that
calculation. The proof explains the exact degree-eight one-link moment
interface and why absolute values/maxima cannot be moved through it.

### 2.1 Paying for the full gauge and link-center orbit

[gauge_orbit_patch.md](gauge_orbit_patch.md) extends the estimate to
the union of that neighborhood under every local SU(2) gauge transform
and every independent link-center flip. It does not assume that the
Wilson gauge weight is invariant under independent center flips.

A maximal epsilon/2-net in SU(2) has at most 768/epsilon^3 points.
Approximating the gauge matrix at every site covers the orbit by at most
(768/epsilon^3)^V product sets, each imposing two radius-2epsilon caps
per link. A sharper pure-gauge heatbath bound gives, with
A_N=(1+24 log N)^(3/2),
$$
\mu_s(\text{orbit neighborhood})
\le (768/\epsilon^3)^V
       \min\{1,31104 A_N\epsilon^3\}^{4V}.
$$
The conditional cap bound is iterated without assuming independence.
The canonical envelope is bounded by p_s before taking gauge orbits,
so its coordinate maximum need not be gauge invariant.

At N=432 and the original epsilon, the factor per V is <10^-96.
Including the true signed denominator cost on the whole mass cap gives
both the orbit's negative-part and canonical-source contributions
divided by Z_{-t} strictly below
$$
10^{-3300000000000}.
$$
The full physical source envelope retains its explicit orbit supremum
kappa_orbit=sup_orbit(mathcal M_T/p_s).

There is also an analytic N-dependence statement, not an extrapolation
of the N=432 computation. For any centers U_N and epsilon_N=c/N^2,
the logarithm of the same bound is at most
-18V log N+6V log(1+24 log N)+O_c(V), uniformly on the mass cap.
This controls shrinking orbit neighborhoods. It says nothing about
whether those neighborhoods cover the complete negative sector.

## 3. Why the more global cuts do not yet pay the ratio

[conditional_split.md](conditional_split.md) applies the inherited
positive spatial-slice marginal to a genuine normalized removed-slice
Wilson density. The integrated signed marginal obeys
(E[P given the spatial slice])_-=0 before its measurable weight is
applied; E[P_- given the slice] need not vanish. However its exact
essential density range is
N^(24N^3), or 432^1934917632 at the original regulator. The removed-slice
denominator is a separate quantity; the homogeneous ramp bound is not
assigned to a trace with an arbitrary slice insertion.

A center reflection gives a real weighted spatial-action tail,
$$
E[G;A\ge3V+x]\le e^{-2\beta x}E[G;A\le3V-x],
$$
including G=(-P)_+. But the old negative neighborhood lies below
A<3V/80000000. This tail does not control that low-action remainder.

[obstruction.md](obstruction.md) then quantifies the residual range
after the already-known complete center disintegration:
$$
b/a\ge\cosh(\beta)^{3V}\ge N^{9V}.
$$
The new witness uses actual constant SU(2) links with three zero-trace
plaquette orientations. Continuity and full reference support turn the
point comparison into an essential-range theorem. At N=432, the
lambda=0 signed-loss bridge would need
$$
E(P_-)/EP<1/(432^{313456656384}-1).
$$
The old scalar budgets cannot certify this condition. This rejects that
particular use of the range bound; it does not reject the optimized
normalized dual or imply a negative physical partition.

## 4. Next actual quantity

For the local reference, the conditional ratio bound 81 can enter the
sharp normalized optimization directly. Let u_P(eta) solve
$$
81E_{Q_\eta}(-P-u_P)_+=E_{Q_\eta}(u_P+P)_+ .
$$
A useful new denominator supplier is
delta_N=-E_{pi_s}u_P>0. For the full source ratio also retain the analogous
conditional positive-part integral of M_T-rP. The one-link polynomial
moment formula gives E_Q(wP)=E_Q p/E_Q p_s once its global cofactor
coefficients are supplied. It does not replace E_Q(p/p_s), or its
positive-part integrals, by a ratio of polynomial moments. Controlling
the actual exterior average of E_Q(wP) is an alternative to the
range-only sufficient test. Neither set of global cofactor/tail bounds
is supplied here.

The two cuts must not be combined silently: slice positivity integrates
almost all links; the bound 81 conditions on all other links. The proof
does not substitute one sigma-field or exterior law for the other.

## Verification and review

Only the four new research programs were executed; no old finite-box positive
case or original N=432 inertia replay was rerun.
~~~sh
P=n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/fu01_original_measure
python3 -I -B "$P/verify_conditional_split.py"
python3 -I -B "$P/verify_obstruction.py"
python3 -I -B "$P/verify_density_bounds.py"
python3 -I -B "$P/verify_gauge_orbit.py"
~~~
Exact outputs, input/output hashes and commands are in
[RECEIPT.md](RECEIPT.md) and manifest.json. Distinct-agent reviews state
their scope and attribution; the prior head's external review is not
counted as a review of this followup.

The shared index is intentionally not regenerated, following the user's
explicit current instruction. Its existing bytes are preserved. This
remains a bounded draft contribution with no C14, scoring or merge claim.
