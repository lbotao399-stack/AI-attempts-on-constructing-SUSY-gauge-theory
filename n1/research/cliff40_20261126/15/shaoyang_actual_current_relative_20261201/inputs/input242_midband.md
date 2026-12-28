# Sharp thermal midband criterion for the complete electric row

Operator: Guo Shaoyang. Author: OpenAI Codex (GPT-6), 2026-11-30 UTC.
Issue #149, cliff40-15, Wilson–Majorana, bounded B08 contribution.
Base main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Independent branch: `shaoyang-susy-20261201-03`; existing owner
`lbotao399-stack` and all other branches are unchanged.

**Result:** an optimal lower bound from a current-weighted spectral midband
and a magnetic derivative budget, an exact relative criterion that can be
imported on P=0, and counterexamples separating these inputs from mere tail
or strict-Gram statements. This is a conditional analytic theorem, NOT a
proof that the interacting Wilson current satisfies its new hypotheses.
No B08/C15 completion, endpoint sign, tuned sequence or score change.

The three exact input commits and copied proof blobs are in `sources.json`.
They are open-PR evidence, not merged premises. The copies preserve bytes;
relative links inside them still refer to their original trees. Primary
imports: #236 equations (6),(19); #238 equations (9),(15),(18); #239
residual equations (1),(7). Their analytic hypotheses remain explicit below.

## 1. Full paired spectral measure

Keep 3|N, N>=36, t=N/3, |m|<=1/2592, beta_N=4 log N,
the original positive physical transfer T, Z=Tr T^N, all four spinor
outputs, both temporal arcs and the complete source marks M_X=T_X.
No canonical density, temporal clover, cubic/contact term is deleted.
For real coherent-adjoint source combinations define

    H(X,Y) = Re sum_{p,r,s,a} w_rs conj(M_X[a,rs,p]) M_Y[a,rs,p] /(N^3 Z),
    w_rs = (r^(t-2)s^(2t-2)+r^(2t-2)s^(t-2))/2.

Here r,s stand for eigenvalues in each common momentum p, not state
indices; the sum retains independent state indices and EVERY p. Symmetrizing
is valid for the full coherent-adjoint combination, not for an isolated
ordered boundary leg. H(chi,chi)=c2. Define u=|log(r/s)|, including u=0,
and

    d_t(u)=sinh(u) tanh(t*u/2).

Directly subtracting the t+1 and t-1 arc weights yields the positive
bilinear form Q(X,Y) obtained by multiplying each w_rs by d_t(u).
Thus Q=-partial_0^c H at the prescribed cut, G=Q(chi,chi)=G_+>0,
B=Q(chi^B,chi^B), R=Q(chi^E,chi)=A+C. This also follows from the finite
commutator sum in #238 (9). Equal energies remain with derivative weight
zero; their H weight is NOT discarded from c2.

For 0<ell<h<infinity, let I={ell<=u<=h}; the other two regions are retained
in all observables. Write H_I,Q_I for partial sums used only in estimates.
Set

    mu=H_I(chi,chi)/c2, k=d_t(ell), g0=k*mu,
    g=G/c2, b=B/c2.

Since d_t is increasing on u>=0 (differentiate both nonnegative factors),
g>=g0. The nontrivial supplier is mu>0 with a quantitative lower bound
on the actual same-mass current, and b small relative to g0. This is not
a gauge-energy distribution or an unweighted Haar band mass.

## 2. Optimal shifted-square bound

Put S=chi^E+chi^B/2=chi-chi^B/2. Keeping both mixed traces gives exactly

    R=Q(S,S)-B/4=G-Q(chi,chi^B).

Cauchy–Schwarz gives R/c2 >= g-sqrt(b*g). Minimizing over every g>=g0
proves the sharp scalar-data bound

    R/c2 >= L(g0,b),
    L(g0,b) = -b/4                         if g0<=b/4,
              g0-sqrt(b*g0)               if g0>=b/4.             (1)

The derivative of g-sqrt(bg) vanishes at g=b/4. Equivalently apply reverse
triangle to the shifted square, with its positive-part convention; dropping
the positive part would be an error. At b=0 the second branch is g0.
For b>0, (1) guarantees a positive row precisely when g0>b. At P=0,
#238 (18) imports this directly into the ORIGINAL determinant:

    delta/W = R/G >= 1-sqrt(b/g0)>0,       if g0>b,                 (2)
    W=c1*partial_0^c c1-c2*partial_0^c c2>0.

For a desired margin epsilon in (0,1), b<=(1-epsilon)^2*g0 suffices.
No upper spectral tail bound is needed for (2). The upper cutoff h serves
to identify an estimable band, not to bound G from above. Constants may
depend on N,m; a uniform conclusion requires the same inequality uniformly
on the actual candidate mass set. On P=0 only, not off that set, (2) is the
stated determinant implication.

Sharpness is for the relaxed scalar data g>=g0 and b, not for every fixed
(ell,h,mu), and not a construction of a Wilson counterexample. At a single
frequency with g=g0 and B parallel to chi, equality is attained in the
second branch. In the first branch use g=b/4: the minimum is -b/4.
Additional band constraints may improve this relaxation: for example mu=1
also forces g<=d_t(h), which can exclude that minimizer. Strict positive
2-by-2 derivative Gram can approach equality by arbitrarily small orthogonal
source perturbations. Accordingly strict positivity alone cannot improve
these non-strict sharp constants. Particular physical constraints may.

## 3. What is genuinely importable

The exact dimensionless relative supplier is

    rho=Q(chi^B,chi^B)/Q(chi,chi),
    R/G>=1-sqrt(rho).

Unlike the absolute magnetic bound, rho is unchanged when both physical
source marks are rescaled. A midband supplier yields rho<=b/g0. Alternatively
one can estimate rho directly, without resolving a band.

For a complete approximate magnetic mark B0 and a proved identity
M_B=M_B0+L1+L2, let rho0=Q(B0,B0)/G and eta=Q(L1+L2,L1+L2)/G.
Then sqrt(rho)<=sqrt(rho0)+sqrt(eta). The sufficient condition
sqrt(rho0)+sqrt(eta)<1 gives a positive original row on P=0. In eta,

    Q(L1+L2,L1+L2)=Q(L1,L1)+Q(L2,L2)+2 Re Q(L1,L2).

For ordered legs use the original unsymmetrized thermal matrix and its
neighboring-time difference on the FULL coherent-adjoint sum, or equivalently
the paired positive form on that full sum. One must not assume an isolated
leg has the adjoint symmetry used in section 1. The triangle inequality
applies to the positive spectral form on complete columns; defining that
positive form for individual legs by the same paired weights is harmless,
but it need not equal their separate unsymmetrized physical derivative.
Both exterior thermal factors remain. This is an interface, NOT a claim that
the #236 boundary remainder is itself a magnetic error: that full operator
identity must be supplied before using it. It can likewise be used for a
proved approximation to S, with

    Q(S,S)/c2 >= (sqrt(Q(S0,S0)/c2)-sqrt(Q(L1+L2,L1+L2)/c2))_+^2.

This specifies the relative mixed-trace quantity a boundary calculation must
actually deliver. A source-free norm or principal derivative estimate is
insufficient. All independent histories in products of readouts remain
independent; no product of traces is replaced by a single trace.

## 4. Why tails alone do not close the gap

Three different claims must be distinguished.

* Correct: if BOTH tails are bounded relative to c2, including all zero-gap
  atoms in the lower tail, by a_L,a_H with a_L+a_H<1, then
  mu>=1-a_L-a_H. Substitution in (1) is legitimate. Calling such hypotheses
  'no midband mass' is misleading: they supply it by subtraction.
* False: upper-tail decay and a bound on the small POSITIVE-gap mass exclude
  a zero-gap atom. Take mass 1-epsilon at u=0 and epsilon at u=ell. Both
  the positive lower tail (0,ell) and upper tail vanish, while mu=epsilon
  and g=epsilon*k tend to zero. Every complete momentum block may carry
  a copy of this measure, so strict sector nonvanishing does not help.
* False: absolute lower and upper tail upper bounds imply relative mu>0.
  Scale a source whose entire mass lies below ell by z>0. All absolute
  tails become arbitrarily small as z->0, while mu remains zero. Even
  genuine relative band control of chi does not control magnetic alignment:
  B=(1+epsilon)chi and E=-epsilon chi gives R/G=-epsilon. Add a small
  orthogonal unequal-energy transition to B and subtract it from E to make
  the (E,B) derivative Gram strictly positive without changing R/G.

These are auxiliary complete finite thermal-trace counterexamples to the
inferences, not physical Wilson laws. They keep both arcs and all their
state sums. They do not contradict the inherited physical strict-Gram proof.
A full three-state odd-source example is replayed using exact rationals in
`verify.py`; duplicating it over momentum sectors preserves each conclusion.

## 5. The existing absolute bound and the endpoint stress test

#239 gives B < U_N=min(156,4992/beta_N)/(25(1+m)t).
It can be used in (1) with b=U_N/c2, and in (2) if k*mu*c2>U_N.
At the fixed positive endpoint m=1/2592, the imported actual frequency theorem
has log(G)/N -> -log(2593/2592)/3<0. Since k*mu*c2<=G and U_N has only
polynomial/log decay, k*mu*c2>U_N fails eventually for EVERY choice of band.
Thus optimizing a band cannot rescue this sufficient test at that endpoint.
This is a new direct obstruction to that *budget-based route*, not to the
actual sign or to rho<1 using the actual B. Replacing U_N by the actual
magnetic derivative, or proving its current-relative bound, remains viable.

## Acceptance and next estimate

Written analytic results: (1), (2), relative-error interface, exact scope of
tail subtraction, endpoint impossibility for the absolute-budget test.
Finite evidence: rational paired thermal identities, counterexamples and
mixed-leg tests only. No interacting Haar integral or actual spectrum was
computed. No Lean declarations/build. Reviewer report is separate; no
external human refereeing is claimed. Original B08 criterion still requires
an interacting tuned bare trajectory in the common transfer/blocking domain;
C15 still requires all output-to-next-input conditions. Neither is supplied.

Next supplier: on an admitted same-mass set containing a candidate zero,
prove rho<=1-epsilon (or the stronger margin-specific square), or prove
mu and b with b<(1-epsilon)^2*k*mu. A lower thermal-current anchor must be
weighted by the actual c2, not by the pointwise witness of #236.
