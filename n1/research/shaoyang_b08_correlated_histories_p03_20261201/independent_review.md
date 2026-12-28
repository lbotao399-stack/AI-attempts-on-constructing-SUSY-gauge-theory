# Distinct internal AI review of the P03 packet

Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked agent
`/root/independent_review`, under human operator Guo Shaoyang.
Date: 1 December 2026, Asia/Shanghai.

This is an internal AI review. It is not external human refereeing or
formal proof verification. The reviewer did not author the submitted
proof notes or programs; review corrections and independent derivations
were communicated to the authors before this signed report.

## Verdict and scope

**PASS as a bounded research draft at the exact files bound in
review_bindings.json. No unresolved mathematical objection was found
within the claims and qualifications below.**

The packet proves new exact reductions and quantitative inequalities
for the original shared-exterior construction, an actual positive-mass
Wilson-loop counterexample to universal covariance suppression, an
actual two-history inverse-Pfaffian second-moment obstruction, and
explicit finite-regulator fractional-moment estimates.

It does **not** prove that the specific B08 covariance correction is
smaller than #223's cutoff error, give a nonzero lower bound for the
original integrated Ward determinant on a tuning window, identify a
tuned mass, or prove inverse moments of the deterministic scalar
delta_N(m). It supplies no numerator endpoint or critical trajectory.
Those exclusions are essential to this verdict. No score, acceptance
criterion, owner, regulator or source-normalization change is accepted.

## Inputs and exact-byte review

The reviewer read the repository instructions and frozen B08 criterion,
the four new proof notes, README, all five checking programs, the task
and protection manifests, and the defining portions of the imported
source proofs. The ten imported files were independently compared
byte-for-byte with `git show COMMIT:PATH` using the full pins in
sources.json. Every comparison matched; the printed Git blobs agreed.

The input commits are:

- main: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
- PR #245: 6e08bd5efbb9995ed377675402aa3961b269e509.
- PR #223: c9db87beb60f435f279905616445aeb4fd897132.

Imported analytic theorems, including the complete helical crossing and
local Pfaffian sublevel theorem, are used at their stated scope. This
review does not describe their finite replays as proofs of their
arbitrary-volume statements. review_bindings.json fixes the ten input
files, four new proof notes, five programs, README and three manifests:
23 reviewed files in total. Publication metadata and this review's own
files are deliberately excluded from the binding list.

## Independent mathematical checks

### 1. Gauge invariance, forests and cycles

Every complete current coefficient is invariant under the original
vertex gauge group: the clover and gluino color transformations cancel,
the full adjoint Majorana change of variables has determinant one, and
the real antiperiodic seam sign commutes with periodic vertex gauges.
This holds before gauge integration, including on kernel strata.

A rooted spanning forest gives a triangular Haar-preserving coordinate
change. Its tree coordinates factor as independent Haar coordinates;
the conditional amplitudes depend only on the chord holonomies.
For a forest there are no chord variables, so both covariance terms
vanish separately. This shares only redundant gauge coordinates and
does not turn an unknown determinant mean into a lower bound.

For a cyclic exterior, varying its r chords changes at most p_H<=6r
original plaquettes. Their action oscillation is at most 2p_H.
The marginal density-ratio bound exp(2 beta p_H) follows before and
after integration of every remaining link. No plaquette product law
or conditional Pfaffian positivity is assumed.

### 2. Poincare and the signed covariance difference

The original generators -i sigma_a/2 give Haar spectral gap 3/4.
Density comparison therefore gives C_H=(4/3)exp(2 beta p_H), with
one density-ratio factor, not its square.

For complex centered two-vectors, the antisymmetric bilinear
covariance is bounded by their ordinary complex L2 norms. Subtracting
a scalar multiple lambda F from G leaves it unchanged because
Cov(F_1,F_2)=Cov(F_2,F_1). Minimizing the complete derivative energy
at lambda=J_FG/D_F gives

    |C(F,G)| <= C_H sqrt(D_F D_G-|J_FG|^2).

D_F=0 implies that F is constant, hence the covariance is zero.
Lambda may depend on fixed regulator parameters but must be constant
in the cycle coordinates. The negative control F=(1,h), G=hF has
C=-Var(h), so a variable lambda cannot be dropped. The new derivative
Gram is not the sewn physical-current Gram.

### 3. Full conditional derivatives and source degree

Differentiating the actual conditional density gives
E(Xf|K)-beta Cov(f,XA|K). The second term is necessary.
Each of the six incident plaquettes contributes at most 1/2 to
|X_e^a A|. Thus the variance allowance is 9 per generator, and
summing three generators on r chords gives 27r; the squared
two-term bound has coefficient 54 beta^2 r.

The pinned full-minor degree theorem uses the rank-two Wilson spin
projector and exterior powers of two adjoint copies. It gives an
even quaternion polynomial of degree at most four for every fixed
coordinate minor. The two actual clover rows add at most two to
the degree in any one link. Therefore the full a_i,b_i have degree
at most six, whose largest original Casimir is 12. Conditional
density comparison gives E_H(f)<=12r exp(12 beta)E_q|f|^2 and the
stated bound with (sqrt(12)exp(6 beta)+sqrt(27)beta)^2.

These are bounds on full shared-gauge source second moments.
Neither their finiteness nor the physical current's positive norm
supplies the missing smallness at the current normalization.

### 4. Actual-law loop lower bounds

The gauge-only one-link density has oscillation at most 12 beta,
giving Var_q(tr U_C/2)>=exp(-12 beta)/4 for a simple shared loop.

On the nonnegative mass range, the source positivity theorem makes
the full physical Majorana marginal a probability. The sharp
per-link Pfaffian degree belongs to the even S^3 harmonic space
of degrees 0,2,4, of dimension 1+9+25=35. Its reproducing kernel
has diagonal 35 and absolute value at most 35. For a nonnegative
conditional polynomial p this proves sup p<=35 integral p.
The quaternion-coordinate density bound and the interval argument
then give variance at least 1/(32*35^2), before the gauge tilt.
Consequently the stated physical lower bound is N^(-48)/39200.

The identically zero conditional Pfaffian slices have zero physical
marginal mass. The proof applies to all other slices. It asserts
physical positivity only for m>=0. This is a counterexample for
generic loop covariance suppression on the original interacting
measure, not a lower bound for the specific B08 antisymmetric
covariance.

### 5. Physical two-history inverse tail

The imported regular crossing has p=0, dp!=0 and the complete
K_delta(U_*,U_*)!=0. Therefore its determinant subtraction does
not remove the double pole. In two independent crossing charts,
the actual absolute physical weight is |st| times a smooth positive
density. Direct integration over all four sign quadrants yields

    integral |st| 1{|st|<k/R}
      = (k/R)^2 [1+2 log(abR/k)].

The variable-coefficient argument by localization, uniform
continuity and dominated convergence gives the exact coefficient
2I_f. Both the vacuum normalization and integrated-current
normalization are retained; multiplying by C_N changes the tail
coefficient by C_N^2. The truncated second moment has leading
coefficient 2C_N^2 I_f times (log R)^2.

The first absolute moment of the physical estimator is globally
finite by polynomial compactness. The local moment threshold at
these regular crossings is exactly q=2, and no finite centering
repairs its second moment. No global finiteness for all q<2 is
inferred from the local chart.

The helical source requires u->0 and N^(-2)=o(u). Nonexceptional
u in [1/(4N),1/(2N)] satisfies both. At N>=1296 this interval lies
inside the same #223 mass window; 1296 is only an elementary
inclusion threshold. The crossing theorem's asymptotic onset
remains unspecified, and no named alpha or tuned mass is certified.

### 6. Fractional moments and the original cutoff scale

Applying the imported sublevel theorem to all 4N^4 links gives
a_N=1+1/(16N^4). The layer-cake split yields
[a_N/(a_N-q)]L_N^(q/a_N), and independence correctly squares this
factor for the two-history estimator. The exponent q_N used in
the note satisfies a_N/(a_N-q_N)=32N^4+2.

The one-link q<5/4 bound retains both actual exterior-dependent
Pfaffian scales. Integrating that conditional bound requires a
new exterior inverse-moment estimate; the packet does not drop it.
The all-link guaranteed range above one shrinks as N grows.
These results are consistent with the physical q>=2 divergence.

At beta_N=4logN the cycle comparison contributes rate 8p_H/N,
or the coarser 48r/N, at speed NlogN. The required inequalities
rho>5/2+8lambda or rho>alpha+8lambda have the correct direction.
The packet explicitly compares certified upper-rate envelopes:
it does not infer a ratio to an unknown exact omission error.
The independent-history center-lift cutoff is not transferred to
a shared-exterior cutoff without checking its representation and
gauge invariance.

## Corrections requested and verified

The reviewer requested three concrete corrections and reread them:

1. Replace a hardcoded external /tmp source path in
   verify_product_tail.py by the vendored input relative to
   __file__. The published checker is now portable within this packet.
2. State p=Pf(CD_W)/Pf(C) explicitly, with the same normalization
   for every complete source coefficient.
3. Correct the phrase "negative u" to negative masses with
   positive u in m=-u; state the source's mass regime and the
   shared-window inclusion without inventing a finite onset.

The stronger source degree, complete conditional derivative and
constant-in-cycle alignment restriction were separately checked.
There is no unresolved correction request at the bound bytes.

## Actual independent CPU replay

Executed through the already authorized RDC device
MacBook-Pro-3.local, from the isolated repository:

    cd /tmp/shaoyang-susy-pro-20261201-p03
    /tmp/shaoyang-susy-01-venv/bin/python3 -I -B n1/research/shaoyang_b08_correlated_histories_p03_20261201/verify.py

Environment: Python 3.14.7, SymPy 1.14.0, CPU only.

Result: PASS for all four exact programs, all ten immutable source
files and all ten protected inherited files. The aggregate checker
reported zero packet writes and no GPU use. At this pre-binding
replay it correctly reported zero reviewed-file bindings because
this report and its binding file were written afterwards.
The independent git-source comparisons also passed for all ten
input files.

The programs verify the finite identities and integral calculations
they execute. They do not evaluate the interacting N=36 integral,
establish a cutoff-uniform determinant margin or award scientific
credit. Repeated author and reviewer runs are replays of the same
checks, not extra primary evidence.

Signed: ChatGPT, GPT-6 Astra Pro, /root/independent_review.
