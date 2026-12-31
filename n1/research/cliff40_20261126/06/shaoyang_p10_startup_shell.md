# P10: actual October startup-shell jets and signed comparison

Guo Shaoyang / ChatGPT, GPT-6 Astra Pro. Bounded contribution to cliff40-06
(Issue 140) and cliff40-14 (Issue 148), Wilson–Majorana, unchanged C16.
Existing human owner Li Botao is preserved. Primary derivation: root and
the shell_jets assistant; independent source audit: c16_sources; separate
rank supplement: shell_alternative. The independent AI review is recorded
separately and is not human refereeing or formal verification.

Branch: shaoyang-susy-pro-20261201-p10. Input main:
e071c72aa4c73ff5faa50a160e38365ca1f70cc9. Starting PR 248 was read at
93ce12ff09e7088925765abcf4da5fb15742d524. Exact provenance, validation and
remaining gates are recorded in the accompanying P10 files.

New results: direct all-order jets of the complete actual first-shell
interaction; an inverse-free continuation conditional on the later signed
denominator; and a signed comparison against the same pure-gauge shell.
No low-jet match or preserved gap is used to infer high gauge derivatives.

## 0. Exact input and scope

Repository main input: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
The first-shell fermion conventions are those of
`n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md`
and `.../body_soul/reality_and_complete_sources.md`, especially (15)--(16)
of the first and (17)--(20) of the second.

The actual October gauge kernel is the one in
`n1/research/october_route_20261125/w5_soul_step/review/october_kernel_positivity.md`,
original publication input `aac65b7e7e20d09d761487254c62fb962c06301c`.
Its underlying definitions were separately read at
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/YM/RG/Block.lean`, lines 32--79,
and `YM/Gauge/MatrixGroup.lean`, lines 111--144. In particular the
prediction and tag likelihood depend on the fine field and all tags, but
not on the output field. The original branch hypothesis
`S.patch.Branches S.kernel G` is retained. No replacement gauge kernel is used.

This note proves finite-volume, supported coarse-link jets for the actual
first interacting output, and a signed extension expressed in terms of its
actual denominator. It does not prove summability over the insertion
positions, a thermodynamic limit, an October reset drift, or admission of a
second shell. Positivity below concerns the partially integrated body with
the retained Grassmann field set to zero; it does not concern the final
physical vacuum integral after integration over that field.

All coarse gauge derivatives hold beta, m, the penalty, StepData and the
original source rows F fixed. Mixed mass/coupling derivatives of the reset
map are separate estimates.

More precisely, fix any given ratio-three StepData satisfying the
original Branches hypothesis. Patch permits the ratio three, but Branches
is itself an inherited proof obligation. This packet does not construct
a new Branches witness or assert that the current UV calendar admits
that ratio-three step. The integrals estimated below use that literal
kernel under its stated original hypotheses.

## 1. Original kernel and its holomorphic coarse-link dependence

Put `a=beta*S.kernel.penalty`, with `beta=4/g_a^2>=0`. Let `T` be the finite
set of *all* site and bond tag choices. With the source's notation,

    K(U,V) = sum_t likelihood(U,t) noise_t(U,V),
    noise_t(U,V) = penaltyZ^(-N_e)
      exp[-a sum_e price(V_e prediction_e(U,t)^(-1))],
    N_e=4 V_c.

Here `likelihood>=0`, `sum_t likelihood=1`, and `penaltyZ` is the original
strictly positive Haar normalizer. It is never replaced by its value at a
selected fine field. For SU(2), `price(W)=1-Tr(W)/2` on the real group.
The holomorphic extension uses `1-Tr(W)/2`; it does not holomorphically
continue a complex conjugation.

Fix a real coarse field `V0`. For an ordered list of marked coarse links
and directions `(e_j,A_j)`, where `A_j` is anti-Hermitian and traceless,
take

    V_e(z) = [product over j with e_j=e, in increasing j order]
                    exp(z_j A_j) V0_e.

Let `|A_j|=||A_j||op`, equal to the usual Pauli-vector length. On
`|z_j|<=r_j`, define

    s_e = sum_{j:e_j=e} r_j |A_j|,
    H = a sum_e (exp(s_e)-1).

Uniformly in every fine configuration and every tag,

    |log(noise_t(U,V(z))/noise_t(U,V0))| <= H,
    |k_z(U,t)| <= exp(H),
    |k_z(U,t)-1| <= exp(H)-1,                           (1)

where `k_z` is that noise ratio. The logarithm in the first line means the
explicit difference of exponents, so there is no branch ambiguity.

Proof: the product exponential differs from the identity in operator norm
by at most `exp(s_e)-1`. Multiplication by the two real unitary matrices
`V0_e` and `prediction_e^(-1)` changes neither that bound nor the trace
bound `|Tr B|/2<=||B||op`. Sum the edge exponents and exponentiate. Neither
the generally nonanalytic fine-field tag selection nor fine-field jets
are differentiated. The factor `penaltyZ^(-N_e)` cancels in `k_z` only;
it remains in the actual base measure.

For the convention `L_A f(V)=d/dt f(exp(tA)V)|0`, the mixed derivative of
this chart realizes `L_An ... L_A1 f`. The order of the exponentials is
therefore part of the statement. No gauge derivatives are commuted.

For one real path `V_e(t)=exp(tA_e)V0_e`, use

    H(R)=a sum_e (exp(R|A_e|)-1).

This gives repeated directional jets, a distinct statement from the
ordered word formula above.

## 2. A signed, inverse-free source theorem

Let `A_U(xi)` be the complete, even, unnormalized finite exterior-algebra
polynomial produced by the fine Berezin integral. It may contain all
original sources and retained fields, with every contact and saturation
coefficient. Write `A_U=a0(U)+Aplus_U`. No division by `a0(U)` is made.
In particular `a0(U)=0` with `Aplus_U!=0` is allowed.

Fix a submultiplicative weighted coefficient l1 norm on this exterior
algebra. All weights are positive. Define the literal base integrals

    Z0 = integral dU sum_t likelihood(U,t) noise_t(U,V0) a0(U),
    tau = [integral dU sum_t likelihood noise_t |a0(U)|]/|Z0|,
    sigma = [integral dU sum_t likelihood noise_t ||Aplus_U||]/|Z0|.

Assume `Z0!=0`, the displayed absolute integrals are finite, and `tau` is
not silently replaced by one. These are the actual body denominator and
total-variation costs; the theorem does not supply their later-shell
uniform bounds. Allow a signed or complex `a0`.

Let `Zbody(z)` and `Zfull(z,xi)` be the corresponding exact coarse
integrals at `V(z)`. Set

    b=tau(exp(H)-1),
    d=1-b,
    q=exp(H)*sigma/d.

If `b<1`, then on the whole polydisc

    |Zbody(z)/Z0-1| <= b,
    |Zbody(z)| >= |Z0| d,
    ||Zfull(z)/Zbody(z)-1|| <= q.                     (2)

Proof: subtract the constant-one noise ratio in the body integral and
apply (1) with the total variation. Apply the first bound of (1) directly
to the source part, and divide by the proved `|Z0|d`. This proves (2)
without discarding zero-body saturated contributions.

Put `E(z)=Zfull(z)/Zbody(z)` and `Phi(z)=-log E(z)`. If `N` is the number
of exterior generators and every nonconstant term has degree at least two,
the logarithm terminates after `D=floor(N/2)` powers. Thus, for *every*
finite `q`, not only small `q`,

    ||Phi(z)|| <= sum_{r=1}^D q^r/r.                 (3)

All source degrees of the selected full finite regulator remain present.
The algebra is not truncated to low source order. Different finite source
families are compatible by substitution into the complete fine-source
polynomial. If one adds commuting nilpotent source generators, use their
actual nilpotence index in place of `D`; the same proof holds.

For `q<1`, the simpler dimension-free-in-algebra majorant is

    ||Phi(z)|| <= -log(1-q).                        (4)

This does not make its inputs `sigma` or the allowed source weights
volume-independent.

The actual body action `Fbody(z)=-log[Zbody(z)/Z0]` also has the analytic
branch and cap

    |Fbody(z)| <= -log(1-b).                        (5)

Since the polydisc maps the body into the disk centered at one of radius
`b<1`, this is an actual zero-free neighborhood, not a selected-point test.

### Ordered-jet consequences

Cauchy's formula applied coefficientwise gives

    ||L_An ... L_A1 Phi(V0)|| <= B product_j r_j^(-1),   (6)

where `B` is (3) or (4). The same formula with (5) bounds the body action.
For a repeated one-parameter path the corresponding bound is
`n! B/R^n`. These distinct constants must not be interchanged.

The assertion covers arbitrary choices of marked links and all three
color directions. It is *not* a sum over their positions. The crude sum
over every ordered link/color list of length n introduces `(12 V_c)^n`;
any spatial exponential weight introduces further support factors. None
of those costs is removed by (6). On a torus this is not a lifted winding
or marked-tree norm estimate.

## 3. Actual first-shell full source supplier

Take the original Wilson fine density `rho(U)=exp[-beta sum_p price(U_p)]`
on the finite thermal torus, with ratio three, `V_f=81 V_c`, full compact
Haar integration, every twelve-coordinate site, and the centered shortest
path block `Q`. Preserve the physical kernel coefficient three.

For the bare first shell `W_in=0`, put

    M=D_W(m,U)+Q(U)^T Q(U),
    G=M^(-1),
    D'=3-3QGQ^T,
    f(U)=3^(-6 V_c) Pf(CM)/Pf(C).

The source theorem gives the exact polynomial

    A_U(chi,eta)=rho(U) f(U) exp P_U(chi,eta),
    P_U=-chi^T C D' chi/2
         +sqrt(3) eta^T F G Q^T chi
         -eta^T F G C^(-1) F^T eta/2.                (7)

No inverse of `D_W` or `D'` is used. A coarse zero mode is retained. The
`eta eta` contact and mixed `eta chi` terms remain with their physical
signs and coefficients. Taking `F` to be the identity includes one
original source per fine coordinate, hence the entire original Grassmann
source polynomial; any physical source-row family is a substitution.

On the source's signed cap |m| <= 1/2592, delta=m+1/54 >= 47/2592.
For `delta=m+1/54>0`, the source's first-shell accretivity theorem implies
`||G||<=1/delta`. Also `||Q||<=1`, `||C||=||C^(-1)||=1`, and therefore

    ||D'|| <= dF=3+3/delta.                         (8)

This is used solely for the complete source size in (7). Higher coarse
gauge jets follow from (1), not by inferring derivatives from (8).

Let the retained-generator weights be `h_i` and the original source
weights be `s_a`. Put

    X=sum_i h_i,
    Y=sum_a s_a sup_U ||F_a(U)||_2.

Then the actual complete quadratic polynomial satisfies

    sup_U ||P_U|| <= p
       = dF X^2/2 + sqrt(3) X Y/delta + Y^2/(2 delta). (9)

Each coefficient is bounded by the relevant matrix operator norm and
the source row lengths, and summed with its displayed weights. Diagonal
terms that vanish by skewness have only been overcounted, never used to
improve the bound. Replacing `sqrt(3)` by `2` gives a rational upper cap.
For equal weights and `F=I`, `X=12 V_c h`, `Y=12 V_f s`; hence this global
source cap visibly has volume losses. It is not a local activity norm.

The oriented fluctuation Pfaffian ratio in this first-shell domain is
positive by the source's real invertible branch. With
`B=|m|+9`, all its singular values lie between `delta` and `B`, so

    3^(-6 V_c) delta^(6 V_f) <= f(U)
        <= 3^(-6 V_c) B^(6 V_f).

Together with `6 V_f` fine plaquettes, the source kernel positivity bound,
and normalized product Haar measure, this proves the actual body bound

    Zbody(V) >= 3^(-6 V_c) delta^(6 V_f)
                    exp[-12 beta V_f-8 a V_c] >0,       (10)
    Zbody(V) <= 3^(-6 V_c) B^(6 V_f) exp[8 a V_c].

These constants are finite-volume constants. Every tag and both kernel
normalizers remain in the integrals. Thus `tau=1` for this first-shell
partial body, and (9) supplies `sigma<=exp(p)-1` in (2).

Define

    T=exp(H)/(2-exp(H)),
    q=T(exp(p)-1).

The source-and-gauge smallness condition is equivalently

    H+p<log 2.                                      (11)

It implies `H<log 2`, `q<1`, and all the actual first-output bounds
(2)--(6). This is a genuine bound on the generated interacting source
polynomial after the original gauge integral. It does not fix `U`, replace
the conditional law by Haar, or drop the tag correlations.

### All generated interaction terms

Because (7) is quadratic, the degree-two part of `log E` is exactly
`<P>_z`, expectation under the normalized actual tagged conditional law
at the (possibly complex) coarse field. Define

    W_out=-log E+<P>_z.

This is the complete generated degree-four-and-higher interaction in the
joint retained/original-source algebra. Its coefficients need not vanish:
mixing Gaussian exponents with different `P_U` produces connected higher
terms. The mixed retained/source coefficients are part of this statement.

The complex conditional law has total variation at most `T`. Consequently

    D_out(V)=<D'(U)>_V,   ||D_out(V(z))||op <= T dF.

Thus the generated bilinear coefficient, including its arbitrary ordered
coarse gauge jets by (6), is bounded as well as the full interaction.
Adding the direct bounded-path jets of Q(V)^T Q(V) gives ordinary
operator jets of the next lifted matrix. No next-step inverse bound
follows from this statement.

For the higher interaction,

    ||E-1-<P>_z|| <= T(exp(p)-1-p).

Using the terminating logarithm gives

    ||W_out|| <= T(exp(p)-1-p)+sum_{r=2}^D q^r/r.    (12)

If `q<1`, this simplifies to

    ||W_out|| <= -log(1-q)-T p.                    (13)

The right side is nonnegative: it is the sum of the two nonnegative
majorants used to prove it, and is of order `p^2` at small p. Apply (6)
to (12) or (13) for complete ordered coarse-link jets of the actual
nonGaussian interaction. This supplies finite supported jets, including
higher source degrees, instead of assuming them as an input.

For a signed later shell that still factors as `a0(U) exp P_U`, replace
`T` throughout by

    T_signed=tau exp(H)/[1-tau(exp(H)-1)].           (14)

For a later shell with an arbitrary nonquadratic polynomial, use the
inverse-free theorem in Section 2. In a fixed grading let `sigma2` and
`sigma4` be its degree-two and degree-at-least-four absolute coefficient
integrals divided by `|Z0|`. Put `q2=exp(H)sigma2/d`,
`q4=exp(H)sigma4/d`, `q=q2+q4`. The interaction after removing its actual
quadratic output has cap `q4+sum_{r=2}^D q^r/r`; when `q<1`, this is
`-log(1-q)-q2`. A later input need not be Gaussian. No bound on its
`tau`, `sigma2`, or `sigma4` is inferred from the first-shell gap.

### A nonempty explicit numerical neighborhood

Take `H=log(5/4)` and `p=log(6/5)`. Then

    exp(H)=5/4, d=3/4, T=5/3,
    q=(5/3)(1/5)=1/3,
    ||Phi|| <= log(3/2),
    ||W_out|| <= log(3/2)-(5/3)log(6/5).

The last constant is approximately `0.101596`. The body log cap is
`log(4/3)`. For a single unit coarse link, choose
`R=log(1+log(5/4)/a)` when `a>0` to realize the prescribed H; for a
multi-link or ordered-word source use its actual H formula. At `a=0`
the kernel is coarse-field independent and all positive-order coarse
gauge jets vanish exactly. None of these choices changes the physical
mass, coupling, thermal seam, or source normalization.

## 4. Signed shell response and why a reset still needs more

For one real coarse path, retain the actual tagged conditional expectation
at its base field. Let

    ell(t;U,tags)=log noise_t(U,V(t)).

For the body action, differentiation under the same full integral yields

    Fbody''(0)=-<ell''(0)>-<ell'(0)^2>+<ell'(0)>^2.  (15)

This is a signed equality; the seagull, variance/covariance, and denominator
term are all present. For the positive first-shell partial body the last
two terms are minus an actual variance, not an unspecified positive error.
For SU(2), write `c_e=Tr(V_e prediction_e^(-1))/2`, and use
`A_e^2=-|A_e|^2 I`. Then

    Fbody''(0)=a <sum_e |A_e|^2 c_e>
                    -Var[a sum_e Tr(A_e V_e prediction_e^(-1))/2]. (16)

With `S1=sum_e |A_e|`, `S2=sum_e |A_e|^2`, this gives the actual signed interval

    -a S2-a^2 S1^2 <= Fbody''(0) <= a S2.           (17)

For one unit coarse link there is a stronger SU(2)-specific lower bound:

    -a <= Fbody'' <= a                       if 0<=a<=1/2,
    -a^2-1/4 <= Fbody'' <= a                 if a>=1/2.       (17a)

Indeed let c=Tr(R)/2 and d=Tr(A R)/2 with |A|=1. The full SU(2)
quaternion relation gives c^2+d^2<=1. Hence

    Fbody''=a E c-a^2 Var(d)
       >= a^2 E(c^2)+a E c-a^2
       >= min_{-1<=x<=1}(a^2 x^2+a x-a^2).

The minimum is at x=-1 for a<=1/2 and x=-1/(2a) otherwise. The upper
bound is unchanged. All fine fields and tags are still integrated in
this argument. The verifier's atomic controls attain these endpoints
among positive laws on allowed SU(2) score pairs; no claim is made that
the physical Wilson conditional law attains them.

For a signed normalized base law with total variation tau, positivity of
the variance is unavailable. The still-valid absolute bound is

    |Fbody''(0)| <= tau a S2+(tau+tau^2)a^2 S1^2.   (18)

If a proposed reference supplies an actual Hessian `H_ref(A)` on the same
coarse field/source, (17) yields a directly comparable two-sided remainder
interval by subtracting that number. It is inappropriate to replace
`H_ref` by `3/pi^2 log 3` without the required same-source lattice-shell
comparison and coefficient extraction.

For any declared linear finite-lattice extraction `L`, apply (15) to all
its matrix entries, with its literal l1 coefficient norm. A nonzero
curvature test has additional divisor `sum_p|curl A_p|^2`; (17) therefore
carries `S2/||curl A||^2` and `S1^2/||curl A||^2`. These ratios can grow at
small momentum or with support volume. Supported jets do not remove that
loss. No equality of the separate thermal tensor coefficients is implied.

The next missing estimates are thus precise: spatially summed connected
score correlations under the actual tagged Pfaffian-weighted law; a
marked/lifted norm conversion with controlled volume and winding costs;
the reference-shell and stationary-lift comparison in the same physical
extraction; and next-step signed/source normalization. The first-shell
results above do not certify any of them.

## 5. Spectators, saturation, and final normalization

The complete choice `F=I` in (7) generates every fine Grassmann monomial,
including saturated monomials, by coefficient extraction. Any finite
physical polynomial insertion, with bounded gauge-dependent coefficients,
is a finite linear combination of those coefficient maps. It can therefore
be evaluated without changing the shell. Weighted differentiation costs
the literal inverse source weights of the removed generators; multiplication
costs the literal coefficient norm of the spectator. These costs must be
recorded if a different family or weighting is chosen.

Equivalently, include spectator bookkeeping variables from the start and
apply Section 2 directly to the resulting exact raw Berezin polynomial.
This inverse-free version is essential when a pointwise body vanishes but
a saturated coefficient survives. Dividing the source integrand by that
pointwise body and silently dropping its zero set is not allowed.

Finally, integrating over retained `chi` returns the original full source
polynomial by the exact normalized kernel identity. The resulting physical
vacuum coefficient may have sign cancellation or zero modes not present in
the partially integrated `chi=0` body. Equations (10)--(13) give no lower
bound for that final coefficient. A theorem about normalized physical
Schwinger functions would have to pay its own final signed denominator.

Ordinary commuting gauge/composite source exponentials are not priced by
the quadratic bound (9). For an arbitrary finite collection of their
coefficients, use the actual raw polynomial and its coefficient norm in
Section 2. An analytic commuting-source radius requires a separate
absolute-integrability majorant. Source rows or spectators that depend on
the varied coarse V require their own derivatives; fine-field-dependent
rows F(U) are constant only with respect to this coarse variation.

## 6. Same-kernel interacting-versus-pure-gauge shell comparison

This is an actual coarse-shell comparison, not substitution of a continuum
one-loop number. Fix the same real coarse V, fine Wilson action, all tags,
StepData and physical units. Let nu_0 be the extended law with f(U) omitted
and nu_f be the true first-shell law with f(U) included. Write Z_0, Z_f
for their respective coarse body integrals. Then

    nu_f = [f / E_0 f] nu_0,
    epsilon = (1/2) E_0 |f/(E_0 f)-1|.             (19)

The denominator is the actual correlated conditional mean, including the
Wilson action and every tag. No bare Haar probability replaces it.
Let P(t)=sum_e price(V_e(t) prediction_e(U,tags)^(-1)), and define the
same-shell remainder Delta_F=-log Z_f+log Z_0. Exactly,

    Delta_F'' = a(E_f-E_0)P''
                 -a^2(Var_f-Var_0)(P').           (20)

This keeps the seagull, both squared means and the sign of the covariance
contribution. The same actual first-shell laws give

    |Delta_F''| <= (2 a S2+4 a^2 S1^2) epsilon.    (21)

Proof: the expectation difference of a bounded function is at most its
oscillation times epsilon. For the variance, interpolate the two laws.
Its derivative is the signed law difference applied to (P'-E_s P')^2.
Since |P'| <= S1, this square has oscillation at most 4 S1^2; integrating
the interpolation proves (21). This avoids an independence assumption.

The actual denominator and epsilon have an explicit, usually weak,
finite-volume price. Put

    L=3^(-6 V_c) delta^(6 V_f),
    U=3^(-6 V_c) (9+|m|)^(6 V_f),
    R=U/L.

Then

    Z_f >= L Z_0,
    epsilon <= (sqrt R-1)/(sqrt R+1)
             =tanh[(3/2)V_f log((9+|m|)/delta)].   (22)

To prove the reweighting bound, at fixed mean replace a variable f in
[L,U] by the endpoint distribution using convexity of absolute value.
Maximizing the resulting mean-dependent expression gives mean sqrt(LU)
and the displayed bound. This does not assert the endpoint distribution
is physically realized. The bound is generally close to one and does not
supply a small reset price.

At the flat coarse base V=I, for a stated coarse curvature test with
E_A=sum_p |curl A_p|^2 >0, divide (20)--(21) by that literal E_A. All
momenta, electric/magnetic directions and source-normalization factors
remain available. Subtracting any explicitly chosen same-test reference
number c_ref gives the interval

    -c_ref-B_A <= Delta_F''/E_A-c_ref <= -c_ref+B_A,
    B_A=(2 a S2+4 a^2 S1^2)epsilon/E_A.            (23)

This defines a testwise remainder; it does not make the testwise quotients
a single running coupling. The source Majorana guide 2 log(3)/(3 pi^2)
can be used as the declared comparison number, but its identification
with the actual reference lattice-shell extraction is still unpaid.
There is no claimed L-independent or low-momentum-uniform error here.
The fine/coarse ratio V_f/V_c=81 is retained, not canceled by changing units.

## 7. Independent route, negative controls and the exact stopping point

The companion shaoyang_p10_local_rank.md proves a different estimate on
the actual first fermion shell. For changed fine-link set S and affected
internal centered cells n_c(S),

    rank Delta M <= r_S=min(12 V_f,12|S|+24 n_c(S)).

For its explicitly priced complex displacement q<1,

    |log[f(U+Delta U)/f(U)]| <= (r_S/2)[-log(1-q)]. (24)

It replaces an extensive trace cost by a proved local rank cost. The
physical lattice fixture keeps all shortest paths and all twelve
spin/color coordinates: rank Delta M=24, whereas deleting the Q change
would give 8. Its large endpoint change tests rank only, not q<1.

The route from (6) directly into the marked-tree norm of #140 stops at a
specific loss: summing arbitrary n marked link/color locations costs up
to (12 V_c)^n. On a direction supported on all 4 V_c bonds with unit
amplitudes, the variance majorant in (17), divided by V_c, is
16 a^2 V_c. Thus this bound fails to be volume uniform; it is not a proof
that the actual variance grows. The gauge radius also shrinks with
a times support and the common source weights shrink through X,Y.
No choice of a narrower momentum band repairs those missing estimates.

For a later signed shell, even uniform unnormalized jets do not control
the normalized response. The verifier's two-atom algebra control uses
the same SU(2) sine penalty factors:

    Z_epsilon(t)=exp(a sin t)-(1-epsilon)exp(-a sin t),
    Z_epsilon(0)=epsilon,
    tau=(2-epsilon)/epsilon,
    (-log Z_epsilon)''(0)=4a^2(1-epsilon)/epsilon^2. (25)

It violates the positive-law upper bound as epsilon decreases and
demonstrates the necessary denominator cost. This signed two-atom measure
is a negative control for the inference, not a counterexample on the
original physical gauge measure. A separate zero-body control keeps a
nonzero saturated source term; it has no normalized logarithm.

The remaining suppliers for C16 are the jointly summed score
correlations under the actual law, lifted spatial moments with winding
signs, actual reference-shell and extraction/lift comparison, small
correlated f fluctuation, later signed/source denominator, physical Ward
mass condition, z and reset face inequalities, and next-input admission.
The existing two-step independent-link obstruction of #148 still applies.
These results neither change that obstruction nor prove a repeated RG
trajectory, a thermodynamic limit, a continuum limit or milestone credit.

## 8. Reproduction

From the repository root:

    python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_shell.py
    python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_rank.py
    python3 -I -B n1/research/cliff40_20261126/06/verify_determinant_curvature.py --check
    python3 -I -B coordination/manage.py check
    git diff --check

The exact finite algebra, noncommuting kernel and rank checks validate
their executed identities. The analytic estimates above establish their
stated finite-shell domains. No numerical Haar integral, GPU calculation,
Lean build or physical multiscale acceptance is claimed. Actual receipts
and the separate AI review are included in the P10 validation and review files.
