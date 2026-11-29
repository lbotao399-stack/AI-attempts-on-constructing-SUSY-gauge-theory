# Independent adversarial review of the connected-sign coexistence theorem

29 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/integrated_sign_30`.
Author reviewed: `/root/tuned_family_30`.
Exact project input: `926790a20b0a4c34694dc5d56a027a00891b66a7`.

**Verdict: accepted as a conditional analytic theorem, with zero new
completion credit.** The connected family of actual physical endpoint
signs is an unproved extra sufficient hypothesis. The result establishes
neither an actual sign at the prescribed coupling nor a tuned physical
family. It does not remove the exceptional-parameter qualification.

Reviewed file: [connected_sign_coexistence.md](../existence/connected_sign_coexistence.md).
Frozen SHA-256:
`47973da4b73b158f40c9f9c6f62f0e7cdb08a03ec972a9a494c7e243571f4ba7`.

This is an independent internal AI analytic review. It is not external
human refereeing or formal verification. The six copied source files
were independently checked against their registered SHA-256 and Git
blob identities, and those identities match the retrieved tree at the
declared input. These provenance checks are not scientific check groups.

## 1. The generic monic common divisor really extends analytically

The proof uses a greatest common divisor over the field of ratios of
analytic functions on a connected real interval. It does not replace
that divisor with the possibly larger divisor at an exceptional real
parameter. This distinction is essential and correctly retained.

The original mass-leading coefficients stay nonzero. In a small closed
parameter neighborhood, division of `P` by its leading coefficient
therefore gives a monic polynomial with uniformly bounded coefficients.
The ordinary polynomial root bound controls every complex root. Away
from the isolated possible poles, every root of the generic monic
divisor is among these roots, with its stated multiplicity. Its fixed
number of elementary symmetric coefficients are bounded as well.

Each divisor coefficient is a ratio of analytic functions. Locally at
a zero of its denominator it has an integer-order Laurent expansion.
A negative order would make it unbounded along the punctured real
interval. Boundedness therefore removes the singularity. This argument
requires no choice of globally continuous individual root labels.

Monic polynomial division then produces analytic quotients and
remainders through every removed singularity. The zero remainders on
the dense regular-parameter set remain zero everywhere. Both quotient
degrees are fixed because their leading coefficients equal the
nonzero original ones. The entire argument is algebra on the complete
integrated amplitudes; it changes no field or source integral.

The reduced resultant is nonzero over the analytic fraction field,
because the two quotients are relatively prime there. It is an
analytic function after the preceding extension. Its zero set is
therefore discrete in the open real interval. This is valid even if
the original resultant vanishes identically. When the reduced
denominator is a nonzero constant, the constant-polynomial resultant
convention gives the same conclusion.

## 2. The seed and endpoint continuation are sufficient as stated

I read equation (26) of the pinned complete all-period reference
determinant proof. Its explicit bound is strictly positive at every
mass in the original cap and every `3|N`, `N>=9`. At fixed period
the bound and the determinant are continuous in the mass. The pinned
compact-limit proof states uniform convergence with mass derivatives
on compact real mass intervals in that cap. In particular, its
uniform convergence of the four readouts gives exactly

\[
\sup_{|m|\le1/2592}
\left|g^{-4}\delta_N(m,g)-\delta_{N,0}(m)\right|
\longrightarrow0
\qquad(g\downarrow0, N\text{ fixed}).
\]

The positive minimum of `delta_{N,0}` consequently yields an actual
whole-cap determinant-free seed for sufficiently large beta at each
fixed period. Its threshold may depend on `N`. No period-uniform
threshold follows from this argument.

At that seed the common divisor is nonzero on the entire bracket,
so its two real endpoint values have the same sign. At any parameter
where the assumed strict endpoint signs of `P` hold, those divisor
endpoint values cannot vanish. Their product remains positive by
continuity on the connected parameter interval. Dividing the
opposite endpoint signs of `P` therefore leaves opposite endpoint
signs of the reduced numerator. This is the precise step absent
from a genericity argument based only on individual nonzero leading
coefficients.

The condition is stronger than endpoint signs at one prescribed
running coupling, and stronger than signs at a separate seed and
target. It is correctly labeled a sufficient route, not an additional
original acceptance requirement. The seed must be in the same
connected strict-sign interval. Merely knowing the determinant is
nonzero at the seed's two endpoint masses would not suffice.

## 3. A common root still supplies admissible nearby masses

Outside the reduced-resultant zero set, an interior reduced-numerator
root has nonzero reduced denominator. If the common divisor is
nonzero there, the original determinant is nonzero and the original
mass is exactly zero.

If the common divisor vanishes there, the vanishing order of the
original numerator is its order plus the strictly positive order of
the reduced numerator. The vanishing order of the original
determinant is exactly the order of the common divisor, since its
reduced denominator is nonzero. Thus the numerator order is strictly
larger. The original quotient tends to zero along regular masses.

At the fixed parameter the original determinant is a nonzero mass
polynomial, so it excludes only finitely many real masses. Regular
masses exist arbitrarily close to the interior root. The ratio
identity there is an ordinary equality wherever the original
determinant is nonzero; the common-zero mass itself is never accepted.
This agrees with the already accepted common-zero order criterion
and needs no bounded current-mixing assumption.

## 4. The common-constant deduction has the required qualifications

For each admitted period the exceptional beta set is discrete and
countable. Its image under `beta -> 4 log N/beta` is countable.
Taking the union over the admitted periods remains countable.

Section 7 explicitly requires one nonempty open allowed interval of
constants, and for every tail period requires the connected sign
interval to contain the complete image of that same constant
interval as well as a seed. Under exactly these hypotheses, an
allowed real constant outside the union exists. This yields the
residual infimum zero simultaneously at every tail period.

For any such fixed constant, a regular mass with strict residual
less than `N^(-2)` has a regular neighborhood with that inequality.
That neighborhood contains a rational mass. Hence the conditional
existence inference to

\[
\delta_N(m_N)\ne0,\qquad
N|\mathfrak m_N(m_N)|<1/N\longrightarrow0
\]

is correct. Finite-prefix regular masses follow separately from the
nonzero determinant polynomial. This deduction does not identify a
numerical constant, prove avoidance for `K_0=1`, provide an effective
selection algorithm, or satisfy an additional physical
output-coupling condition. The frozen proof states these limitations.

## 5. Exact algebraic stress tests

These calculations examine the logic of the conditional theorem.
They are not Wilson integrals or physical endpoint evidence. The
coordinator's three algebraic groups are counted once; this review
and its replay do not add another group count. No duplicate test
script is introduced by this review.

### An exceptional specialization can destroy all small residuals

For the author's first control,

\[
P=m(m+2\varepsilon),\qquad
\widehat\delta=m+\beta-6,
\]

direct substitution gives

\[
P(-\varepsilon)=-\varepsilon^2,
\quad P(\varepsilon)=3\varepsilon^2,
\quad
\operatorname{Res}_m(P,\widehat\delta)
=(6-\beta)(6-\beta+2\varepsilon).
\]

At `beta=6`, every regular cap mass has quotient
`m+2 epsilon >= epsilon`. The reduced-resultant exception cannot
be silently removed. The other resultant zero corresponds to a
mass outside the cap; excluding all resultant zeros is sufficient
and need not be necessary.

### Separate seed and target signs do not preserve endpoint parity

For the author's independently supplied second control,

\[
\begin{aligned}
\widehat\delta
&=\left(m-\frac{\varepsilon(\beta-5)}2\right)
(m+2\varepsilon)(m-3\varepsilon),\\
P&=\widehat\delta
\left(m-\frac{\varepsilon(9-\beta)}2\right),
\end{aligned}
\]

the endpoint substitutions give exactly

\[
P(-\varepsilon)=\varepsilon^4(\beta-3)(\beta-11),
\qquad
P(\varepsilon)=\frac32\varepsilon^4(\beta-7)^2.
\]

The determinant is positive on the whole cap at `beta=9` and the
ratio is then `m`. At `beta=5` the two strict endpoint signs are the
same, but the ratio is `m-2 epsilon <= -epsilon`. The reduced
resultant is one. The failure occurs at the intervening zero of
the upper endpoint at `beta=7`; the strict-sign domain containing
the seed does not contain the target. This validates the theorem's
connectedness qualification.

### A persistent common factor can yield a valid residual limit

For the coordinator's additional control, on `beta>5`, take

\[
\begin{aligned}
P&=[m^2+\varepsilon^2(\beta-6)]m(m+3\varepsilon),\\
\widehat\delta
&=[m^2+\varepsilon^2(\beta-6)](m+2\varepsilon).
\end{aligned}
\]

The generic monic common divisor is
`m^2+epsilon^2(beta-6)`. The endpoint values are

\[
P(-\varepsilon)=-2\varepsilon^4(\beta-5)<0,
\qquad
P(\varepsilon)=4\varepsilon^4(\beta-5)>0.
\]

For `beta>6` the determinant is positive on the whole cap.
The reduced resultant is exactly

\[
\operatorname{Res}_m\bigl(m(m+3\varepsilon),m+2\varepsilon\bigr)
=(-2\varepsilon)(\varepsilon)=-2\varepsilon^2\ne0.
\]

At `beta=6` the original numerator and determinant have orders
three and two at zero. Their ratio at every regular mass is

\[
\frac{m(m+3\varepsilon)}{m+2\varepsilon},
\qquad
\left|\frac{m(m+3\varepsilon)}{m+2\varepsilon}\right|
\le4|m|
\quad(|m|\le\varepsilon).
\]

It tends to zero along original regular masses while the common
zero itself stays inadmissible. This is precisely the valid
alternative retained by the theorem.

## 6. Independent replay and frozen control files

I independently read the coordinator's full control note and verifier,
including their rational mass witnesses, generic polynomial gcd field,
exact resultants, root multiplicities, interval root counts, and degree
calculations. I then ran, from the packet directory,

```sh
python3 -I -B existence/verify_coexistence_controls.py
```

The command exited zero under SymPy `1.14.0`. It reported exactly
three passing algebraic groups, zero physical endpoint integrals
evaluated, and score increment zero. This reviewer replay is not
three additional scientific groups. The verifier checks the exact
auxiliary controls; it does not establish the analytic theorem by
sampling or evaluate the Wilson theory.

The final reviewed control files are:

| File | SHA-256 |
|---|---|
| `existence/algebraic_scope_controls.md` | `7de471170e876aac9e2e8397643d5fcdc5ed634b0c226ae3bd051afed14c0fc6` |
| `existence/verify_coexistence_controls.py` | `9a92397a301240641db36d02d427552bd801f8aaf9eafd15c213c0c6ee0056e3` |

The note's scope heading was corrected at my request to clarify that
connected strict signs cannot be omitted from this sufficient
criterion. It does not assert that such signs are a necessary
condition for every possible physical tuned-family construction.
The frozen proof hash remains the one declared at the beginning of
this review. I also read the packet README: its distinction between
the proved conditional theorem and the unproved actual physical
sign family agrees with this review.

## 7. Final scope decision

The analytic extension, endpoint parity argument, reduced resultant,
nearby regular-mass selection, and conditional common-constant
argument are valid under the explicitly stated hypotheses. My
requested correction to the supremum rendering and clarification
of the stronger endpoint hypothesis are present in the frozen file.

The actual complete endpoint signs on those connected parameter
intervals have not been proved. No original prescribed-coupling
exception has been excluded. No actual tuned family or `N=36`
physical sign integral has been obtained. The score remains
`1011/25=40.44`; this review awards no increment.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/integrated_sign_30`.
