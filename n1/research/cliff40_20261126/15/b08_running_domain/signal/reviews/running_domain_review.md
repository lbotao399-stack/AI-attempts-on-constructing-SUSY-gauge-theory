# Independent review of the original Ward running-domain theorem

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Author of the reviewed proof and checker: ChatGPT, GPT-6 Astra Pro, `/root`.  
Scientific input: `ed2bcc35a92203f9da1ea5862642689017b81e69`.

## Decision and independence

**Accept the theorem at its stated finite-domain and relative-conditioning
scope.** The separated-support polynomial degrees, the countable
exceptional set for a single simultaneous running-coupling constant, and
the explicit real intervals and complex neighborhoods follow from the
complete original integral and the pinned nonzero weak-coupling input.
They do not supply an absolute physical determinant margin or a critical
mass trajectory.

I read the complete proof and verifier and checked the original condition,
canonical current, normalization bounds, compact weak-coupling theorem and
its distinct reviews, and the complete reality argument in the response
source. I independently replayed the frozen verifier. The companion
snapshot records the exact reviewed files and every imported source pin.

I authored the separate full-current faithfulness theorem in this packet
and the preceding force and signal components. I did not author this
running-domain proof, its verifier, the original PR75 prescription, the
normalization theorem or the imported compact weak-coupling theorem.
This is an internal AI review, not external human refereeing or formal
verification. It assigns no milestone credit by itself.

## 1. Original source and polynomial degrees

The physical definition is unchanged: the full clover probe, both
original readouts, temporal separation \(t=N/3\), signed mass cap and
antiperiodic seam are retained. Each product in the determinant and Ward
numerator uses two independently integrated complete amplitudes.

The original action is affine in the canonical mass and has \(12N^4\)
Majorana generators. The partition therefore has degree exactly
\(6N^4\); its leading coefficient is the positive original pure-gauge
integral. A complete two-source coefficient initially has degree at most
\(6N^4-1\). The original canonical current and probe rows have no
mass-dependent normalization factor. The transfer dictionary's field
conversion does not introduce a square root into this original Berezin
polynomial.

The stronger separated-support bound is correct. The full
\(D_W(0)\) has norm at most 8 and changes a site by at most one step.
For \(|m|>8\), the finite resolvent identity in equation (7) retains
its full remainder. Between source rows separated by at least r steps,
all the displayed lower powers vanish by support, including paths around
the antiperiodic seam. The bound

\[
\frac{8^r(|m|+8)^{6N^4}}{|m|^r(|m|-8)}
\]

then forces polynomial degree at most \(6N^4-r-1\). Its extension
to every mass is a polynomial identity; an inverse is not assumed on
a singular physical background. Temporal clover support affects the
gauge coefficient, while the gluino endpoint remains at its declared
slice. Thus r equals t for the undifferentiated full probe, and is at
least \(t-1\) for either shifted current. The exact degree arithmetic is

\[
\begin{aligned}
\deg_m\widehat c_i&\le6N^4-t-1,\\
\deg_m\widehat\tau_i,\ \deg_m\widehat s_i&\le6N^4-t,\\
\deg_m\widehat\delta&\le(6N^4-t-1)+(6N^4-t)
                         =12N^4-2t-1,\\
\deg_mP&\le2(6N^4-t)=12N^4-2t.
\end{aligned}
\]

The proof uses the full operators and complete source minors. The finite
identity is not a replacement of the model by a shortened hopping action.

## 2. The nonzero input and simultaneous exceptional set

The Wilson exponent satisfies the exact compact bound
\(0\le S_W/4\le12N^4\). Each coefficient of the original mass
polynomial is consequently entire in beta, by uniform domination on
every compact complex beta set. The products defining the original
unnormalized determinant preserve this analyticity.

The imported compact theorem and its reviews establish a strictly
positive ordered limit of \(N^9\delta/g^4\) at \(m=0\).
For each sufficiently large fixed period this yields an actual finite
positive beta where \(\delta(0,\beta)>0\). The original partition
is positive there, so \(\widehat\delta(0,\beta)\) is a nontrivial
entire function. This is sufficient for the claimed conclusion; no
uniform small-coupling interval is imported.

The inverse couplings where the whole mass polynomial vanishes form a
subset of the isolated positive zeros of that nontrivial entire
function. They are locally finite. At a fixed period, each exceptional
beta excludes exactly one \(K_0=4\log N/\beta\). Taking the union
over all required periods gives a countable set. Its complement has
full measure and meets every positive open interval. A single selected
constant in that complement works at every period above the inherited
threshold. No exchange of the compact theorem's limits is used.

This is a stronger quantifier than a separate small-coupling interval
at each period. It does not certify any given numerical \(K_0\), and
the countable exceptional union need not be discrete. Even the stronger
choice avoiding all zeros of \(\widehat\delta(0,\beta)\) would only
make bare mass zero a domain point; it would not make it a physical
critical mass.

## 3. Real intervals and exact relative conditioning

Counting all complex roots with multiplicity gives at most
\(12N^4-2t-1\) real-part marks in a given interval. Including its
endpoints leaves at most \(12N^4-2t\) gaps. The middle closed half
of a largest gap has the length in equation (4), and its distance to
every complex root is at least

\[
\frac{m_+-m_-}{4(12N^4-2t)}.
\]

Roots with real parts outside the original interval cannot be closer.
The exact sum of reciprocal root distances bounds the logarithmic
derivative by equation (11), including multiplicities. Excluding only
real roots would not justify this bound; the proof correctly retains
the real parts of nonreal roots as well. A nonzero constant polynomial
is covered without modification.

The imported full normalization theorem applies at signed mass and gives
\(0\le\partial_m\log Z_N\le6N^4/(1+m)\).
Since \(\delta=\widehat\delta/Z_N^2\), the additional term is
exactly \(12N^4/(1-\varepsilon)\). This proves equations (5) and
(13) with the stated constants and the original normalization. The
complete response theorem's Section 1.1 supplies reality of all original
channels, so the determinant has a constant nonzero real sign on the
selected interval. The original Ward mass and current mixing coefficient
are real analytic there.

For the complete complex mass domain, the product
\(Z_N\widehat\delta\) has degree at most
\(18N^4-2t-1\). Repeating the same root-gap argument and using the
largest-gap midpoint gives the disk radius
\((m_+-m_-)/[4(18N^4-2t)]\). Both physical denominators are nonzero
there. The original finite source hierarchy has polynomial numerators,
including all its fixed source coefficients, contacts and the explicit
polynomial mass dependence of the full cubic defect. Thus its normalized
coefficients are analytic on this disk at the fixed positive beta.
This does not establish any uniform output locality norm.

## 4. Independent exact replay

I independently executed, from the domain directory:

```sh
python3 -I -B verify_original_ward_running_domains.py --check
```

The process returned zero and reported **533 declared exact assertions**
and **8 verified source pins**. The frozen certificate matched. The
complete coefficient digest was

```text
b72c7ab9b74f64c1dec94d7c9130786d607d54b323d646b210a42cb124ce10c0
```

The Wilson support fixture is explicitly a separate six-time-site
geometry with all 72 Majorana variables, four spinor rows, three colors
and the temporal seam. Its polynomial interpolation and cofactor checks
are exact in the finite field of 65537 elements. They do not establish
real positivity or evaluate a Haar integral. The gap and conditioning
fixtures use exact rational arithmetic, and the scalar negative controls
are symbolic. All matrix products in the finite-field implementation
stay within the signed 64-bit integer range before modular reduction.

The negative controls correctly distinguish a nonzero determinant domain
from a Ward zero, and distinguish fixed-period weak-coupling roots from
roots on a simultaneous running sequence. They also show why ignoring
nearby nonreal roots invalidates a quantitative logarithmic-derivative
bound. The analytic nonzero input remains the pinned physical compact
theorem, not any of these finite fixtures.

## 5. Accepted boundary

I found no mathematical defect at the declared scope. The result does
not supply an absolute lower bound on \(N^9|\delta|/g^4\), signs of
the Ward numerator at endpoints, a sufficient physical residual, a
compatible additive tuning, or membership of a critical trajectory in
the required locality and complete-source domain. Those original B08
requirements remain. The new full-current faithfulness theorem is a
separate result and is not needed to justify this proof's exceptional-set
or polynomial-conditioning argument.
