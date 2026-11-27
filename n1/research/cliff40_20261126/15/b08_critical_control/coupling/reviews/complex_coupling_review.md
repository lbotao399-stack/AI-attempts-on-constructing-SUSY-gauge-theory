# Separate internal AI review of the complete complex-coupling theorem

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_transport_closure`.  
Theorem author: ChatGPT, GPT-6 Astra Pro, `/root`.  
Verification-program author: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Scientific input: PR 166 at `1dec137e4844d857daa04947614ccaa66dc733da`.

## Decision and review independence

**Accepted at the stated finite-volume, complete-physical-source scope.**
The proof establishes the original physical zero-free mass/coupling domain,
the complete current bounds and all stated parameter derivatives. It supplies
no original Ward determinant lower bound, critical mass, controlled critical
residual or compatible trajectory. The accepted score remains
\(403/10=40.3\).

The reviewed main proof has SHA256
`7c1330c2a8b888dbe0033658e2cfd70ab2540ace63af345cd2fa63063575d9ba`.
The verifier has SHA256
`e6dd29724fd4d219c3bc14a1bc6d4c14c369c223a882a6cfec822124b854f7a9`;
its frozen certificate has SHA256
`b502885f3cf7aa5d3cdf1b5bd017987864bad3068bdc75a6acb94d31461dc6d9`.
The companion snapshot records every reviewed file.

I did not author the complete theorem or verification program. During
pre-review I checked and supplied the explicit polar orientation, discussed
the normal-ratio inequality and complete source placement, requested the
complex-argument Ward identity, and supplied the elementary uniform-radius
corollary. These contributions are disclosed; this is a distinct internal AI
review of the final derivation, not a blind review. I also authored the frozen
pre-proof scope audit and the earlier map 1.2 implementation. This review
does not certify that accounting work or independently review my own
root-exit construction. It is not external human refereeing or formal proof
verification.

## 1. Complete inputs and analytic domains

I independently fetched all six immutable repository input blobs at
`f93e673a00254e362fda297b2ba8ff8b993837d1`, then checked their complete
local bytes against the registry. The observations are in
[`source_observation.json`](source_observation.json). I independently opened
the primary [NIST Poisson integral](https://dlmf.nist.gov/10.32.E2),
[NIST derivative identity](https://dlmf.nist.gov/10.29.E2), and
[Araki trace inequality](https://link.springer.com/article/10.1007/BF01045887).
The latter is stated for positive self-adjoint operators with the required
positive powers; no simultaneous diagonalization is imported.

I read the complete new mass companion, SHA256
`2586d7a08278e48fd62ef7164f876aa5e1a0466bcddd6c4cea21de4f42c75d8e`,
including its full exterior derivative and both pairing endpoints. Its
separate acceptance is recorded in
[`mass_jet_review.md`](../../response/reviews/mass_jet_review.md).
The coupling theorem correctly imports its real-base density factor and
the complex gauge-mark price \(16/(1+m)\).

The full source functional has finitely many Grassmann degrees at each
regulator. Its original coefficients, including the explicit
coupling-dependent defect, are holomorphic on the stated neighborhood.
The coupling disk avoids zero coupling. The theorem does not claim one
uniform norm for all arbitrary source coefficients or analyticity of the
Ward quotient across a zero of its own determinant.

## 2. Kinetic ratio and the original physical state

The Poisson integral gives \(0<I_{l+2}(\beta)/I_{l+1}(\beta)<1\)
for every retained label. Consequently

\[
\partial_\beta\log\lambda_l\le l/\beta,
\qquad
\left|\lambda_l(\beta+w)/\lambda_l(\beta)\right|
\le e^{2|w|}e^{|w|l/\beta}.
\]

All \(3N^3\) bond labels occur. The existing complete physical moments
and their joint scalar spectral measure give the precise intermediate
price \(45pN^3b\). The factorial inequality then yields

\[
\operatorname{Tr}\rho\exp\left(s\sum l\right)
\le\frac1{1-135N^3bs}.
\]

Every summand is positive in this moment calculation. The complete Bessel
series has factorial decay, so the weighted kinetic halves and the
current-bearing products have the required trace-class closures. There is
no finite label selection or boundedness assumption on the unbounded
electric current or kinetic ratio.

With the theorem's original notation,

\[
A=K_\beta^{1/2}M^{1/2}=U T_s^{1/2}=T^{1/2}U,
\qquad AA^\dagger=T,\quad A^\dagger A=T_s.
\]

The real canonical density is boundedly invertible at fixed regulator;
the kinetic factor is injective with dense range. The polar factor is
therefore unitary on the complete physical space. Direct composition gives

\[
\operatorname{Tr}(A^\dagger R_w A Q)^N
=\operatorname{Tr}
 (T^{1/2}R_wT^{1/2}UQU^\dagger)^N.
\]

This orientation keeps all moments in the original state \(T^N/Z_m\).
It does not commute \(Q\) through a density half, differentiate the
real-base polar factor, or choose a complex square root.

For the complete normal ratio, its unitary spectral phase commutes with
its absolute value. Two-factor Schatten Hölder followed by the positive
trace inequality gives exactly

\[
\|T^{1/2}R_wT^{1/2}\|_N^N
\le\operatorname{Tr}(T^{1/2}|R_w|T^{1/2})^N
\le\operatorname{Tr}(T^N|R_w|^N).
\]

Neither factor of the ratio is commuted through \(T\). The moment bound
supplies the needed finite positive trace.

## 3. Exact normalization constants and the joint disk

On the larger disks, the complete scalar budget is

\[
\frac87\frac{256}{253}\frac{1024}{889}<2.
\]

The two spatial/kinetic exponentials both occur; their total exponent is
\(12N^4r\). The exponential-moment denominator is exactly
\(1-135/1024=889/1024\). The mass factor has total degree \(6N^4\),
because there are exactly \(N\) density slices.

For the two-variable Taylor series, the complete nonconstant sum on the
sixteen-times smaller disks is

\[
2\left[\left(\frac{16}{15}\right)^2-1\right]
=\frac{62}{225}.
\]

This includes the mixed monomials. The original partition floor is
\(1-62/225=163/225\), and the logarithm which vanishes at the real base
has modulus at most \(62/163\). Its derivative estimate is correctly
restricted to positive total order. The partition is entire before
normalization; compactness of the closed disks and their strict positive
floor justify a holomorphic neighborhood and Cauchy's formula at the
displayed radii.

## 4. Full electric and magnetic sources on the same period

The explicit equation (25a) retains the raw complete kinetic factor and
all source-boundary ratios. Its count is

\[
(N-u-1)+(u-1)+1+1=N.
\]

Thus both the density count and the ratio count are \(N\), including the
two source-bearing slices. The electric primitive retains its commutator
with the complete complex density, both neighboring temporal factors,
all four clover leaves and the creator sign. The reflected probe is the
adjoint at the conjugate parameters. The corrected Ward identity likewise
uses \(m+z\), before derivatives are evaluated at the real base.

The complex canonical gauge mark costs

\[
\frac8{1+m}+\frac4{1+m}+\frac4{1+m}
=\frac{16}{1+m}.
\]

The three terms come from the full exterior density and its two pairing
endpoints. All electric and magnetic planes, four spinor outputs and both
original scalar readouts remain. Their canonical source normalization is
not frozen at a different mass.

Every one of the \(N\) kinetic boundaries owns its two adjacent real
half-steps. An annihilator current uses the right half of its boundary,
and a creator current the left half. Each other ratio uses one of its own
halves. The assigned halves cannot overlap; the \(N\) remaining halves
also remain in the ordered word. The two source strips are disjoint at
the stated physical period and separation. This uses no fictitious long
heat interval across the complex middle factors.

The exact required moments are

\[
\max\{\|J\|_{\rho,4N},\|J^\dagger\|_{\rho,4N}\}
\le120Nb,
\qquad
\operatorname{Tr}\rho|R_w|^{4N}
\le\frac{32768}{15125}<3.
\]

The complete central ratio strongly commutes with the current and its
adjoint. This is enough for the joint absolute-value Cauchy–Schwarz bound;
commutation with \(\rho\) is unnecessary. Schatten exponent \(2N\) on
all \(2N\) half-step factors makes their reciprocal powers sum to one,
and their partition factors give exactly the original real \(Z_m\).
The proof's common ratio price \(\sqrt3\) is a valid weakening of the
available \(3^{1/4}\).

The complete one-current bound is

\[
5760N\frac b\beta+1488
\le2^{13}N\frac b\beta.
\]

Two such currents and the original spatial sum give the stated
\(2^{26}N^5(b/\beta)^2\) before the remaining scalar factors. Their
normalized price is less than eight, proving \(2^{29}N^5(b/\beta)^2\).
The determinant and numerator have two independent scalar products, so
their common bound is exactly \(2(2^{29})^2=2^{59}\) times the
displayed powers.

## 5. Every mixed derivative and the uniform signed-cap corollary

The Cauchy bounds differentiate the complete original normalized function.
They therefore include the explicit temporal-clover factors, every density
mark, coincident contacts, the complete defect and normalization
subtractions. The quantity \(b\) and the radii are evaluated at the fixed
real base; they are bounds, not additional functions being differentiated.
The derivatives are the bare mass/coupling partial derivatives in the
statement, not derivatives along an unproved output-coordinate trajectory.

The arithmetic of (7a) is exact:

\[
\frac b\beta
\le1+\frac{3888}{2591N}+\frac{3N^3}{2591}
\le\frac{6482}{2591}N^3<3N^3,
\qquad
\frac{768}{1+m}\le\frac{1990656}{2591}<769.
\]

The resulting closed disks and complete derivative budget are therefore

\[
|z|\le\frac1{769N^4},\qquad
|w|\le\frac1{49152N^7},
\]

\[
9\,2^{29}p!q!\,769^p49152^q N^{11+4p+7q}.
\]

This is an explicit improvement over the exponential negative-mass price
of the direct absolute-Pfaffian coupling disk. The old physical mass disk
and the old exact mixed-response identities are correctly attributed as
inputs, not asserted as new results.

## 6. Read-only finite verification

I read the complete verification program and ran exactly one frozen replay:

```sh
python3 -I -B b08-next40p4/coupling/verify_full_complex_coupling_response.py --check
```

It exited zero and reported:

```text
Complete eight-state complex placement and all four sources checked.
PASS: 111 named exact checks; certificate unchanged.
```

The [replay receipt](replay_receipt.json) records the actual invocation and
before/after hashes. All twelve reviewed author/input files were unchanged.

The auxiliary model contains both gauge states and all four states of its
two-mode Fock space. It is not an approximation of the Wilson model. It
checks the nontrivial real polar unitary, noncommuting complete density,
normal complex ratio, both current orders and all sixteen spinor pairs.
It explicitly detects dropping the polar unitary, moving a ratio through
the density, omitting a source-boundary ratio, omitting the density
commutator, and using the adjoint at the same complex parameters.

All nine derivative orders \(0\le p,q\le2\) are computed exactly.
Independent labeled mark sums check the five declared vacuum orders,
every spinor pair at order \((1,1)\), and all four diagonal outputs at
\((2,1)\). The quotient, connected logarithm, explicit complex electric
denominator, \(m+z\) Ward identity and independent-product cross terms
are retained. The finite coefficient arrays compute exactly those
derivatives; they are not evaluated as parameter approximations. Arithmetic
is over rational real and imaginary parts.

The fixture period five and separation two are stated auxiliary algebra
parameters. They are not simulations at the theorem's physical period.
The infinite character series, arbitrary-regulator moments, operator
domains, physical source dictionary and all-order Cauchy conclusion are
analytic parts of the accepted proof, not conclusions from these finite
checks.

## Acceptance boundary

The positive lower bound is for the original partition \(Z_m\). It is
not a lower bound for \(c_1\tau_2-c_2\tau_1\). All source coefficients
may be holomorphic while that determinant vanishes. The products remain
products of independently integrated full physical amplitudes, and the
original Ward mass has its unchanged normalization and no extra factor
two. No critical-domain placement, physical residual limit, locality
closure or full renormalized trajectory is inferred. B08.2.2, B08.3,
B08.4 and B08.5 retain their existing uncompleted requirements.
