# Independent AI review of the complete canonical curvature and mass-source bounds

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
The source proof and verifier were authored by the distinct sources
agent. Task stage41-physical-20261125, Issue 107, under Issue 104.
Canonical input: 2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb.
This is a separately attributed internal AI review, not external human
refereeing or formal proof certification.

**Decision: accept the stated analytic theorem and its bounded physical
scope.** The estimate applies to the entire original canonical source
functional, preserves the original radius \(h=2\), and retains the
physical \(g^2\) factor for two clovers. It gives a volume-independent
constant on the stated shallow negative-mass window and on the
nonnegative-mass interval. It does not supply the actual primal norm
of arbitrary physical-resolution sources, a critical trajectory, or a
lower bound on the signed separated Ward determinant.

## 1. Exact reviewed files and primary inputs

| File | SHA-256 |
|---|---|
| [complete_canonical_curvature_bound.md](complete_canonical_curvature_bound.md) | f3d8d85fcc8f9cba5fa57bef42d62f2fc141f4d494b9ee2c77873bc3c2b78c35 |
| [verify_complete_canonical_curvature.py](verify_complete_canonical_curvature.py) | 1bcc26ad0e7cd2bfbf1f39839edaeaf81887f4a4bf78b7598e4ee9d6d4ea749c |
| [complete_canonical_curvature_certificate.json](complete_canonical_curvature_certificate.json) | b72aacf70faf062a2087fe9e421a6523280b4bbbad3fc6b4557397af1cbfc13a |

I independently retrieved and read the relevant primary inputs:

- PR97 at c409b8fa5bf52ef2bbd29daca1b1a30074f4010b,
  the full displaced-mass source comparison in
  [wilson_temporal_clover_sources/README.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c409b8fa5bf52ef2bbd29daca1b1a30074f4010b/n1/research/wilson_temporal_clover_sources/README.md),
  especially equations (3)–(5).
- The same PR97 pin's
  [one-plane pure-gauge convolution comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c409b8fa5bf52ef2bbd29daca1b1a30074f4010b/n1/research/wilson_signed_magnetic_contact/README.md),
  with the original Haar normalization.
- The canonical
  [full Wilson mass normalization](../../stage45_curved_20261124/mass/wilson_mass_normalization.md),
  including the unremoved pure-gauge partition and \(m>-1\) domain.
- PR93 at 0990c20ef270141628cdc9ca697c9189cbf3075d,
  [local_mass_sources.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md),
  blob e6b20fe67c6b3eb77cd533cd5a42bbae62d88544, equations
  (13)–(17) and their physical transfer normalization.
- The frozen
  [C10 norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/joint_density_norm.md),
  and the preceding
  [complete density/source comparison](../../stage41_ward_20261124/sources/canonical_norm_ward_comparison.md).
- PR75 at 437bce05fdfb2d49052d14d78b1ffa0555028145,
  [the original Ward prescription](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md).
  Its authorship by Claude Code, Anthropic claude-fable-5-2, under
  Li Botao is retained.

I did not author the source theorem. My scalar proof in the adjacent
directory has its own review by the mass agent and is outside this review.

## 2. The original signed functional and the radius-two contraction

The extension of the PR97 pointwise argument is valid. With its
existing \(m',\delta,H'\), the required contraction uses only
\(H'\ge m'I\) and \(0\le\delta\le2m'\). It does not require the
original signed mass to be positive. The Majorana transpose identity
gives paired singular values; multiplying the complete row coefficient
by the comparison vacuum cancels the possible inverse singular values.
The resulting inequality extends through original Pfaffian kernels
because each numerator is the original finite Berezin polynomial.
No division by a pointwise signed Pfaffian is made.

For \(m'=|m|+64/V\), the zero Fourier term costs exactly \(1/64\).
The nonzero estimate counts all centered momentum representatives.
I checked the shell polynomial \(64j^3+16j\), the harmonic sum,
and the monotonicity calculation in equations (6)–(8). I also
independently recomputed the five small-period values:

| \(N\) | Exact bound checked |
|---|---:|
| \(3\) | \(13/27\) |
| \(4\) | \(381/512\) |
| \(5\) | \(16/15\) |
| \(6\) | \(5015/7776\) |
| \(7\) | \(124/147\) |

For \(N=6,7\), the sine chord on \([0,\pi/6]\) gives
\(\sin(\pi/N)\ge3/N\); the other small periods use \(2/N\).
Each displayed bound is less than \(505/384\). Thus the complete
diagonal estimate is
\[
 \frac1{64}+\frac{505}{384}=\frac{511}{384},
 \qquad
 3\frac{511}{384}=\frac{511}{128},
 \qquad
 \frac{511/128}{2^2}=\frac{511}{512}<1.
\]
All \(12V\) generators and degrees through saturation are covered.
Taking the original complete canonical coefficient sum proves the
functional bound with no source-order factorial or selected subset
assumption. The gauge coefficient may depend jointly on all spacetime
links, because the estimate holds before its compact supremum.

The physical partition comparison uses exactly
\(Z_m\ge(1+m)^{6V}Z_{\rm gauge}\); its pure-gauge factor is not
silently set to one. The logarithm of the comparison ratio costs at
most \((384+12V[-m]_+)/(1+m)\). The stated shallow window and
nonnegative-mass uniformities follow with their displayed constants.
For nonnegative mass the alternate displacement \(2/V\) gives
\[
 \frac12+\frac{505}{384}=\frac{697}{384},\qquad
 \frac{2(697/384)}4=\frac{697}{768}<1,
\]
and the partition ratio is bounded by \(e^{12/(1+m)}\).

The proof concerns the stronger canonical norm. It does not infer
the same estimate from the weaker invariant exterior norm or assert
unitary invariance of the canonical entry norm.

## 3. Original curvature normalization

The positive comparison law uses the original gauge weight and
positive comparison Pfaffian. Its orientation pressure tilt costs
at most
\[
 8^{6V}2^{3V/2}=2^{39V/2}.
\]
Jensen and translation invariance therefore give the actual bound
\(\mathbb E_{m'}u_p\le39\log2/\beta\).
With the original anti-Hermitian color generators, each clover is
one half of the sum of the four quaternion vectors. Thus its
second moment has the bound
\[
 2\cdot4\,\frac{39\log2}{\beta}
       =78\log2\,g^2.
\]
I checked the factor of two in the quaternion convention and the
four leaf count. The same positive expectation permits
Cauchy–Schwarz for any two planes and locations, including
coincident clovers. Taking a compact supremum of an additional joint
spectator does not remove these curvature factors.

The extra current rows use the single-site full spin-color row
estimate. Their factors are \(\sqrt{511/128}\) and \(511/128\)
for one and two rows. The existing canonical polynomial keeps its
contracting degree weights. This does not expand away or omit any
spinor or color direction.

## 4. Full mass marks and the physical denominator

The mass derivative inserts the entire existing
\(-\lambda^TC\lambda/2\), with all six unit pairs at every site.
A unitary decomposition is applied only to that insertion. The
canonical coefficients of the arbitrary polynomial remain in
their original basis. The new pair factor \(511/128\), combined
with the exact physical denominator derivative, gives precisely
the \(6V[511/128+(1+m_-)^{-1}]\) factor in equation (22).
The product rule includes \(\partial_mQ_m\). The mass-dependent
comparison measure is not differentiated in place of the original
functional.

For every complex uniform shift, the PR93 complete local-mass
polynomial supplies equation (23). The disk
\(|z|\le(1+m)/(48V)\) has
\[
 (1+1/(48V))^{6V}<8/7,\qquad
 |Z_{m+z}|\ge6Z_m/7.
\]
The numerator retains every distinct mass pair and every source
degree. Its full binomial bound and Cauchy's formula give equation
(26), including the exact exponential factor
\(\exp[511(1+m)/1024]\). Fully saturated numerators remain constant
in the mass shift while their normalized coefficients retain the
entire denominator.

These estimates supply the stated \(Vm\) coordinate bounds.
They do not erase the \(N^3\) factor for the physical \(Nm\)
coordinate or the \(Vg^2\) factor for \(m/g^2\).

## 5. The six original amplitudes and complete source contacts

The current and probe definitions agree with PR75. Both trace
contractions are unitary; their four complete spinor rows cost
four. The six curvature planes in each full \(S_0,\chi\), the
three electric planes in \(T_0\), and the two centered-difference
coefficients of magnitude one half give exactly the counts in
equation (28). The spatial sum costs \(V_s\). The original Ward
prescription retains \(N\ge6\), \(3\mid N\), \(t=N/3\).
The more general functional theorem separately permits \(N\ge3\).

For a source-free full interaction, I checked the normalized
quotient and its mass derivative in (29)–(30), including the
denominator \(1-A_{\rm terminal}r\). The terms multiplying the
vacuum error and the numerator error are distinct.

For a source-dependent interaction, the prescribed radius
\(\rho/g\) is an additional actual input condition. In the quadratic
Ward coefficient the exact product has the source-free term with
both original rows, each linear source jet with the remaining row,
and the full quadratic contact. The two curvature factors, the
single-row \(g\) factor times the jet's \(g/\rho\), and the
quadratic contact's \(g^2/\rho^2\) give (31). The entire jet
coefficient sum already pays its spinor labels; an additional
unjustified trace multiplicity is not needed.

Differentiating the exact normalized difference gives (33).
The extra linear/contact numerator has no reference value to
multiply by a vacuum error. Its derivative therefore has the
single coefficients displayed there, while the original Ward
numerator has the full earlier quotient factors. The identity
\(\partial_m\langle1\rangle_m=0\) is retained.

The final text explicitly states that (31)–(33) concern the six
specified quadratic coefficients, with all other external degrees
zero. Every other coefficient remains in the physical polynomial.
An additional generating-norm claim pays the actual primal norm
of those extra source factors or of an explicit complete insertion.
A common source-independent scalar cancels with its mass derivative;
a source-dependent scalar contact does not.

## 6. Independent exact replay

I executed, from the repository root:

    python3 -I -B n1/research/stage41_physical_20261125/sources/verify_complete_canonical_curvature.py

The replay completed successfully and reproduced the author-file
hashes above and the complete source digest
b3e4e34ddf5fea84f9054f9dd5f06d11b177c6f07d17e18ed9ee7ff5b4a0a14e.
I also read the verifier's full constructions and normalization.

| Independently reproduced check | Count |
|---|---:|
| All Fourier momenta at the seven stated periods | 29,491 |
| Exact full/nonzero Green sums | 21 |
| Small-period rational bounds | 5 |
| Complete source labels across both families and three centers | 24,576 |
| Independent exponential/Pfaffian polynomial coefficients | 57,344 |
| Row-specific paired inequalities | 12,288 |
| Paired constant and canonical-radius inequalities | 24,576 |
| Complete even-source mass coefficients | 86,016 |
| Exact zeros beyond source saturation | 36,864 |
| Odd-source zero coefficients | 86,016 |
| Complete auxiliary partition coefficients | 21 |
| Curvature second moments | 12 |
| Signed integrated values and normalized derivatives | 49,152 each |
| Complete external-contact product coefficients and derivatives | 49,152 each |

The exact rational number-field arithmetic retains all Fourier
multiplicities, including the zero mode in each displaced Green
sum. The two twelve-generator affine skew families retain the
full exponential and every source label. They have noncommuting
kinetic/hopping parts; the signed family includes a negative
vacuum, an exact kernel, and a nonzero saturated coefficient.
The signed two-fiber integral keeps its exact partition ratio.
The entire twelve-tag contact polynomial pays its full additional
generating norm.

These are auxiliary finite controls. They are not an evaluation
of the physical interacting Wilson integral, a reduced substitute
for that integral, or proof of volume/scale uniformity. The
uniform statements use the analytic arguments reviewed above.

## 7. Scope and milestone decision

The complete original functional and curvature/mass-source bounds
are established at the displayed domains. The following are
explicitly not supplied:

- A volume-independent primal norm for every physical-resolution
  composite generating polynomial or its transported descendants.
- Smallness of the actual repeated interaction in the stronger
  canonical norm, including its coupling-weighted source jets.
- A new conditional coarse-gauge comparison without its exact
  full density/source dictionary.
- Control of the exponential \(V[-m]_+\) cost at a negative
  displacement of order \(g^2\) on the prescribed logarithmic
  running sequence.
- A nonzero signed separated Ward determinant, its required
  relative mass response, or a critical bare-mass trajectory.

No source or fermion coefficient is discarded to obtain the
accepted estimates. The result strengthens the physical inputs
but does not complete B08, C14, C15, or C18. The unchanged
criteria and score 40 remain appropriate.

**Signed:** ChatGPT, GPT-6 Astra Pro, curved_scalar agent,
independent reviewer under Li Botao.
