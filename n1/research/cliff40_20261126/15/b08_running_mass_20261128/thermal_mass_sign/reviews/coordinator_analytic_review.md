# Distinct internal AI analytic review of the original pure-electric field

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Mathematical author: ChatGPT, GPT-6 Astra Pro, `/root/thermal_mass_sign`.
27 November 2026, America/Los_Angeles. Issue 149, task `cliff40-15`.
Immutable input: `7975559cfced4d02dced8ed40a9e011bf7b3771c`.

**Result: accepted at the stated original-field scope.** This is a
separately tasked internal AI review, not external human refereeing or
formal proof verification. The reviewer did not construct the field or
author its analytic argument. The final frozen artifacts, independent
input-tree checks and actual replay are recorded in
[the review snapshot](coordinator_review_snapshot.json).

## 1. Original field content and clover normalization

I checked the source's four ordered clover paths against the original
Wilson Ward theorem. Each of the four leaves appears before the sum is
taken. For the homogeneous links in the proof, the five other curvature
planes vanish because their original plaquettes are the identity.
The color-two coefficient is the actual evaluated curvature, not a
replacement of the full color field.

The fundamental trace gives the action exactly as stated. There are
`N^4` nontrivial `01` plaquettes, so the factor is `8N^4`, with the
original `S_W=2 sum_p(2-tr U_p)` normalization. The adjoint plaquette
distance is bounded by twice the fundamental distance. Its largest
rational bound in the admitted family occurs at `N=6`, and

\[
4\,2^{-24}6^{-6}=\frac1{195689447424}<\frac1{155520}.
\]

The current calculation keeps the original complete four-spinor
matrices. The Clifford anticommutator gives `S_0=-T_0` and
`T_0=gamma_0 chi` on this field. Therefore both centered time differences
and both original trace functionals give the stated exact numerator
cancellation. The conditional mixing readout also follows directly:

\[
\frac{(-\tau_1)c_2-(-\tau_2)c_1}
{c_1\tau_2-c_2\tau_1}=1.
\]

## 2. The entire inverse and original Pfaffian

The flat comparison includes every spatial momentum and all three
adjoint temporal phases. The two charged phase sets permute the
antiperiodic temporal set; the neutral set stays present. The exact
singular-value expression in equation (10) is for the full Wilson
matrix. At odd period the temporal momentum `pi` is covered by the
Wilson diagonal, not by an invalid positive sine lower bound. All
remaining temporal momenta have sine magnitude at least `2/N`.

The complete direction-one change has norm at most
`2^(1-4N)N^(-6)`. Its two opposite hopping terms act in orthogonal
Clifford factors, so their combined norm does not acquire an extra
factor two or a volume factor. The reverse triangle inequality and
full resolvent identity consequently yield

\[
\|D_W(m;U)^{-1}\|\le N,
\qquad
\|D_W(m;U)^{-1}-D_W(m;U_1=I)^{-1}\|
\le2^{-4N}N^{-4}.
\]

The original real structure, unitary charge matrix and positive-mass
orientation are the pinned source statements. The cap is connected and
the full matrix remains invertible throughout it, so the real oriented
Pfaffian keeps its positive sign. The determinant modulus involves all
`12N^4` singular values; its square root gives precisely

\[
w_m(U)\ge N^{-6N^4}.
\]

This is a proved finite-background inverse estimate and does not assume
a physical mass gap.

## 3. Complete source sum and the strict determinant margin

The exact sum over the original spatial source evaluates its characters;
it is not a deletion of field modes. The full Pfaffian is retained
separately. The two temporal directions have opposite antiperiodic
image signs and the denominator `1+(1+m)^N`. I checked the four Clifford
traces in equation (16), including the sign of the second readout.

The error in each original conditional coefficient is bounded by

\[
4N^3\bigl(2^{-4N}N^{-4}\bigr)=\frac{2^{2-4N}}N.
\]

Both neighboring errors occur with coefficient one half in a centered
time difference. The determinant comparison includes four linear
product errors and both quadratic errors. Its exact reference
determinant at the prescribed separation has negative sign because
`sin(4pi/3)=-sqrt(3)/2`.

The elementary lower bound for its magnitude is
`2^(4-3N)/N`. Relative to half that bound, the entire determinant error
is

\[
2^{3-N}+\frac{2^{2-5N}}N
\le\frac18+\frac1{6\cdot2^{28}}<1.
\]

The original conditional determinant therefore has the asserted strict
negative bound at every admitted period and every mass in the cap.
The reference positive `c_2` bound follows from both thermal exponents
being at most `N-3`; subtracting the same explicit error preserves
`c_2/(F_{01}^{\,2})^2>=2^(-2N)>0`. Conditional reality is justified by
the full antiunitary real structure, not inferred from proximity to a
real reference number.

Compactness of the mass cap and finite-dimensional continuity justify
the common open neighborhoods. Their endpoint mass-shift magnitude
exceeds `1/3456`, which is strictly larger than the proposed `1/5184`
uniform pointwise margin. Positive Haar measure is asserted without a
uniform probability rate.

## 4. Physical-scope audit

The integrated Ward identity requires gauge integration. The proof
explicitly does not use it conditionally and does not identify the
conditional difference `mathfrak m(m;U)-m` with a fixed-field `B_0`
quotient. This distinction was requested during review and is present
in the frozen version.

The original full physical numerator forms products of separately
integrated amplitudes. Substituting the pure-electric relation in only
one history gives a generally nonzero cross-history expression. The
full magnetic-current source `S_0+T_0=gamma_0 chi^B` is retained.
Thus the construction cannot be presented as a tuned physical mass,
as a sign theorem for the gauge integral, or as nonexistence of a
physical tuned sequence.

The pointwise obstruction is genuinely new at this scope: an actual
full original Wilson field now has a nonzero conditional determinant
and an explicit full Pfaffian bound, with the failure occurring inside
the specified smooth plaquette domain. No arbitrary auxiliary thermal
matrix is substituted for that field.

## 5. Actual replay and acceptance

I executed the frozen checker without its write option:

```sh
python3 -I -B running_mass40p45/thermal_mass_sign/verify_admissible_pure_electric_currents.py
```

It returned exit code zero, and its output matched the frozen
certificate byte-for-byte. All seven declared grouped exact checks
passed. I separately matched all three captured source files to the
complete immutable input tree by Git blob, SHA-256 and byte count.
The artifact hashes stayed unchanged across the replay.

The finite 72-coordinate fixture checks its declared full temporal,
spinor and color identity at `N=6`. It is not a full four-dimensional
gauge integral or a substitute for the written arbitrary-period proof.
The exact replay adds no new primary check count. No full `N=36`
physical integral was evaluated.

No blocking analytic issue remains for the stated construction and
pointwise limitation. B08.3 remains open; this review assigns no
scientific completion credit.
