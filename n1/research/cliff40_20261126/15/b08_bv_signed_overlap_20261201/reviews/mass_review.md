# Independent review of the complete-current recurrence

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input: `2168fa69d7deaceaffd9c669cf2d49ea534cd650`.

This is a distinct internal AI mathematical review of the calculation
by `/root/same_mass`. I did not author its recurrence, determinant
kernel, or executable. The companion inside-clover identity was
authored by `/root/signed_source` and is separately reviewed here.
No external human review or formal proof-assistant certification is
claimed.

## Exact source and readout algebra

I read the full manuscript and checker, the companion all-field
source identity, the original condition, the pinned complete-current
formula, and the inherited strict Wronskian theorem. The new physical
insertion is precisely the last two lines of the source identity,
with both temporal and spatial transported-curvature terms. It is
not defined by an auxiliary transition array.

The original disjoint two-source integral eliminates the Wilson
equation-of-motion insertion by its complete Grassmann contact
identity. Gauge support of a neighboring clover does not move the
gluino differentiated in that identity. The field equation is not
set to zero before integration. With the original readout conventions,
the recurrence therefore gives exactly

\[
\begin{aligned}
2\tau_1&=(1+m)c_1-
\frac{c_1(t+1)+c_1(t-1)}2+\partial_0^cc_2+
\ell_1(\mathcal G^\Phi),\\
2\tau_2&=(1+m)c_2-
\frac{c_2(t+1)+c_2(t-1)}2+\partial_0^cc_1+
\ell_2(\mathcal G^\Phi).
\end{aligned}
\]

I independently substituted both lines into the original numerator
and determinant. The derivative cross terms cancel in the numerator;
the explicit mass terms cancel in the determinant. The factor of
one quarter in the centered difference of the complete squared
current follows from

\[
\frac{c(t+1)-c(t-1)}2
\frac{c(t+1)+c(t-1)}2
=\frac{c(t+1)^2-c(t-1)^2}{4}.
\]

Thus manuscript equations (4), (6), and (17), including every sign,
the factors of two, and the common \(Z_N^2\), are correct. The
centered difference was not treated as a continuum derivative.
The insertion remains in both physical identities.

## Complete positive reference and strictness

The ordered form of \(c_2(l)+c_1(l)\) agrees with the inherited
complete-current formula. Its coefficient is
\(\|\langle r|T_\chi|s\rangle\|^2-
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle\), with the complete four-spinor
contraction and normalization \(1/(N^3Z_N)\). The coherent adjoint
gives the stated reflection of the full currents. Ordered equal-gap
rows remain present, including their degeneracies and momenta.

At time \(t-1\), the two independent history weights are exactly
\(\lambda_r^{N-t-1}\lambda_s^{t-3}/(N^3Z_N)\).
Using \(N=3t\), the unsymmetrized product of the two current
combinations, followed by interchange of the complete histories,
gives the factor \(1/8\) and the kernel

\[
\left(\frac{\lambda_{s_1}}{\lambda_{r_1}}-
      \frac{\lambda_{s_2}}{\lambda_{r_2}}\right)
\left[\left(\frac{\lambda_{s_1}}{\lambda_{r_1}}\right)^t-
      \left(\frac{\lambda_{s_2}}{\lambda_{r_2}}\right)^t\right].
\]

Both factors have the same sign. The two positive products before
subtraction are finite neighboring-time currents, so finite partial
sums and monotone convergence justify the entire nonnegative
double sum. There is no inverse-transfer estimate in this step.

Equality would put every nonzero ordered weight at one common
positive eigenvalue ratio. The sum current would then have a single
exponential dependence; its reflected partner has the opposite
exponential dependence. Substitution makes
\(c_1\partial_0^cc_1-c_2\partial_0^cc_2=0\), contradicting the
inherited strict theorem. Reversing the two signs gives another
strictly positive reference, and their sum is exactly \(W\).
Consequently manuscript equation (10), with strict lower and upper
bounds, holds throughout its declared original mass cap. This is a
theorem about the reference in the exact determinant identity;
the determinant retains its signed insertion.

## Positive-endpoint limits and their scope

I read the separately pinned frequency theorem at PR207 commit
`375d6163f41b28920b69e719b300b5aaa38eb3a5`. Its full-current
consequences provide the neighboring-time ratios and
\(W/(c_2^2-c_1^2)\) used here. Multiplying the two ratios before
taking the centered difference gives the stated squared-current
limit. In particular,

\[
\sinh\log\frac{2593}{2592}
=\frac12\left(\frac{2593}{2592}-\frac{2592}{2593}\right)
=\frac{5185}{13442112},
\]

and the numerator reference divided by \(W\) tends to
\(5185/26884224\); the determinant reference divided by \(W\)
tends to \(1/2\). These constants and factors are correct.

The manuscript's one-sided insertion inequality is exactly
equivalent to the original positive numerator at the same mass.
Its proposed lower-limit condition would imply an eventual positive
endpoint, but the condition is not proved. A finite prefix, if part
of the declared regulator family, would still need coverage before
awarding an endpoint-supplier atom. The inherited frequency theorem
alone does not bound the remaining signed electric/source overlap.
The same-mass elimination identity does not bound \(-\tau_1\) at
a numerator zero and does not establish a regular tuning witness.

## Executable review and replay

The checker has two primary groups. I checked the symbolic
finite-readout algebra and the construction of every complete
four-spinor fixture. At \(N=36,39,42,45\), the ten ordered rows
include four common momenta, all reverse arcs, equal-gap current,
and a nonzero electric source where the full current vanishes.
The independent-history kernel matches the reference with 54
strictly positive terms at each period. All three signed-cap masses
are retained. The reverse-arc and equal-gap deletion controls detect
their intended errors.

The auxiliary per-transition insertion is explicitly confined to
the algebraic fixture. Its numerator and determinant signs are
correctly named `fixture_numerator_sign` and
`fixture_determinant_sign`; they are not physical endpoint signs.
The all-field source proof supplies the physical recurrence.

I ran the final checker read-only with `python3 -I -B`, without
`--write-receipt`. It exited zero. Its stdout matches the saved
receipt byte for byte. This replay adds no primary group. The
finite tests supplement the analytic proof; they do not evaluate
the original Haar integral or bound its insertion.

## Accepted bytes and decision

Paths are relative to this packet; these hashes were computed by
the reviewer after the final naming correction and replay.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `mass/complete_current_recurrence_and_determinant.md` | 12763 | `e33fe86ebe6958a3edc66325ff80fd390fd050a882e2e5dcc760b7b8982cde80` |
| `mass/verify_current_recurrence_and_determinant.py` | 11276 | `20c55508303b04a3b99152f83b3d106db6770cf33234cb54aa91a3e7ee2ae9c2` |
| `mass/current_recurrence_and_determinant_receipt.json` | 4466 | `466ef19ffcd54b42e57c6c9d5a015a72012d4f63c0eb0c6b584340bfbd4fbb81` |

Accepted at the stated mathematical scope. The original signed
insertion comparison, actual endpoint suppliers, and admissible
mass/residual sequence remain unproved. New completion credit is
zero; the unchanged reviewed score is \(1011/25=40.44\).
