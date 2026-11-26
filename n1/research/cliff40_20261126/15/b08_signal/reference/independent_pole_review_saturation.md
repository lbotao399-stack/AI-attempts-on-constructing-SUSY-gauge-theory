# Distinct internal AI review of the nearest reference poles

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_saturation`.  
**Author reviewed:** ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.  
**Human operator:** Li Botao.  
**Date:** 26 November 2026, UTC.  
**Scope:** Sections 5–6 of `reference_mass_jets.md`, including the original
full-current residues, all-mode regularity and the full Ward-ratio
cancellation. This reviewer did not develop those sections or their
residues with the author. This is internal AI review, not external
human refereeing or formal verification.

**Decision:** accept these bounded reference statements. No correction
is requested; B08 remains open and Wilson40 is unchanged.

| File | SHA-256 reviewed |
|---|---|
| `reference_mass_jets.md` | `658963b817d21a49384f8fae78bd546b55cef484e7e3cc40c3a74543c803926e` |
| `verify_reference_mass_jets.py` | `2e41f81b5dc35148871287c1e02df0041d77fe2ff2ac64c8ac0f0d9c17f85032` |
| `reference_mass_jets_certificate.json` | `4da0a7bbd0ec8e9beb64864672b53c4db6bc5e841791dde8b4d638e7730c5955` |
| `source_registry.json` | `379c67152a90dc95d7a821a63e3f047ad40c4253a52328e3305ed333bfa0af62` |

## Complete momentum regularity

I derived the possible complex-mass poles directly from the full
four-spinor Wilson symbol. For every original thermal momentum, their
squared modulus is

\[
2\sum_\mu(1-\cos k_\mu)
+2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu).
\]

Every term is nonnegative. The temporal contribution is at least
\(2[1-\cos(\pi/N)]\). Any nonzero spatial momentum makes the first
sum strictly larger. Equality requires exactly spatial zero and
\(k_0=\pm\pi/N\). Thus the nearest possible poles are precisely
\(e^{\pm i\pi/N}-1\); every nonzero spatial contribution is analytic
at both points. The clover covariance is independent of the fermion
mass, and the original centered time difference introduces no new
mass denominator. This covers every term of the full finite Fourier
sum, not only its spatial-zero part.

## Residues with both thermal images

I differentiated the denominator \((1+m)^N+1\) in equation (34),
before imposing \(t=N/3\). At the upper pole the two residues are

\[
\frac{e^{-i\pi t/N}-e^{i\pi t/N}}{2N},\qquad
\frac{e^{-i\pi t/N}+e^{i\pi t/N}}{2N}.
\]

At the prescribed separation these become
\(-i\sqrt3/(2N)\) and \(1/(2N)\), respectively. The sign of the
first value retains both antiperiodic images.

I checked the complete zero-spatial contraction against the imported
compact covariance and all-period determinant proof. The three
electric planes have coefficient \(-2/N\); the three magnetic
planes have coefficient \(1/N\). The magnetic contribution is not
discarded. Summing the original probe's two columns gives exactly
the three rows in equation (36), including the overall \(N^{-4}\).

The centered difference of the two finite powers gives the common
factor

\[
\frac{(1+m)-(1+m)^{-1}}2,
\]

which equals \(i\sin(\pi/N)\) at the upper pole. It is not replaced
by the bare mass or by a continuum energy. Applying these identities
to all six original channels gives exactly

\[
\begin{array}{c|c}
\text{channel}&N^5\operatorname*{Res}_{m=e^{i\pi/N}-1}\\ \hline
c_{1,0}&-6\\
c_{2,0}&-18i\sqrt3\\
\tau_{1,0}&-12i\sin(\pi/N)\\
\tau_{2,0}&12\sqrt3\sin(\pi/N)\\
s_{1,0}&6i\sin(\pi/N)\\
s_{2,0}&-18\sqrt3\sin(\pi/N).
\end{array}
\]

Since the nonzero spatial contributions proved regular above are still
present, these are residues of the full reference channels. The
nonzero \(c_{2,0}\) residue proves its stated exact Taylor radius;
the Fourier-symbol argument rules out any pole at a smaller radius.

## Determinant and Ward-ratio cancellation

Direct multiplication of the independently derived residues gives

\[
(-6)(12\sqrt3\sin(\pi/N))
-(-18i\sqrt3)(-12i\sin(\pi/N))
=144\sqrt3\sin(\pi/N),
\]

\[
(-18\sqrt3\sin(\pi/N))(-12i\sin(\pi/N))
-(6i\sin(\pi/N))(12\sqrt3\sin(\pi/N))
=144i\sqrt3\sin^2(\pi/N).
\]

Their common scale is \(N^{-10}\). The determinant's double-pole
coefficient is nonzero for every admitted period. Cross products
with a nonzero-spatial analytic term have at most a simple pole;
products of two such terms are analytic. They therefore cannot
alter either displayed coefficient. Multiplication of numerator and
denominator by \((m-e^{i\pi/N}+1)^2\) gives analytic functions with
a nonzero denominator at the point. The original ratio has a
removable singularity there and its continued value is exactly
\(i\sin(\pi/N)\). The full reference has real coefficients under
complex conjugation, giving \(-i\sin(\pi/N)\) at the conjugate pole.

This argument retains the entire regular remainder. It does not
approximate the Ward ratio by its spatial-zero contribution away
from the two specified points. The harmonic-deletion calculation
is only a negative control and is not part of the theorem.

## Review boundary

This was an analytic residue and all-mode audit, not a repeat of the
complete mass-jet verifier. The separate main review records the
executed 797-check replay. No test result is claimed here for a
command that this reviewer did not run.

The statements refer to analytic continuation of the identified
fixed-period compact reference rational functions. They do not
assert a complex-mass weak-coupling limit at a singular point or
uniformity along \(g_N^2=K_0/\log N\). Current poles do not prove
Ward-ratio poles; the displayed cancellation is exact. No new
physical-partition lower-bound condition, source restriction, or
interacting B08 conclusion is introduced.
