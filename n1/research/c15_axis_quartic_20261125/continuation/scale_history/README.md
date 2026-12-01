# Complete gauge-history Hessian: a uniform finite-width gap

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). [Issue 68](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/68).
Route: Wilson–Majorana. The original C15 acceptance statement is unchanged.

## Full finite-width theorem

[finite_width_history_gap.md](finite_width_history_gap.md) proves a
depth- and volume-uniform gap for the complete internal gauge-history
Hessian at a kernel-compatible flat center: the nested staircase of a
flat terminal field, or a compatible full gauge transform. Every
fundamental plaquette is identity and all 81 paths at every transition
equal its outgoing center link. Arbitrary compatible flat holonomies
are retained.

For the dimensionless scalar action with the original Wilson starting
term and common positive kernel width g, its full Hessian satisfies
\[
 H_g\ge
 \min\left\{\frac1{77514445392},
             \frac{\kappa}{59687712}\right\}I,
 \qquad \kappa=1-(\log Z)'(4/g^2)>0.
\]
The complete-path identity gives the strict one-step estimate
\[
 487\|dBA\|_2^2
 \le486\|dA\|_2^2+8748\sum_e\operatorname{Var}_r p_r(A).
\]
Summing it with every transition residual and the full forest
inequality proves the gap. No special test vector is assumed.

For the Hessian of the actual negative logarithm of the scalar weight,
the normalizer's exact analytic remainder further gives
\[
 \boxed{\quad
 \|(g^{-2}H_g)^{-1}\|_{2\to2}\le4844652837,
 \qquad 0<g\le1/4.
 \quad}
\]
This is uniform jointly in depth, volume, compatible flat holonomies
and the displayed coupling interval, in the original unrescaled
Pauli coordinates.

These Hessians differentiate the scalar action with original Haar
measures held fixed. Local-coordinate Haar Jacobians, integrated
fermions and complete interaction terms are not included. The
invertible forest description retains its gauge orbit and every
physical mode; the inverse acts on the entire independent internal
coordinate block. The physical next-input norm and source radii are
unchanged.

[starting_reference_gap.md](starting_reference_gap.md) supplies the
conditional interface for a twice differentiable starting reference
that vanishes at the flat center and is bounded below by \(cS_W\):
\[
 H_g\ge
 \frac{I}{3408\max\{974/c,22744849,17514/\kappa\}},
 \qquad
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 \le\max\{207462/c,4844652837\}
 \quad(0<g\le1/4).
\]
The pinned complete reference \(S_b^+\) supplies
\(c=(2/\pi)^{12}/722\). The pinned actual classical variational
reference \(A_b\) supplies \(c=1/204111709788672\), giving
\[
 \|(g^{-2}H_g)^{-1}\|_{2\to2}\le42345423536177470464.
\]
Its existing fixed-depth analytic theorem permits differentiation
at the flat center; its chart radius still depends on b. For another
proposed input, differentiability and the Wilson comparison remain
hypotheses. Every exact reference compensator remains in the
physical interaction. The theorem uses the complete, uncut history.

## Classical estimate and the complete slow history

[full_history_hessian.md](full_history_hessian.md) establishes
\[
 \|H^{-1}\|_{2\to2}
 \le3408[28j-(243/8)(1-9^{-j})],
 \qquad
 \max_i\|(H^{-1}f)_i\|_2\le95424\sum_\ell\|f_\ell\|_2.
\]
Every level norm includes all spatial coordinates and colors.
Its exact geometric consequence for every full force is
\[
 \max_i\|(H^{-1}f)_i\|_2
 \le11928(1-9^{-j})
       \max_\ell[9^{j-\ell}\|f_\ell\|_2].
\]
Uniform control of this last budget for the actual nonlinear
residual remains open.

[sharp_history_rayleigh.md](sharp_history_rayleigh.md) constructs
a real two-color test vector in the full operator, with every
actual mean residual and the terminal tangent exactly zero:
\[
 \frac3{14j}\le\frac{w^THw}{\|w\|_2^2}
 \le\frac{2\pi^4}{243j},
 \qquad
 \lim_{j\to\infty}j\frac{w^THw}{\|w\|_2^2}=\frac3{14}.
\]
Thus the classical Euclidean depth loss is present in the full
coordinate space. Similarity weighting preserves this spectrum.

[finite_width_slow_history.md](finite_width_slow_history.md) computes
the exact normalizer variance on that history. Its added Rayleigh
contribution lies between \(\kappa/126\) and \(49\kappa/864\).
The finite-width quotient is \(3/8+\kappa/72\) at depth one
and tends to \(2\kappa/63\) at fixed positive g. This evaluated
history and the separate full-gap proof have different scopes.

## Exact verification and separate reviews

| Result | Executed exact control | Separate AI review |
| --- | --- | --- |
| Classical bound and slow history | [verify_history_hessian.py](verify_history_hessian.py), [certificate](history_hessian_certificate.json) | [independent_review.md](independent_review.md) |
| Complete finite-width gap | [verify_dissipation.py](verify_dissipation.py), [certificate](dissipation_certificate.json) | [finite_width_gap_independent_review.md](finite_width_gap_independent_review.md) |
| All winding coefficients in the curl and strip identities | [verify_dissipation_winding_review.py](verify_dissipation_winding_review.py), [certificate](dissipation_winding_review_certificate.json) | The same distinct gap review |
| Starting-reference interface | Exact coefficient comparison and the two pinned reference theorems | [starting_reference_independent_review.md](starting_reference_independent_review.md) |

The first verifier passes all 324 ordered paths with 3,564 edge
occurrences, 324 relative links, 80 forest zeros, 244 independent
nonforest slots and 486 plaquette curls. It derives both exact
forest-square and path-variance polynomials, and checks both terminal
amplitudes by cyclotomic arithmetic at depths one through six.
The executed vector has two nonzero colors. The code does not
assemble the full Hessian; its full-operator bound is proved
analytically.

The dissipation verifier passes 5,832 complete paths, 108 full curl
rows, 108 strip identities and 78,732 filling occurrences. It checks
row sum nine, column sum \(1/9\) and outgoing-edge charge at most
three, including repeated periodic occurrences.

The distinct reviewer's additional verifier passes 126 curl rows,
126 strip identities and 91,854 filling occurrences, retaining each
periodic edge and its formal integer deck winding. On the period-one
quotient it retains six nonzero formal winding curl rows that
vanish after trivial-holonomy substitution. The identities are
checked before substituting arbitrary commuting adjoint holonomies.

The deterministic programs rewrite their certificates. The independent
replays compared regenerated bytes with the frozen receipts.
[verification_manifest.json](verification_manifest.json) records the
executed commands, authorship, exact receipts and finite scope.
The written arguments supply the all-depth, all-volume claims.

The coordinating agent separately accepted the classical packet.
Agent quartic_full_space_review separately accepted the complete
finite-width theorem and reviewed the starting-reference interface.
These are attributed AI reviews, with no claim of external human
refereeing or formal proof-assistant verification.

## Pinned inputs and remaining estimate

[source_manifest.json](source_manifest.json) records exact source
commits, byte-exact local input mirrors, output hashes, the live
Issue 68 read and upstream comparison. Scientific inputs include
PR71 at 9936bbf2469acf8295cfacbb925a3bef6c35e0a1 and PR53 at
092c9c7f927597f95352c0433c7549a3b147bb6f. The later PR53 head
05fda723b741d38b10bd35a4e7535faa35cd4eb5 changed none of the
imported gauge/history sources. The exact normalizer source is
also archived.

PR93 was read at scientific commit
0990c20ef270141628cdc9ca697c9189cbf3075d. Its intrinsic Majorana
inverse concerns a different complete operator; it does not supply
the gauge-Hessian estimate or nonlinear forcing decay.

The remaining nonlinear problem requires uniform local control of
the minimizing fields, spatially rooted inverse and Taylor
coefficient bounds, and identification with the whole compact-fiber
minimum at curved terminal fields. The prior curved relative-action
constant is unchanged. Signed Majorana normalization, the physical
prefactor and the complete output-to-input source estimate remain
separate obligations.

No generated interaction is dropped, no source radius is enlarged,
and no C15 completion or score change is requested. This packet
contains local work only; its authors made no remote mutations.
