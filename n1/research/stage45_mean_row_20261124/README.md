# Exact tests of the remaining source and mean estimates

**24 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI system: ChatGPT, GPT-6 Astra Pro.**

Task stage45-mean-row-20261124, [Issue 83](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/83),
bounded child of the continuing [45-point objective](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).
Input dc83e119eb1fd5ed4f85ca69f6e56087546cc824, tree
d981585c0d3f04f38ff74783b019e559af300e13. This follows merged
[pull request 79](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/79);
its original proof files are unchanged.

**Result:** two proposed fermion-radius repairs fail exact tests, and
thermal positivity alone does not provide the missing absolute
normalization. The results concern specified sufficient mechanisms.
They do not disprove physical blocking closure, exclude a different
proved norm, or award a milestone point. Scores remain **25 / 26 / 40**.

## 1. The actual canonical mean already exceeds one

Use the original Wilson operator and forest average. In the notation
of the [full Majorana completion](../stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md),
\(G=(D_W(0)+Q^\dagger Q)^{-1}\), and the retained-field part of the
actual fine mean is \(\sqrt3GQ^\dagger\).

The [canonical-row proof](background/thermal_canonical_mean_row.md) uses
the full thermal \(12^4\) lattice, the original pinned gamma matrices,
all four spinors and all three adjoint colors. A cell-constant
pure gauge preserves every within-cell forest link. Its full
retained test vector has 3,072 nonzero entries, each of modulus
at most one.

The exact rational certificate and the proved inverse bound two give
the following lower bound for one entry of \(GQ^\dagger\) applied
to that complete test vector:
\[
 \frac{1904363}{3145776}-\frac{2729}{1572888}
 =\frac{1898905}{3145776}>\frac7{12}.
\]
Consequently the complete canonical row norm obeys
\[
 \left\|\sqrt3GQ^\dagger\right\|_{\rm row}
 \ge\frac{7\sqrt3}{12}>1,
 \qquad
 \left(\frac{7\sqrt3}{12}\right)^2=\frac{49}{48}.
\]
The [checker](background/verify_thermal_row_exact.py) reconstructs
all 248,832 complex fine equations, including 497,664 integer
residual entries, 55,296 internal positive links and 3,456 directed
thermal seam hops. The [certificate](background/thermal_row_exact_certificate.json)
records the exact residual and error bounds.

The [stored candidate](background/thermal_row_rational_candidate.json)
contains rational full fields. Its
[floating generator](background/generate_thermal_row_candidate.py)
is supplied for reproducibility, but the checker trusts none of its
Fourier calculations or diagnostics. It uses Python integers and
fractions only.

This is a counterexample to the uniform canonical contraction
hypothesis in [the prior next-input note, equation (20)](../stage45_interface_20261124/background/exact_next_input_bounds.md).
It is not an enumeration of an exterior algebra with 3,072 generators.
All original source prefactors, contacts and higher interactions remain
in the exact completion; a lower bound for its linear mean suffices
to refute that particular hypothesis.

The same proof controls every link perturbation with Pauli-component
radius at most \(2^{-26}\), and every real mass with
\(|m|\le2^{-19}\). Its exact resolvent error is at most
\(111/32768<1/200\), leaving the canonical mean row strictly above
\(201/200\). Intersect this domain with the actual GOOD radius and
any smaller existing component domain; no older hypothesis is enlarged.

The initial \(9^4\) diagnostic used a unitarily equivalent spin basis.
That does not preserve canonical entry sums. Rechecking the original
basis removed that candidate before proof authoring. The written
proof and exact certificate use \(12^4\) throughout.

## 2. The existing global invariant norm does not fix this mean

The [source-norm proof](sources/source_norm_obstructions.md),
section 4, uses an allowed flat temporal holonomy that cancels the
antiperiodic spin sign on two adjoint color directions. These supply
test vectors of the full operator; no physical field is removed.
The complete cell normalization gives exactly
\[
 \left\|\sqrt3GQ^\dagger\right\|_{\ell^2\to\ell^2}
 \ge\frac{\sqrt3}{1+m}.
\]
At zero mass the test vector is expanded by exactly \(\sqrt3\).
The distinct auxiliary contact-reference mean
\(Q^\dagger/\sqrt3\) is not the physical Gaussian mean.

The same proof derives the full exterior-norm comparison and the
possible sitewise invariant alternative. A coefficientwise comparison
must use identical envelope and Taylor aggregation on both sides.
It does not exchange a supremum with a sum, and does not identify
the existing global C10 norm with the stronger local analytic norm.
An invariant internal-block norm remains a possible direction, with
its full integration, extraction and source estimates still to be proved.

## 3. Positive transfer does not settle arbitrary-history normalization

Sections 1--2 of the source-norm proof give a strictly positive
three-label transfer tensored with the full six-mode canonical Fock
space. Its absolute and signed history partitions have the exact ratio
\[
 \frac{6^N+2\,3^N}{2^N+2\,5^N}
 \ge\frac13\left(\frac65\right)^N.
\]
All canonical fermion anticommutation relations remain valid. This
refutes a general inference from transfer positivity and canonical
field bounds; it is explicitly not a Wilson realization.

For the actual Wilson weight, the legitimate Cauchy--Schwarz
comparison requires an additional bound on the shared-gauge
two-replica partition ratio. Neither that comparison nor the toy
example proves a critical Wilson normalization estimate.

## 4. What is still needed for 45

The unchanged five-point route is:

| Gate | Points | Missing complete physical theorem |
|---|---:|---|
| B08 | 1 | A nonperturbative zero-soft-mass trajectory with the required mass/source/locality domain |
| C14 | 2 | The complete physically normalized retained source and composite estimate |
| C15 | 2 | Every output parameter, interaction, source weight and radius admitted to the next input |

The separate [ordered compact Ward-root result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md)
proves a positive-coupling root at each sufficiently large fixed
period. Its weak-coupling interval depends on that period; its stated
order of limits is not the simultaneous physical running trajectory.
The [gate audit](../stage45_interface_20261124/reviews/accepted40_and_dependency_audit.md)
and the full frozen acceptance remain authoritative.

## 5. Reproduce and review

From the repository root:

    python3 -I -B n1/research/stage45_mean_row_20261124/background/verify_thermal_row_exact.py
    python3 -I -B n1/research/stage45_mean_row_20261124/sources/verify_source_norm_obstructions.py --check
    python3 -I -B n1/milestones/manage.py check
    python3 -I -B coordination/manage.py check

The [verification manifest](verification_manifest.json) records the
executed commands and exact published file identities. The signed
[scope review](reviews/scope_review.md) distinguishes the finite
certificate, the analytic arguments and the unproved physical inputs.
It is an AI review, not external human refereeing or proof-kernel
verification.

The background-locality agent authored the canonical-row calculation
and certificate. The operator-extraction agent authored the source-norm
and thermal-normalization analysis. The scope-review agent separately
checked their mathematical scope and executed exact checks. The
coordinating agent checked the physical normalization, full residual
construction, source distinctions and publication integrity.
