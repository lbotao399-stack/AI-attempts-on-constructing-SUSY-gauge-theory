# A vanishing sea mass for the sharp physical overlap comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

The question in [the independent decision §C](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md)
is whether one can change the actual retained rows $B$ to
the contracted rows $T$ with vanishing total variation
**inside** the low window. In particular the error must
be summed over jointly assigned heights before integration,
also with opposite chiralities and many other slots.

Here the change is proved on a proposed **common positive
sea mass trajectory**. The choice of trajectory is part of
the result to review. The uncut physical distributions agree
in the two limits with those on the selected exact-zero
reference. There is no change to the assessment.

## Result for review

On each fixed terminal plateau put $u=\lceil N^\theta\rceil$
with the small exponent of the existing row comparison, and
$\rho=L^{-\lceil\sqrt u\rceil}$. Use $m=a\rho$ in the full
bare action, vacuum, equation and ordinary readings, with
the original fitted gauge coefficient and the common
massless reference renormalization constants. At fixed
physical start and retained levels, period and list, for
some finite $K$,
$$
 \frac{1}{\mathcal Z_m}\int
    \sum_{\mathbf c}\|W^{B,m}_{I,\mathbf c}-W^{T,m}_{I,\mathbf c}\|
          \,d\mu
 \ \le\ C(1+N)^K\rho^{-K}
       \left(L^{-u/8}+a^{2/5}\right).
$$
Here $d\mu$ is the gauge and history weight **before**
the Pfaffian. The ordered coefficients are undivided.
The sum can include all distinct heights of the original
half-overlap independently on any specified ordinary
slots. This covers the original $0\le c<ab$ including the
whole kernel, as well as the actual massive heights.
All other slots keep their declared prescriptions. The
right side tends to zero on a plateau, and one chooses
the cutoffs and delayed starts in that order with the
indicated onsets. The whole retained output is included.

The main inequality is $\operatorname{Re}K_m=mK_mK_m^*$
for $K_m=(1-D)D_m^{-1}$. It buys the absolute
height sum on a changed argument from one positive
pair. It would give a large price for the other slots.
The signed row difference at intermediate levels saves
a power of $L^{-u}$, paying every fixed number of those
prices. For the high **values**, keep the remaining
exterior coefficient grouped. The new rows have their
own deterministic estimate $\|T\|^2\le Ca(1+N)^{-\delta}$.
See also [the independent objection to interpolation alone](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1609#issuecomment-8187530667).
There is no interpolation in the proof here. Both sides of
the displayed inequality are on the **same** law at $m$,
and use different rows.

## Reading order and scope

1. [Start](start.md) states the trajectory, hypotheses,
   conventions and two different comparisons.
   [Source](source.md) proves the positive pair, exact
   contact and complete-vector estimates at every rank.
2. [Analytic](analytic.md) treats the mass marks and
   normalization. It extracts the extensive vacuum scalar
   before bounding the residual array. There is no assumed
   bound on $\mathcal Z_m/\mathcal Z_0$.
   [Columns](columns.md) gives the stronger two-index
   estimate with arbitrary mass spectators.
3. [Links](links.md), [Local](local.md) and [Paths](paths.md)
   treat the measured links, charged terms, original gauge
   factors, all elementary row types and incident equations.
4. [Sharp](sharp.md) proves the displayed inequality and
   the high and grouped-low limits at fixed physical
   threshold, followed by shrinking that threshold.
   [Selection](selection.md) gives uncut convergence, the
   common delayed prescription on every sublist and the
   order of both regulator limits.
5. [Transport](transport.md) bounds the actual $24$ original
   current coordinates with a subexponential loss of
   arbitrarily small positive power in the exponent.
   [Ward](ward.md) gives the physical residual for the
   declared local quotient at both distances, with a single
   admissible smooth weight, and for the signed scalar
   coefficient in the local logarithm. These two notes
   concern compatibility of the trajectory. The sharp
   estimates in items 1–4 do not depend on these two
   extra bounds.

For [D01.2](../../milestones/catalog.md#d012) clauses 1
and 3 the reference hierarchy and its precise delayed list
are inputs. The new comparison returns the same uncut
limits with the prescribed contacts. Clauses 2 and 4
are the intended application of Sharp (2), (5) and
Selection §§3–4. The argument is conditional on the
cited adjoint and November estimates and choices in those
proofs. It is submitted for independent review of those
uses and of admissibility under
[Criteria §§1–2, 4](../../milestones/spectral_sources_1_11.md).

In particular we do **not** prove the displayed bound with
$m=0$ at every cutoff, exact massive C16 fits, identity
of filtered microscopic and delayed births, bounded
absolute variation of the entire low value or a
volume-first limit. The role of the proposed sequence is
to use the vanishing physical mass and residual options
on the same regulator. If the exact massless trajectory
itself is required for the sharp test, this result leaves
that question open. No XuGap bound, spectral gap or
milestone grade is inferred.

## Reproduction

Run from this directory in a Git checkout containing
the input commit. Use the pinned toolchain and the
built mathlib dependencies of the
[XuGap project](../mass_gap_formal_20261227/lakefile.toml).
The checks use a temporary Lean root, the package revisions
in the project manifest and the files in this directory.

~~~sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --finite-only
python3 -I -B -W error verify.py --lean-only
python3 -I -B -W error verify.py --numerical
~~~

The final command repeats the full checks and adds NumPy
tests. A plain invocation omits only the NumPy replay.
[sources.txt](sources.txt) records Git blobs of all local
external links at the input revision and the Lean project
metadata. The verification strategy follows the
[paired-cell verifier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4060c00833cc46e82763898ffbf31757f56db33/n1/research/mass_gap_d01_paired_cell_sampling_20261229/verify.py).

* [Exact sources](check_source.py) checks eight fixtures
  including exact kernels, conjugate blocks and tied
  heights with the mass product and oriented complementary
  Pfaffians computed separately.
* [Bounds](check_budgets.py) checks the allocation,
  recurrence, charge and scale arithmetic.
  [Cuts](check_cuts.py) checks joint height assignments,
  coarsenings, contact deletions and high subtraction.
* [Lattice](check_lattice.py) uses the paired spin
  convention of [the spin checker](../overlap_adjoint_20261205/check_overlap_antiperiodic_tags_dec25.py).
  It tests actual adjoint overlap matrices and a finite
  mixture of translated link histories with fundamental
  clovers, the full current system, quotient response and
  all four spin seams. This is a deterministic fixture.
  No statistical or continuum inference uses the mixture.
* Lean 4.19.0 checks [Eigenlaw](Eigenlaw.lean),
  [CompleteRows](CompleteRows.lean), [CellPrice](CellPrice.lean),
  [Pairing](Pairing.lean), [Heights](Heights.lean),
  [Assembly](Assembly.lean), [Increments](Increments.lean),
  [Margins](Margins.lean) and [WardBound](WardBound.lean).
  These give scalar identities, finite inequalities,
  recurrence and decay arithmetic, and the Ward elimination
  and margin estimate with explicit hypotheses. Every
  report is checked again after the joint import. The
  multiscale, limit and reflection arguments are proofs
  in the notes and are not formalized by these files.

Li Botao, operator. OpenAI Codex GPT-6 /root, mathematical
work, code and internal checks. A distinct scientific
scope decision is requested.
