# A Euclidean one-step test for the conditional H1 gap

[Task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · Xu H1 · adjoint overlap.
Guo Shaoyang (human operator), OpenAI GPT-6.3 Astra (Codex, formalization and replay), 30 December 2026 Beijing.
Input **aed23f88c7f0416f28e05ae89ae2367fd273b93c**. The original
[continuum implication](../mass_gap_formal_20261227/XuGap/ContinuumGap.lean#L37)
is by the upstream authors. This supplement leaves its proof, evidence and score unchanged.

## Result

In the bounded spectral calculus write $P_r=1_{\{p^0\le r\}}$, $P=P_0$ and
$B=\exp(-\max(p^0,0))$. The latter is the existing
[unit Euclidean time step](../mass_gap_formal_20261227/XuGap/BufferSymbol.lean).
In [BufferGap.lean](BufferGap.lean), **gap_iff_buffer** proves

$$
(\exists e>0,\ P_e=P)\quad\Longleftrightarrow\quad\|B-P\|<1 .
$$

This statement allows any multiplicity at zero. The forward implication
uses $BP=P$. With $P_e=P$ the symbol of $B-BP_e$ is bounded by
$\exp(-e)$ at every momentum. For the converse use the bounded inverse
$U_e$ on the band, so that $(B-P)U_e=P_e-P$ and $\|U_e\|\le\exp(e)$
for $e\ge0$. If $\|B-P\|<\exp(-e)$, this idempotent has norm below one
and vanishes. Given strict contraction, choose a number strictly between
its norm and one and take its negative logarithm.

The strict reverse bound matters. On a two-level space with energies
$0$ and $e>0$, $\|B-P\|=\exp(-e)$ and $P_e=1\ne P$. Thus equality at
the threshold cannot eliminate the upper atom. The argument also
explains why convergence on each fixed vector would be insufficient.
On a diagonal sum with positive energies $1/j$ tending to zero,
$B^n$ converges strongly to the ground projection but $\|B-P\|=1$.

[SectorDecay.lean](SectorDecay.lean#L47) imports H1 and supplies
**gap_and_euclidean_decay**. It retains all its conclusions and the
same positive witness $e$. For every integer $k\ge1$ and all $v,w$,

$$
\|B^k-P\|\le\exp(-e)^k,\qquad
|\langle v,B^kw\rangle-\langle\Omega,w\rangle\langle v,\Omega\rangle|
 \le \|v\|\exp(-e)^k\|w\|.
$$

The left slot of the complex inner product is conjugate linear.
The vacuum rank comes from the sector hypotheses of H1. The estimate
holds on both parities and is uniform over unit vectors. It gives no
lower bound uniform over different vacuum sectors.

## From a single field word to the exact mass bound

The follow-up to [#1647](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1647)
uses **f7e87af2b1f3c0a4ed036445057a0b8e738c2aa0**. The earlier scope review
applies only to its named commit. Guo Shaoyang operated this follow-up
with OpenAI GPT-6.3 Astra (Codex) on 30 December 2026 Beijing.

Fix the original [continuum sector](../mass_gap_formal_20261227/XuGap/ContinuumSector.lean#L80),
write $\Omega$ for its unit vacuum and let $e>0$.
[ExactRate.lean](ExactRate.lean) and [ExactStep.lean](ExactStep.lean)
prove the equivalence of the following three statements at the **same** $e$.

1. For every individual [compact field word](../mass_gap_formal_20261227/XuGap/ContinuumDomain.lean#L92)
   applied to the vacuum, its vector $v$ has a finite constant $C_v$ such that
   at arbitrarily large positive even integers $m$,

   $
   \big|\langle v,B^m v\rangle-\langle\Omega,v\rangle
               \langle v,\Omega\rangle\big|\le C_v\exp(-em).
   $

2. $\|B-P\|\le\exp(-e)$.
3. Every nonzero joint spectral point satisfies
   $(p^0)^2-\|\mathbf p\|^2\ge e^2$.

The good times can depend on the word. This needs no correlation estimate
on sums of words, no off-diagonal readings and no bound on $C_v$ uniform
over words. The exponent **must** be common. For example, a diagonal
positive operator with excited energies $1/j$, $j\ge 1$, has exponential
decay with a vector-dependent exponent on the dense set of finitely
supported vectors. It has no positive gap. This example concerns the
general Hilbert-space test, without any assertion of relativistic covariance.

| Step | Lean declarations | Argument |
|---|---|---|
| [Band inversion](BandRead.lean) | **diagonal_square**, **band_read** | For $D=B-P$ the absolute diagonal subtraction at $m=2n$ is $\|D^n v\|^2$. The bounded inverse $U_d$ commutes with $D$ and $U_dD=P_d-P$ is idempotent. Hence $\|(P_d-P)v\|^2$ is at most $\exp(dm)$ times the reading. |
| [Vector tests](DenseDecay.lean) | **equal_on_readings**, **flat_of_denseRead**, **denseRead_of_flat**, **gap_iff_denseRead** | For $0\le d<e$ take arbitrarily large good times for that vector. The band component has norm zero. For a dense family use continuity. A flat closed cut supplies readings at every positive even time. |
| [Individual words](WordGap.lean) | **word_read**, **flat_of_wordDecay**, **word_iff_gap**, **mass_of_wordDecay** | The sector identifies $P$ with the vacuum projector. The kernel of the bounded difference contains all word vectors, hence their span. [Word density](../mass_gap_formal_20261227/XuGap/WardWords.lean#L39) extends the equality to $H$. Use the sector mass theorem at $0<d<e$. |
| [Threshold](ExactRate.lean) | **ae_jointSupport**, **flat_below_mass**, **word_iff_mass** | Pass to $d\uparrow e$ in scalar inequalities. Conversely a countable basis shows each vector measure is carried by the joint support. The square identity gives flat cuts for $d<e$, hence diagonal decay at the endpoint by continuity of the bounds. |
| [One step and H1](ExactStep.lean) | **word_iff_step**, **word_readout_from_continuum** | The non-strict norm estimate forces flat cuts strictly below $e$. The original H1 hypotheses give a threshold with a flat closed cut as well as all three consequences. |

The two predicates are **denseRead** and **wordDecay**. In the reverse
arguments there is no inference $P_e=P$ at a prescribed decay exponent.
The forward cone and the Lorentz orbit property used for the invariant
mass statement come from the same supplied joint spectrum and sector.
The readings are defined in its spectral calculus. Identifying them with
a family of regulated Euclidean observables and deriving a common rate
from the selected interacting functional are further physical tasks.

## Inputs still needed for a physical application

The [input table](INPUTS.md) tracks the original argument types.
Identifying one nontrivial physical sector, its fields and every input
for the same interacting four-axis antiperiodic adjoint-overlap limit
remains the [U1 problem](../mass_gap_formal_20261227/COMPLETION.md).
In particular the weighted spacelike remainder estimate in H1 concerns
specific subtracted insertions. The connected estimate above is a
consequence for Hilbert vectors and cannot supply that hypothesis.
No lattice, source, boundary condition, normalization or mass prescription is changed.

## Reading the original evidence

[GATES.tsv](GATES.tsv) records each of the 42 conditional criteria verbatim.
The review key selects a row in the original [registry](../mass_gap_formal_20261227/evidence.json).
**Cited** counts that criterion's named suppliers. **Imported** counts how
many belong to the terminal module's import closure. **Used** counts how many
occur in the checked terminal term, including type dependencies. A zero in
that column does not invalidate a criterion. Other proofs may supply the step.

From the original Lake directory, with the same compiled modules, run

~~~sh
lake env lean -j1 --trust=0 h1_scope.lean > /tmp/h1-scope.tsv
python3 -I -B ../lean_h1_euclidean_gap_20261230/correspondence.py /tmp/h1-scope.tsv > /tmp/h1-statements.tsv
~~~

The original 1,347-module suite has 5,062 public theorems. The terminal imports
1,243 modules with 4,666 public theorems and reaches 3,540 public theorems.
The saved scope query has 9,268 local constants in 1,008 defining modules.
The 80,512 directed local edges (52,114 assigned to types) agreed with a
separate traversal of the loaded declarations. Of 1,543 distinct criterion
citations, 1,078 occur in this dependency closure. The correspondence script
checks the source blobs and joins the query to the registry. It does not
authenticate a caller-provided scope file or replace Lean.

## Reproduction and checks

Use the [pinned H1 environment](../mass_gap_formal_20261227/README.md#5-reproduction).
In that Lake directory build the existing target **XuGap.ContinuumGap**
once. Run **lake env bash ../lean_h1_euclidean_gap_20261230/check.sh**.
The script writes new objects only into a temporary directory.
The seven proof modules query 23 theorems and two predicate definitions.
[Inspect.lean](Inspect.lean) is a separate read-only client. It checks the
declaration owners and kinds, recursively collects axioms, checks the upstream terminal
is used by both chart implications, and compares their leading binders, including implicit and instance
arguments, by binder information and domain expressions. It counts 20
explicit inputs.

The remote CPU run used Lean 4.19.0, mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**, and the commands
**lean -j1 --trust=0 -o MODULE.olean MODULE.lean** in dependency order
with the checked upstream objects on LEAN_PATH. The client used the same flags.
All 25 reports had exactly the standard axioms **propext**,
**Classical.choice**, **Quot.sound**. The client recorded **TELESCOPE identical 20**
twice. It visited 61,248 names for **gap_and_euclidean_decay** and
61,270 for **word_readout_from_continuum**, including library
and generated declarations. [SHA256SUMS](SHA256SUMS) binds the exact sources.
This is a kernel check and author-side scope audit. No grading or independent
physical sign-off is claimed.
