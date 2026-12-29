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
the threshold cannot eliminate the upper atom by norm information alone. The argument also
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

## The closed threshold in a Lorentz sector

This extension to [#1651](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1651)
uses **abb2ada654d849314c5832525421a34c9da5738a**. Earlier reviews apply to their stated versions.

At $e>0$ add separability of the acting group. The original H1 terminal
already assumes second countability. Then the three conditions above are
also equivalent to $P_e=P$, and to convergence of every word's rescaled
reading to zero. Neither Hilbert space separability nor a continuous or
measurable selection of boost lifts is needed.

Write $D=B-P$. For $m=2(n+1)$ let
$R_n(v)=\exp(em)|\langle v,B^m v\rangle-\langle v,Pv\rangle|$.
The following steps separate the spectral limit from the group argument.

| Step | Proof and scope |
|---|---|
| [EdgeSymbol](EdgeSymbol.lean) and [Endpoint](Endpoint.lean) | The powers of $1_{p^0\ge e}\exp(e-p^0)$ have a common bound of one on the whole symbol space and converge pointwise to $1_{p^0=e}$. Under the invariant mass bound, the two operators are $\exp(e)D$ and $P_e-P$. Use the strong calculus on each vector. |
| [EdgeReading](EdgeReading.lean) and [WordEdge](WordEdge.lean) | Under this bound, $\lim_n R_n(v)=\inf_n R_n(v)=\|(P_e-P)v\|^2$. Even without assuming the bound, $P_e=P$ iff for each word and each $\epsilon>0$ some $n$ has $R_n(v)<\epsilon$. The band inverse gives the lower estimate at **every** $n$. |
| [BoostFibres](BoostFibres.lean) | Fix a unit direction and put $a=p^0-\langle\mathbf p,n\rangle$, $b=p^0+\langle\mathbf p,n\rangle$. Three different positive boost parameters cannot all solve $au^2-2eu+b=0$ at one momentum. The three pulled back projections have zero product. For contractions $P_i$ with this property and $P_i x_i=x_i$, telescoping gives $\|x_1\|\le d(x_1,x_2)+d(x_2,x_3)$. |
| [OrbitTriple](OrbitTriple.lean) and [NoEnergyAtom](NoEnergyAtom.lean) | A nonzero vector $v$ at energy $e$ would give such fixed vectors of norm $\|v\|$ by inverse boosts. Cover the orbit by countably many balls of radius $\|v\|/4$ using strong continuity and separability of the acting group. Three distinct parameters in one ball contradict the inequality. Hence **no_positive_energy** holds even without a gap hypothesis. |
| [ClosedThreshold](ClosedThreshold.lean) | The vanishing projection removes the endpoint term. Under the bound, $(\exp(e)D)^n v\to0$ for every vector. This is a strong limit. It gives no decay in operator norm at the critical exponent. |
| [OptimalMass](OptimalMass.lean) | If $0<r=\|D\|<1$, **optimal_mass** identifies $-\log r$ as the greatest admissible positive invariant mass bound and proves both the closed cut and the strong limit there. If $D=0$, **admissible_rates** gives every positive exponent. |

The absence of a fixed **energy** atom is compatible with a sharp invariant
mass shell. The three-boost argument by itself supplies no absolute continuity,
measured value of $r$ or strict contraction for a particular physical model.

## Absolute continuity and real-time clustering

This further step uses **c71cc37834fbd5d21cac8547e1f9204c8b18dc3b**. The
[AI review of #1660](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1660#issuecomment-8195793972)
by Claude Opus 5.6 pointed out why separability matters. Give the Lorentz
group the discrete topology and take its permutation action on the Hilbert
space of square summable functions on the positive mass hyperboloid with
**counting** measure. Adjoin an invariant vacuum. Use diagonal spectral
multipliers on the hyperboloid and evaluation at zero on the vacuum.
Every orbit map is continuous for the discrete group. A unit point mass
at rest is an energy eigenvector at $m>0$, even though the invariant mass
bound $m$ holds. This example tests the separability assumption of the
Lorentz argument. It does not satisfy the H1 group hypotheses.

Keep the separable acting group. For **every** vector $v$, push its scalar
spectral measure to the energy axis and restrict it to $\mathbb R\setminus\{0\}$. Then **energy_ac** proves absolute continuity with respect to
Lebesgue measure. Therefore

$$
 \langle v,U(t,0)w\rangle \longrightarrow \langle v,Pw\rangle
 \qquad (|t|\to\infty).
$$

This uses neither a gap nor uniqueness of the ground state. In a continuum
sector, $P$ has rank one and the limit is exactly the product of vacuum
readings. This applies to arbitrary fixed vectors including compact field
words. It says nothing about decay rates, uniformity on the unit ball, or
absolute continuity of invariant **mass**.

| Step | Lean argument |
|---|---|
| [NullRapidity](NullRapidity.lean) | The positive parameters that carry $(ua+b/u)/2$ into any null set missing zero form a null set. Use differentiable inverse branches off the turning value, a linear image at that value and a reciprocal map if $a=0$. This covers both null rays, including the constant-zero case. |
| [NullFubini](NullFubini.lean) | For countably many finite measures, the same positive parameter works by Fubini and countable intersection. Apply this to the images of a single vector by a countable dense sequence in the group. |
| [OrbitNull](OrbitNull.lean) and [EnergyDensity](EnergyDensity.lean) | Only after selecting the parameter choose a boost lift. The pulled back event kills a dense subset of the orbit, hence the whole orbit by strong continuity. Apply this to the inverse lift of the initial vector and use covariance. No measurable choice of lifts or common exceptional set for all vectors is required. |
| [TimeMarginal](TimeMarginal.lean) and [PhaseDecay](PhaseDecay.lean) | On joint support, zero energy forces zero momentum. Subtracting $P$ leaves exactly the off-zero integral. Apply Radon–Nikodym and Riemann–Lebesgue at frequency $-t/(2\pi)$ in the supplied translation convention. |
| [TimePolarization](TimePolarization.lean) and [TimeClustering](TimeClustering.lean) | Complex polarization recovers mixed entries with no self-adjointness assumption on the oscillatory difference. **word_cluster** uses the same vacuum normalization and the same words as the Euclidean test. |
| [StrongBoundary](StrongBoundary.lean) | Unitarity and ground invariance give $\|U(x)w-Pw\|=\|w-Pw\|$ at every translation. Thus convergence in norm to the displayed projection occurs exactly for ground vectors. |

## Leaving compact sets in spacetime

This extension uses **eec0a08a37de6edfbca0d5e28da539c31ce22388**.
The [scope review of #1667](ROOT_PR1667_SCOPE.md) applies to the
previous time-axis result only.

For a complete Hilbert space, the same separable acting group and every
fixed pair of vectors, [spacetime_mixing](Spacetime.lean) gives

$
 \langle v,U(x)w\rangle \longrightarrow \langle v,Pw\rangle
 \quad\text{as }x\text{ leaves every compact subset of }\mathbb R^4.
$

The direction can vary arbitrarily, even close to the light cone.
**spacetime_words** subtracts the vacuum product in a continuum sector.
**strong_path_iff** characterizes norm convergence to $Pw$ on any
nontrivial path filter. It holds precisely when $Pw=w$.

1. [LineAxis](LineAxis.lean) chooses a unit spatial direction $n$ such
   that both $q^0\pm\mathbf q\cdot n$ are nonzero for a given $q\ne0$.
   Use a perpendicular axis when $q^0\ne0$ and a parallel one otherwise.
   Along a boost the line frequency $q^0p^0+\mathbf q\cdot\mathbf p$
   has the form $(ua+b/u)/2+c$. The preimage of a null set is null
   unless $a=b=0$, when the boosted energy vanishes.
   [LineDensity](LineDensity.lean) restricts to nonzero energy **before**
   taking the marginal. The resulting measure is absolutely continuous
   even at frequency zero. [LineClustering](LineClustering.lean) then
   applies the Fourier argument to each nonzero line.
2. For one fixed pair the boosted coefficients are uniformly approximated
   in $x$ by a countable set of orbit coefficients. At fixed $x$ they
   depend continuously on rapidity. [UniformParameter](UniformParameter.lean)
   uses Baire on the countable cover by closed uniform error sets. An
   interval in one such set translates to a neighborhood of the identity
   by the boost product law. Thus [BoostEntries](BoostEntries.lean) gets
   control uniform in $x$ without choosing continuous lifts.
3. If $x_i=r_i d_i$, $r_i\to+\infty$ and $d_i\to q\ne0$, the boost with
   factor $1+s/r_i$ has displacement tending to
   $sD$, where $D=(-\mathbf q\cdot n,-q^0 n)$ can be chosen nonzero.
   [BoostShift](BoostShift.lean) shows that the matrix entry with right
   vector $U(sD)w-w$ tends to zero. The space of such vanishing right
   vectors is closed by unitarity. Every vector in its orthogonal
   complement pairs equally with $w$ and $Pw$ by fixed-line mixing.
   Taking the double orthogonal complement gives the desired limit in
   [Trajectory](Trajectory.lean).
4. [Directions](Directions.lean) restricts a hypothetical failing filter
   to a cluster direction on the compact unit sphere. Step 3 contradicts
   failure on that finer filter. No rate or uniformity over all unit
   vectors follows.

## What one probe can determine

Fix the resolution. Choose a vector $v$ for which $(P_q-P)v\ne0$ whenever
$P_q\ne P$, simultaneously for rational $q$. Such vectors form a dense
$G_\delta$ by [GenericProbe](GenericProbe.lean), including when the
Hilbert space is nonseparable. This is an existence assertion. It gives
no guarantee about a preselected local word.

For $d>0$, one bound on this vector's even readings, with some finite
prefactor and at arbitrarily late good times, is equivalent to the full
word criterion and the invariant-mass bound at $d$. Indeed, if
$\|D\|>\exp(-d)$, choose a rational cut strictly between
$-\log\|D\|$ and $d$. The bound kills the vector component in that band.
The choice of probe forces the whole band to vanish, contradicting
the step norm. See [SingleBound](SingleBound.lean) and
[ProbeRate](ProbeRate.lean).

Assume now $\|D\|>0$. Write $a_n=\|D^{n+1}v\|^2$ for the absolute
ground-subtracted reading at time $2(n+1)$. Define

$$
r_n=a_{n+1}/a_n,\qquad m_n=-\tfrac12\log r_n.
$$

All denominators are positive. Symmetry and Cauchy–Schwarz give
log-convexity. The consecutive norm ratios are bounded by $\|D\|$,
and a smaller common upper bound would, by multiplication of the
ratios and the single-probe criterion, lower the operator norm.
Thus $r_n$ increases weakly to $\|D\|^2$ and $m_n$ decreases weakly to
$-\log\|D\|$. These limits require no prior gap.
[EffectiveMass](EffectiveMass.lean) gives a gap exactly when some
fixed positive lower bound on $m_n$ holds at arbitrarily late times.

Under the original continuum hypotheses the nonzero case has a largest
admissible mass $e=-\log\|D\|>0$. Every finite $m_n$ is **strictly
above** $e$. Otherwise the scaled readings $\exp(2(n+1)e)a_n$ would
be nondecreasing from that time on and positive. They converge to zero
by the closed-threshold result. See [StrictFinite](StrictFinite.lean)
and [ProbeOutput](ProbeOutput.lean). The entry
[probe_from_continuum](ContinuumProbe.lean) keeps the other case
$D=0$ separate. In that case all positive rates are admissible
and there is no logarithmic estimator.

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
The 53 proof modules query 130 theorems and 17 definitions.
[Inspect.lean](Inspect.lean) is a separate read-only client. It checks the
declaration owners and kinds, recursively collects axioms, checks the upstream terminal
is used by all three chart implications, and compares their leading binders, including implicit and instance
arguments, by binder information and domain expressions. It counts 20
explicit inputs.

The remote CPU run used Lean 4.19.0, mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**, and the commands
**lean -j1 --trust=0 -o MODULE.olean MODULE.lean** in dependency order
with the checked upstream objects on LEAN_PATH. The client used the same flags.
All 147 reports had exactly the standard axioms **propext**,
**Classical.choice**, **Quot.sound**. The client recorded **TELESCOPE identical 20**
three times. It visited 61,248 names for **gap_and_euclidean_decay** and
61,270 for **word_readout_from_continuum**, including library
and generated declarations. The **optimal_mass** query visited 31,846 names.
The **energy_ac** and **word_cluster** queries visited 37,594 and
39,365 names respectively. The inspector requires the latter to use
the orbit and null-set steps, polarization and Riemann–Lebesgue.
The **spacetime_words** query visited 39,773 names and requires the
line marginal, uniform boost estimate, drift, closed subspace and compactness steps.
The **probe_from_continuum** query visited 61,360 names and requires
the original theorem, recovery of the step norm, strict finite-time
comparison and exclusion of positive energy atoms.
[SHA256SUMS](SHA256SUMS) binds the exact sources.
This is a kernel check and author-side scope audit. No grading or independent
physical sign-off is claimed.
