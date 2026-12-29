# A fine-source Hessian formula for the absolute mixed Ward flux

**Finite recovery.** On the original four-antiperiodic A trajectory,
take the two marked microscopic currents with opposite input
chiralities. Use the raw untransported fine gluino as the ordinary
source, at blocking depth zero and zero tilt. In the full normalized
classical Hessian write $V$ for the ordered two-mark coefficient
at zero classical field. For each site-color $i$ let $p_i,q_i$
be the two ordered input spin slots of the first current and put
$s=(C^{-1})_{p_iq_i}$. On separated profiles
$$
 \omega(O_1O_2)=s\sum_i V_{p_iq_i}
               =s\sum_{i,j}V_{p_iq_j}.
$$
The last form is one bilinear evaluation along two unnormalized
directions. [The proof](PROOF.md) derives the signs, the general
inverse-Jacobian contraction and the simplification using local gauge
rotations and microscopic inversion. Every kernel stratum and the
original integrated vacuum divisor are retained.

**Absolute flux.** For the registered overlapping pair the trace
includes the bilinear subtraction. The prescribed numerical term
must be restored in field order. A plateau weight missing the
spectator removes the local bilinear term directly. Thus the
finite trace gives the actual plateau sum even from an initially
overlapping pair. At fixed volume this read uses the box currents
of the vacuum energy argument with the exact finite change of basis. Only their
iterated limit is identified with the physical current of Pair.
The collar identity equates the two flux numbers.
Their common value is zero on the original selected sequence using
the independent P/A energy estimate. Equation (6) relates the
fixed-period cutoff limit of the trace to the derivative of that
partition ratio without dividing by the ratio.

**Sharp loss in the limit.** The two projected reflected pairs
in §§5–7 have distinct nonzero limiting expectations on the same
physical trajectory. At every sufficiently large selected fixed
period their full two-mark Hessian coefficients have distance
$\asymp_d a_N$ in counting Frobenius norm and
$\asymp_d a_N^3$ in operator norm. The trace uses a smaller
block with entries of order at most $a_N^4$.
The lower bound uses an additional neutral physical bilinear to
test the rate. It never becomes a transformed coordinate. These are
examples of instability of recovery from limiting normalized data.
Both use the same selected vacuum with zero absolute Ward flux.
Section 8 treats a fixed roster of positive physical noisy widths.

## Scope and sources

This is a conditional calculation for U05. It does not construct
U03/U04, select a vacuum at a prescribed coupling, identify individual
uncorrected collision limits or establish the general retained-history
Ward or Wightman construction. The fine-field result is confined to
ordinary degree two. The fixed noisy roster in §8 has fixed dimension.

[SOURCES.tsv](SOURCES.tsv) gives the public sources at commit
**efbafbcb5022c49b38caa9f1a00ebfb419678dd5**. The labels are used
throughout the proof. The energy selection, the underlying
short-distance comparison and the Gram example are upstream inputs.
For the sharp powers §6 uses Running, including its signed-placement
hypothesis. A separate estimate using Amplitudes still gives norm
decay with an arbitrarily small loss in the exponents.

## Lean replay

The [replay record](../REPLAY.md) specifies the clean build. The formal steps are listed below.
1. [Sprint40ChiralTrace](../XuGap/Sprint40ChiralTrace.lean) — local cancellation and weighted sum
2. [Sprint40AxialMinor](../XuGap/Sprint40AxialMinor.lean) — exterior signs, axial selection and division
3. [Sprint40WardHessian](../XuGap/Sprint40WardHessian.lean) — full inverse-Jacobian response
4. [Sprint40Plateau](../XuGap/Sprint40Plateau.lean) — off-spectator weights, ratio identity and ordered limits
5. [Sprint40TranslationDensity](../XuGap/Sprint40TranslationDensity.lean) — translated slices, partition and sparse loss
6. [Sprint40HessianMass](../XuGap/Sprint40HessianMass.lean) — counting norm and obstruction to uniform stability
7. [Sprint40Collective](../XuGap/Sprint40Collective.lean) — a single full-space bilinear evaluation and its cost
8. [Sprint40FullResponse](../XuGap/Sprint40FullResponse.lean) — crossed contacts, cubic estimate, permutation and full Frobenius bound
9. [Sprint40AxialWitness](../XuGap/Sprint40AxialWitness.lean) — the reverse norm bound and obstruction on two inputs

The physical source identification, smooth profile estimates, lower
witness and continuum interpretation are mathematical arguments in
PROOF.md. The Lean files prove the algebraic and limit steps from their
displayed inputs. In particular the axial law of the integrated minors,
the existence of the inverse and the upstream selected energy estimate
are inputs to the packet.
