# Finite lattice readings at each scale for the stress translation test

[Theorem](StressSamples/Result.lean) · [Lattice data](StressSamples/Lattice.lean) · [Sharp obstructions](StressSamples/Sharp.lean) · [Replay](REPLAY.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra on this conditional U13 result on 30 December 2026. It extends the [local word test](../lean_stress_local_words_20261230/README.md) to finite correlations along joint paths through the two limits. Import `StressSamples.Result` and open `StressSamples`.

## Main result

Keep the [original programme](../lattice_gap_statement_20261229/LatticeGap/Nodes.lean), its `Tie` and `FieldOperators`. For each selection $s$ fix the parent sampling table $S$, representatives $r$ of the physical labels, a numbering $e$ of the requested word pairs with centers and a numbering $j$ of the stress rows. Both numberings are injections into the natural numbers. These choices precede all error and path quantifiers. The theorem `programme_test` supplies such choices simultaneously for all selections.

Write $m$ for the measurement step, $i$ for the period index and $N$ for the cutoff index. At step $m$ query the **same** pair $(i_m,N_m)$ for all entries $t$ with $e(t)\le m$. There are at most $m+1$ such entries. Each is an actual `corr` of the selected subfamily with the original order of labels, tests and vacuum divisor. [Set the rest of the array to zero](StressSamples/Finite.lean). A report consists of a perturbed array and schedules, with the accuracy requirement below.

A floor is a pair of integer functions $A(m),B(m,i)$. A path lies above it if
$$
 i_m\ge A(m), \qquad N_m\ge B(m,i_m) \quad\text{for every }m.
$$

[The following are equivalent](StressSamples/Result.lean).

1. $P$ satisfies `StressTranslates`.
2. For each selection whose theory satisfies `EnergyZero`, **for every floor** there is a path above it with both coordinates strictly increasing and **at least one** admissible report whose output tends to zero.
3. For each such selection **some floor** works for **every** path above it and **every** admissible report. Each output tends to zero. The path need not be monotone in this version.

For a single selection with `Fields`, `sharp_test` identifies the same two tests with `StressCharge`, without an energy hypothesis. The representative condition is precisely $\,\mathrm{read}(r(\ell))=\ell$. Under compact word averages and almost sure field hypotheses, `robust_ae` transfers the test to almost sure stress charge in the original decomposition.

## Raw precision and unknown bad positions

At a positive word length $k$, the original product bump at a center $x$ has outer radius $h_m=1/(4(m+1))$ in each four-dimensional slot. Its [exact integrated weight](StressSamples/Scale.lean) is
$$
 M_{k,m}=\gamma^k h_m^{4k}, \qquad
 \gamma=2^{-4}\int_{\mathbb R^4}b_{1,2}(y)\,dy>0.
$$
Here $b_{1,2}$ is the smooth radial bump with inner and outer radii $1,2$. This factor only removes the shrinking test volume. No change is made to the vacuum normalization. The normalized integrals of a tube kernel [converge to its value](StressSamples/Average.lean) at the Euclidean center.

Fix one place, with raw finite array $b_m$ and reported array $a_m$. A [schedule](StressSamples/Blocks.lean) chooses a nonempty finite list of measurement indices for each block $n$. Repetitions count as positions. For every $\delta>0$ and every $M$, all sufficiently late blocks must have a strict majority of positions whose indices $m$ satisfy
$$
 m\ge M,\qquad |a_m-b_m|\le\delta h_m^{4k}.
$$
The good positions can depend on the place, block, $M$ and $\delta$. They need never be disclosed. For the singleton schedule this is exactly $o(h_m^{4k})$ error. For the list $n,n+1,\ldots,3n$ a sufficient condition uses $n+1$ good positions in each late block at each precision. See [the schedules](StressSamples/Tolerance.lean). Empty words have value one and do not require a reliability assumption.

Divide each reported value by its own $M_{k,m}$. Choose a [strict majority of minimum diameter](StressSamples/Majority.lean) and return any one of its values. If a strict majority lies within $\epsilon$ of the target, the selected majority has diameter at most $2\epsilon$ and intersects the good majority. Its output lies within $3\epsilon$ of the target. This proof allows arbitrary values at the other positions.

## Why the ordered limits suffice

For every fixed step and place, first let the cutoff tend to infinity at fixed period. Then let the period tend to infinity. The original selected limits and [a finite intersection at each step](StressSamples/Envelope.lean) give one floor such that all paths above it have raw error less than $h_m^{4k+1}$ on the entire finite list at step $m$. The cutoff floor can depend on the chosen period. This argument has no need for a rate uniform in the period or the word length. Each fixed place is present from a finite step onwards.

The extra factor $h_m$ lets the path error be absorbed in the majority condition by [splitting the tolerance in half](StressSamples/Perturb.lean). The trimmed blocks therefore recover the kernel values at the countable dense centers for each occurrence of each word. The [identity theorem](StressSamples/Identify.lean) identifies the unique restriction to the tube. The reconstruction uses classical choice on whole arrays. [The signed packet sum](StressSamples/Ordered.lean) retains the original complex coefficients and adjoint order before taking the norm. Its serialized output agrees at **every** index with the parent output, because each reconstructed entry uses the full sequence. This proves the third condition from the first.

For the reverse direction, the successful path in the second condition can be required to dominate the accuracy floor. Its single admissible report then has the same output as the exact limit. The parent test gives the stress identity. Finally any two floors admit a common strictly increasing path, and the raw menu itself with singleton schedules is admissible, so the third condition implies the second.

## Limits of the conclusion

* For positive $k$, the raw values of all constant kernels tend to zero. Even strictly positive constants 1 and 2 can have the same plausible data with a uniform error allowance $M_{k,m}$. Allowing just one correct position per pair $(2n,2n+1)$ also makes the alternating array consistent with both constants. See [order_barrier and half_barrier](StressSamples/Sharp.lean).
* A [fixed countable list of paths](StressSamples/NoList.lean) with strictly increasing period indices cannot replace the path quantifier on the basis of iterated convergence alone. At period index $i$ set a cutoff cap equal to the maximum of $N_j(m)$ over $j,m\le i$. Use constant 1 through that cap and 2 above it. Every listed path eventually reads 1 at all lengths, while the ordered limit gives 2. These obstructions concern abstract kernel data. They do not assert realizability by interacting lattice fields.

The count per step applies to acquiring correlations. It gives no finite stopping rule, continuation modulus or computable floor. The limiting zero estimate, the actual field and label identification, the Euclidean tie and other physical Ward inputs remain separate. No score changes are proposed.
