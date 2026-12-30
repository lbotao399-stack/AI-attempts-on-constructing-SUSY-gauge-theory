# Local diagonal tests for continuum stress normalization

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Gap theorems](H1Sampling/Gap.lean) · [Verification](REPLAY.md) · [Original current interface](../mass_gap_h1_native_point_transfer_20261228/ContinuumCurrentGap.lean)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the proofs and Lean verification on 30 December 2026. This H1 supplement uses the adjoint overlap program's continuum notation at [153494e14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/153494e14427f21ab7653e78b3577474f62b329a). It concerns the normalization input of the conditional argument. It makes no change to the construction ledger, the choice of regulator or any score.

## What can be measured

Keep the continuum sector, point chart, parity and point-label coverage of the [original theorem](../mass_gap_h1_native_point_transfer_20261228/ContinuumCurrentGap.lean). Take a dense sequence $z_i$ in real four-dimensional spacetime. At $z_i$ use a nonnegative unit-integral smooth bump $g_{i,n}$ of outer radius $2^{-n}$ and inner radius $2^{-n-1}$. Use the original fixed time profile and the spatial stress wall at **integer radius $n$**. Define

$$
D_{j,n}=T^{j0}(\mathrm{fixedProfile}(n))-P^j,\qquad
A_{p,k,i,n}=\phi_{C.\mathrm{label}(p,b_k)}(g_{i,n}).
$$

Here $b_k$ ranges over the tensor basis and $p$ over the two grades. The stress, including both raised indices, uses `C.stressTwo` and the momentum uses `Z.fields.raisedP`. The [native formula](H1Sampling/Current.lean) identifies the stress term with `stressForm` for $n\ge1$. This keeps the vacuum, field normalization, time profile and generator signs fixed.

Use all ordered finite products of the $A$'s on the original vacuum, including the empty product. A letter in either spectator word has its **own** center and resolution, fixed while $n$ varies. Given two resulting vectors $u,v$, take just the complex diagonal reading

$$
d_n=\langle w,\, i[D_{j,n}, A_{p,k,i,n}]w\rangle,\qquad w=u+(1+i)v .
$$

The first slot is conjugate linear. Keep both orders of each pair and the repetitions $u=v$. No division by the norm of $w$ is used.

[`current_samples_iff`](H1Sampling/Current.lean) proves that the original [weak normalization](../mass_gap_h1_native_point_transfer_20261228/WeakNormalization.lean) is equivalent to this requirement for every choice of $p,k,j,i$ and spectator pair

$$
\forall\epsilon>0\quad\forall N\in\mathbb N\quad
\exists n\ge N\quad |d_n|<\epsilon .
$$

The displayed Lean specialization uses the standard dense sequence. [`sampled_iff`](H1Sampling/Normalization.lean) allows any dense sequence and any single coefficient $c$ with $c^2\ne\bar c^2$ in place of $1+i$. This first theorem places no countability restriction on the multiplicities in the spin chart.

## From one reading to all the compact tests

1. **Move the wall before taking the limit.** Fix a compact test supported in a cone of size $s$ and choose a wall $t>s$ with $t\ge1$. For a center strictly inside the wall, sufficiently narrow samples lie in a smaller cone. [Locality and conservation](H1Sampling/WallRead.lean) freeze the commutator at $t$ for all sufficiently large $n$. This step uses no charge normalization.
2. **Recover the continuous density.** On the common smooth domain, move the fixed error to the first slot with its formal adjoint. The reading is the integral against $i$ times the difference of two continuous point matrix elements. [The unit bumps](H1Sampling/Densities.lean) recover its value at the center. Thus [cofinal smallness](H1Sampling/Recovery.lean) forces zero on the dense set in the open cone. Continuity and the support of the original test give the exact fixed-wall result.
3. **Polarize after recovery.** Each diagonal now refers to the same operator. Repetitions recover the diagonal on single words since $|1+c|^2>0$. After subtraction the two orders give the coefficient matrix with rows $(c,\bar c)$ and $(\bar c,c)$. Its determinant is $4i$ at $1+i$. [The inversion](H1Sampling/OnePhase.lean) requires no self-adjointness and makes no simultaneous choice of the witnessing radii.
4. **Test the whole domain.** The [letter lemma](H1Sampling/Letters.lean) extends a vanishing matrix element first to every compact test, then to every measured label by the tensor basis and the two original grade components. Move the first operation of an arbitrary vacuum word across the inner product and iterate. [Cyclicity and the common adjoint](H1Sampling/WordSeparation.lean) now detect the full operator. This argument establishes separation on smooth vectors. It does not assume a graph core theorem for the sampled words.

## One scalar sequence of finite sums

If the spin copy set is countable, [`index_numbering`](H1Sampling/Schedule.lean) gives an injection $e$ of the complete reading indices $q$ into the natural numbers. Use **any** such injection, with $i(q)$ the center index of the tested insertion. Put

$$
B_n=\{q:e(q)<n,\ 2(\|z_{i(q)}\|+1)<n\},\qquad
b_n=\sum_{q\in B_n}|d_n(q)|.
$$

Each sum has at most $n$ terms. The explicit clearance rule uses $\|x_0\|+\|\mathbf x\|\le 2\|x\|$ and the support bound. Each fixed index eventually stays in the batch. [The dichotomy](H1Sampling/Batch.lean) is exact.

* Under normalization every cleared term is zero, so $b_n=0$ at **every** stage.
* If normalization fails, one fixed index and one $\epsilon>0$ give $|d_n(q)|\ge\epsilon$ at every sufficiently late stage. Consequently $b_n\ge\epsilon$ eventually.

Thus $\liminf b_n=0$ suffices. A fixed finite prefix alone gives no such assertion. The enumeration describes a mathematical test family. Actual numerical access to the continuum readings is an additional matter.

## Conditional conclusion

[`gap_from_local_samples` and `gap_from_finite_batches`](H1Sampling/Gap.lean) replace only the charge input in `gap_from_continuum_currents`. Both return a positive threshold, the vacuum and supersymmetry identities, the rank-one spectral cut and the joint mass lower bound off the vacuum. They retain the original tensor and Ward laws, real tests, point coverage, nonzero coupling, separated tests, exterior turns and test spaces, window coverage, Euclidean identities, Wilson identity, collision bounds and surface remainders.

No microscopic limit, new nonzero condensate or unconditional U1 gap follows from enumerating the probes. In particular one still needs their values in the same physical representation with the same registered stress tensor. The proof involves neither a sea-mass extrapolation nor a boundary-condition change.
