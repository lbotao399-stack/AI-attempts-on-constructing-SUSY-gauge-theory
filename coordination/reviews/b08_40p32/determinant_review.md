# Independent internal AI review: absolute original Wilson Ward determinant anchor

**Verdict: accepted at its stated finite-regulator, theta-zero scope.** I found no unresolved defect in the analytic derivation of equations (3)–(7) of `scope/absolute_original_determinant_anchor.md`. The result gives an explicit positive leading coefficient for the original unnormalized mass polynomial at every admitted coupling, followed by an absolute normalized lower bound on a determinant-selected real subinterval. It does not prove nondegeneracy at an actual tuned mass, locate a Ward root, complete B08.2.2 under its pre-existing critical-domain criterion, or establish a continuum construction.

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/determinant_review`. This agent did not author the reviewed theorem or its checker. This is internal AI review, not external human refereeing or formal proof verification. The audit used the actual pending packet based on `9b4dac37de58729ce0734963ab47e287e1cfee33`; its source files were read without modification. No network mutation was performed.

## 1. Exact scientific claim accepted

For the complete original Wilson–Majorana theory with normalized compact Haar integration, periodic links and spatial spin, antiperiodic temporal spin, `3 | N`, `N >= 36`, `t=N/3`, `beta >= 4` and the original signed mass cap, the unnormalized determinant has exactly degree `12N^4-2N/3-1`. Its leading coefficient is at least

\[
\frac{3072e^{-48\beta N^4}}{(10816\beta^2)^{2N/3}}>0.
\]

Every positive-length real interval in the original signed cap contains a closed interval of at least the width stated in equation (5), throughout which the original determinant obeys the absolute lower bound (6) and logarithmic mass-response bound (7). These statements are uniform in their explicit inequalities, but the bounds deteriorate with the regulator exactly as displayed. They do not supply a regulator-independent physical signal. Substitution of the prescribed logarithmic running coupling is legitimate for every fixed positive `K_0` once `beta >= 4`; the previous exceptional-coupling qualification is unnecessary for this theorem.

## 2. Highest-mass coefficient and physical normalization

I checked the source conventions against the original current, original condition, complete compact Ward contraction, separated-support degree theorem and Wilson mass-normalization theorem.

The highest-degree separated two-gluino coefficient is calculated by the complete large-mass resolvent identity. Only the unique shortest temporal path reaches the spatial origin at temporal separation `t`. The backwards thermal path has length `N-t>t`; it is retained in lower polynomial coefficients. The actual hopping matrix along the shortest path multiplies to `(I+gamma_0)/2` without an additional length-dependent power. This is the original Wilson hopping action, not a replacement of the four-spinor field.

The oriented vacuum Pfaffian has leading mass coefficient one pointwise, so the highest separated coefficient is a pure-gauge integral with the original weight and Haar measure. The pure-gauge integral occurs only as an exactly extracted coefficient of the original fermionic polynomial. The proof does not replace the finite-mass interacting measure by pure gauge theory.

The complete spin traces give the six values in equation (11), including all cross-plane zeros. The earlier-slice factor `-1/2` in the centered difference gives `tau_1=E(t-1)` and `tau_2=-E(t-1)` at the stated highest degree. Consequently the two independent integrated products yield exactly

\[
[m^{12N^4-2t-1}]\widehat\delta=-4B(t)E(t-1).
\]

There is no common-history substitution for the product of amplitudes, and no missing physical partition factor. The conversion back to the normalized determinant divides by the square of the original physical partition.

## 3. Charged transfer and all original gauge harmonics

The proof defines the neutral and origin-adjoint Hilbert spaces by their complete gauge transformation laws. The original compact temporal holonomy remains integrated. The intertwining identity in equation (17), and the explicit Haar trace identity (17a), justify the charged segment without changing the physical gauge integral. The adjoint fiber inner product supplies the original three-color contraction with coefficient one. A color average or an extra factor of three is not inserted.

The complete two-step magnetic mark is `MK(vF)KM`. The electric mark is `MK{D,v}KM/beta`; its two terms are both required. Their normalization agrees with the pinned four-leaf electric identity. Reversing the electric mark supplies its minus sign, whereas the magnetic mark reverses to its adjoint. Thus `B(u)` and `-E(u)` have the nonnegative full-transfer trace representations (20). The two marked strips and the two remaining powers account for exactly `N` temporal steps.

Strict positivity of every Wilson character eigenvalue, combined with bounded invertibility of the spatial multiplication, makes both complete transfer restrictions injective. Compact positivity provides complete positive eigenbases; it does not provide a lower spectral bound, and no such bound is used later.

## 4. Lower marked norms and inverse moment

I checked the normalization-sensitive constants in equations (21)–(35).

- The low-character estimates apply only to the explicit finite polynomial test functions. They do not restrict the physical transfer spectrum.
- The full clover has four leaves. Unequal-leaf cross moments vanish because an exclusive fundamental edge integrates to zero. The surviving complete color norm is `3/4`; its pointwise color norm is at most two.
- The test `f` is gauge invariant, and `D_1 f` has the required adjoint endpoint law. Both witnesses therefore lie in the actual spaces needed for the lower bound. The magnetic estimate gives `(3/4)exp(-36 beta N^3)` for the squared Hilbert–Schmidt norm.
- The electric commutator retains both ordered derivative terms. Its positive contraction is `2 integral v |D_1 f|^2`; the inverse-convolution estimates give precisely the squared-norm lower bound `3 exp(-36 beta N^3)/(169 beta^2)`.
- The magnetic upper inverse moment uses the trace of the scalar source space and the full vector multiplication norm. It does not incorrectly set a three-color trace equal to one.
- The electric inverse moment includes both differentiated links and all three colors. The complete derivative moment is `3 beta/2`, the spatial-density derivative bound is `4 beta`, and the resulting Hilbert–Schmidt norm is bounded by six for `beta >= 4`.

The polar-decomposition factorization (30) proves that the middle inverse-half-transfer expression has the Hilbert–Schmidt extension claimed in (31). This supplies the finite first moment needed for Jensen's inequality. No inverse transfer is applied to an arbitrary vector without a domain argument. Since both transfer eigenvalues are at most one and the outside separation exponent is the larger one, replacing the two exponents by that larger exponent is a lower bound in the stated direction. Equation (37) follows from the convex function used in the proof on the full countable eigenbasis.

The resulting product of the magnetic and electric bounds simplifies to the coefficient `3072/(10816 beta^2)^(N-t)` with exponential `exp[-36 beta N^3(2N-2t-1)]`. At `t=N/3` the exponent relaxation to `-48 beta N^4` is valid. Strict positivity then proves the exact mass degree as well as a nonzero polynomial.

## 5. Absolute interval bound and remaining limitation

Factoring the full polynomial retains every root with multiplicity. A largest gap between real parts of the roots, followed by its central closed half, stays at least the distance in (40) from every root, including roots outside the prescribed interval and nonreal roots. Multiplying those distances by the positive leading coefficient is a valid absolute lower bound for the polynomial on that entire subinterval.

The existing original transfer theorem gives positive physical partition for every mass in the signed cap. The complete minor norm bounds its modulus above by `(8+1/2592)^(6N^4)`. Division by the square of this upper bound proves (6). Applying the original logarithmic partition derivative twice proves (7).

The interval is chosen from the determinant's roots. No argument in the proof places a zero of the original Ward numerator inside it. Its exact location is not produced by the theorem's finite checker. The new estimate therefore removes an absolute-scale and exceptional-coupling obstruction at finite regulator, but does not establish the original critical-domain condition. At general theta the complex weight invalidates the positive-trace step; this review accepts no general-theta determinant bound.

## 6. Verification actually performed

The read-only command

```sh
python3 -I -B /workspace/scratch/ce0394b0c606/b08-next40p32/scope/verify_absolute_original_determinant_anchor.py --check
```

exited successfully and matched the frozen certificate: **46 declared exact grouped checks**. It verified the proof hash, all nine dependency byte records, complete finite Clifford and clover fixtures, inverse-moment fixtures, constants and root-gap fixture. Its certificate SHA-256 is `33f04d7f8fe7b3d6c02145c8f0aa0c1028bc4e59e5ca7b0aa9f009d05b8c647e`.

I additionally ran an independent exact SymPy calculation using the alternative Clifford frame `sigma_3 tensor I_2` and the three matrices `sigma_1 tensor sigma_i`. It checked all 108 clover/current readout entries, including every unequal-plane zero, and ten exact specializations of the combined lower-bound constant. All passed. These are separate finite fixtures; their internal entry counts are not added to the author's 46 grouped checks. No physical gauge integral, regulator limit or tuned mass was computed by these programs.

I did not rely on the packet's prior review verdicts. No mathematical change is requested. The publication and scoring decision still needs its own conjunction/novelty and ledger review, particularly if a new complete-or-zero subcriterion is proposed.

## 7. Exact files read

The following hashes identify the reviewed bytes. `determinant_review_snapshot.json` records the same source list and the verification outcome.

| File relative to pending packet | Bytes | SHA-256 |
|---|---:|---|
| `WORK_PACKET.md` | 3477 | `090103e04dcb3b55242f1950e26b3e5d9c733e998564a8df848de412b19a5c6b` |
| `scope/absolute_original_determinant_anchor.md` | 27274 | `a1085223da7cb504a152643c4ad9adec068eaeaba69ea4be6e68ec2afeda328a` |
| `scope/source_registry.json` | 7930 | `54b3f1c0459aaa4ee532fb2bb5e28453e5b96d3875ccaa33ea76c8804acf1545` |
| `scope/verify_absolute_original_determinant_anchor.py` | 19408 | `4a7ebddb1f16564bc130ae6855c2723aa112d3d58d99314c73d9c6fea9a5faaf` |
| `scope/absolute_original_determinant_anchor_certificate.json` | 4752 | `33f04d7f8fe7b3d6c02145c8f0aa0c1028bc4e59e5ca7b0aa9f009d05b8c647e` |
| `scope/sources/original_condition.md` | 15030 | `14f3a9461664279b81f44b191543be2a2d209ac17ace8fa97be0ba5261a86d1f` |
| `scope/sources/current_and_ward.md` | 17273 | `9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9` |
| `scope/sources/original_ward_running_domains.md` | 16519 | `47e33f068067932de9860ce8d143e4ebbbb8987b3070fc57e64cb389355363ec` |
| `scope/sources/full_physical_chi_faithfulness.md` | 16185 | `e3b314c69a94f438107aa726cf397376010fc1cad520c7f49825f6e467a03c17` |
| `scope/sources/strictness_attempt.md` | 5871 | `d8a3c154fc2dd97a4f05f3637ee7db9b2e5580a33dcc3db13f836e8750d16081` |
| `scope/sources/wilson_mass_normalization.md` | 9511 | `89bee8ace296063319cd807623e1bc6b8660e6a94cd988baa5f1a67ae5eb0e9c` |
| `scope/sources/source_transfer_theorem.md` | 23939 | `2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3` |
| `scope/sources/compact_ward_root.md` | 29345 | `30c660d449399a152378a47e540893f78cef1e4fcf55fe7f5ec86e0edd699e62` |
| `scope/sources/B08_refinement_1_2.md` | 16469 | `7f5f9887dca45293d7e53200f0b0b85d72b9aefae260f61d4527217711ec2cd6` |
