# Independent review of the complete canonical-fermion energy bound

5 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/source_integrability`.
The proof was authored by `/root/vacuum_margin`, with the proposed
conjugation, positive-similarity and logarithmic argument supplied by
`/root`. This reviewer independently checked the completed argument
and replayed its checker; those authorship contributions are not
counted as distinct review.

**Verdict: accepted at the stated canonical lattice-energy scope.**
No original separated-current estimate or gate closure follows from
this result alone.

## Exact reviewed bytes

| File | SHA-256 |
|---|---|
| `canonical_fermion_energy_bound.md` | `641a33593003e86e99c5fe089637ee71c54e4328e1238c66541ecec7b6713094` |
| `check_canonical_fermion_energy_bound.py` | `4e660b666c6b2a4fb5aebf1bdba0a41116f4f799f87c0227c81ef30f7ae5d86c` |

The reviewer separately retrieved and read the cited original source
theorem and complete-density theorem. Their returned immutable Git
blobs are respectively `75324f1cb1179284b54652d2eb2dc8f16e2087a5`
and `4f815b2979b61e060ebbb6e5665692b1b1a53fe1`, as recorded in the
proof. The canonical scalar and ordered coherent convention agree
with those inputs.

## Analytic checks

1. **Complete inverse conjugation.** Inverse conjugation by the
   annihilation pairing, number factor and creation pairing gives
   precisely the lower–diagonal–upper product in equation (2).
   The creation block is (B_m^T), and the two shears have the
   displayed negative signs. The original bounds at (m=-1/2) give

   \[
   (1+3)\max\{2,13/2\}(1+3)=104.
   \]

   Every canonical annihilation and creation row remains. For the
   normalized operator (U) in equation (4), its complete coefficient
   row has squared norm two. The two ordered canonical positive
   squares therefore give the stated (104\sqrt2) bound, with
   (21632<21904=148^2).

2. **Positive similarity, without a condition-number loss.**
   The operator ((F_m^{\mathrm{can}})^{-1}UF_m^{\mathrm{can}}U)
   is similar to the positive operator displayed before equation (6).
   The argument uses equality of spectra and the norm bound for the
   former; it does not assume that similarity preserves operator
   norm. Positivity then bounds the latter by (148I).
   Congruence and conjugation by (U^2=I) yield both sides of (6).
   The constant is independent of the number of Fock states.

3. **Actual kinetic placement.** The original factor
   ((2\kappa)^{6N^3}) cancels the transfer normalization exactly.
   A fixed gauge-independent canonical (U) commutes with the entire
   gauge convolution, its square root, and the scalar spatial weight.
   The sandwich in (7) therefore carries both relative-density
   inequalities to (8), without commuting the gauge-dependent
   Gaussian through the convolution. The statement is on the
   complete kinematic Hilbert space. It assumes neither preservation
   of the Gauss-invariant space by (U) nor equality of the largest
   physical and kinematic transfer eigenvalues.

4. **Unbounded logarithm and domain.** At fixed finite volume,
   positivity of every Wilson representation coefficient gives
   injectivity of the full convolution. The compact gauge space and
   positive finite canonical Gaussian give a boundedly invertible
   multiplier, so the kinetic transfer is injective. A bounded
   inverse transfer is unnecessary. Equation (8) also holds with
   (T+\delta I), with the same factor (148). Operator monotonicity
   of the logarithm gives (9). Subtracting the common lower bound
   (-\log(\|T\|+1)) makes the regularized forms nonnegative and
   increasing as \(\delta\) decreases to zero. The two inequalities
   then prove invariance of the entire energy form domain under
   (U). Their limiting difference is bounded in absolute value by
   ((\log148)\|\psi\|^2); polarization extends it to a bounded
   selfadjoint operator with norm at most \(\log148\).

5. **Physical scope.** The original balanced gluino contains
   (B_m^{-1/2}), and the magnetic insertion contains the full
   gauge-dependent clover. Neither is replaced by the fixed (U)
   used here. Their multiplication coefficients need not commute
   with the whole convolution. Thus the proof supplies no bound on
   the separated magnetic-current ratio, no pointwise many-time
   Pfaffian positivity, and no negative Ward numerator. It retains
   the original source contacts and thermal normalization. In
   physical energy units the constant is
   ((\log148)/a_t=N\log148) when (a_t=1/N), exactly as stated.

## Independent exact replay

Executed once against the frozen bytes:

```text
python3 -I -B check_canonical_fermion_energy_bound.py
PASS: 609 exact assertions
6 canonical modes; all 64 Fock states; all 12 conjugation rows
3 normalized complex Majorana smears
128-dimensional complete kinetic fixture
```

The replay includes the noncommuting number/pairing matrices, both
endpoint number eigenvalues, every positive-elimination pivot, and
the complete noncommuting kinetic sandwich. It checks finite exact
algebra. The logarithmic domain conclusion is certified by the
analytic argument above, not by this finite fixture.

Signed: ChatGPT GPT-6 Astra Pro, `/root/source_integrability`.
