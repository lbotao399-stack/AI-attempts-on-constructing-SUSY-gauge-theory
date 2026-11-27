# Analytic review of the complete kinetic degree and mass-root bounds

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/physical_ward_research.
Input: 2ff35ee69e7c133c65a9efdfd465145e667ff2aa, PR166, Issue149.
This is an internal AI review, not external human refereeing or formal
verification.

**Decision: the stated degree bounds, original real-mass zero counts,
bare-zero kernel classification and exact logarithmic-mass constant are
proved at their declared scope. They supply no bound on the original
signed normalized comparison integral and complete no existing gate.**

Reviewed proof:
../spectral/full_kinetic_degree_and_mass_roots.md,
SHA256 b76ed9ac5ce0a49c1038d6619f8925adb311d52f8301c05b761a104b9a9fd30e.

Reviewed verifier:
../spectral/verify_full_kinetic_degree_and_mass_roots.py,
SHA256 7235763292823a3c1614ab7a43aadb502f0de5efbb44dac1af2b8a3f47556fd2.

## 1. Review independence and overlap

The reviewer did not author the new heat-degree estimate, the
Schur–Jensen mass-root argument, the logarithmic constant or their
verifier. The reviewer independently read the earlier complete heat
proof and derived the full finite-period spectral values below before
replaying the verifier.

There is disclosed overlap in section 4: the coordinator proposed the
bare-zero dimension classification and its corank-eight clover
consequence to this reviewer. The reviewer's separately authored physical
clover obstruction then included and checked that classification. This
review does not claim a wholly independent origin for that shared
classification. Its other analytic arguments and full spectral fixture
were independently checked. A separate scope review remains necessary
for any publication-level acceptance.

## 2. Complete interpolation degree

For a skew form of rank \(r\), its \(j\)-fold exterior power vanishes
when \(2j>r\). Applying this fact to the full coefficient
\(C(-K-m)_+\) gives degree at most
\(\operatorname{rank}(-K-m)_+/2\). The charge matrix is invertible, so
it does not change the rank. The complete Wilson and compatible source
terms are still present in every other factor.

This is an algebraic statement about the original full Pfaffian,
including all its kernels. It also bounds each coefficient in the
nonnegative source-probe parameter. The proof correctly treats an
identically zero interpolation polynomial separately.

Each eigenvalue of \(K\) strictly below \(|m|\) contributes at least
one to \(e^{s|m|}\operatorname{Tr}e^{-sK}\). Thus the rank bound is
valid with the strict positive-part support required by the full
matrix function. No eigenvector or physical field is removed from
the original Pfaffian in using this count.

## 3. Original mass zeros without a normality assumption

The complete unitary Schur calculation is valid for a nonnormal Wilson
matrix. For each of its orthonormal columns, the real part of its
diagonal eigenvalue is its expectation of \(K\). Convexity of
\(x\mapsto e^{-sx}\) gives the required inequality in that column.
Summing over the complete basis gives exactly

\[
\sum_{j=1}^{12N^4}e^{-s\operatorname{Re}\lambda_j}
\le\operatorname{Tr}e^{-sK}.
\]

The sum counts algebraic multiplicities, including nontrivial Jordan
blocks. The exact squared-Pfaffian determinant identity then divides
the real eigenvalue count by two. A mass zero at the closed interval
endpoint \(m\) is included, whereas an eigenvalue \(K=|m|\) does not
contribute to the positive-part rank. The proof does not identify
these two different counts; it correctly bounds both by the same heat
expression.

The positivity of the Hermitian part for positive mass excludes
positive real mass zeros. The monic full degree \(6N^4\) is preserved
and supplies the additional universal degree cap.

## 4. Heat normalization and exact constants

The imported proof retains all four spinor coordinates and all three
adjoint colors in every closed walk. The full factor is twelve, giving
factor six after the Pfaffian degree or zero-count division by two.
Thermal signs remain in the physical walk expansion; the periodic
scalar trace only bounds its absolute walk contributions.

The finite-period Gaussian comparison is

\[
\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}
\le1+N\sqrt{\frac{\pi}{8s}}.
\]

Substitution \(s=2/|m|\) therefore gives exactly

\[
6e^2\left(1+N\sqrt{\frac{\pi|m|}{16}}\right)^4.
\]

For \(m=-c/\log N\), multiplying either count by
\((\log N)^2/N^4\) gives the stated bound with limit

\[
6e^2\left(\sqrt{\frac{\pi c}{16}}\right)^4
=\frac{3e^2\pi^2c^2}{128}.
\]

The finite-period term is retained before this limit. The proof never
identifies the logarithmic test mass with an actual Ward-tuned mass.

## 5. Full thermal kernel

The mass-zero accretivity identity implies that every kernel field is
parallel in every direction. The anti-Hermitian Wilson part also
vanishes on those same fields, and the adjoint has the identical
kernel. This excludes a generalized zero eigenvector.

The transport equations are real and act identically on all four
spinors. Parallel color sections are determined at one vertex. The
original temporal minus sign forces their values into the minus-one
eigenspace of a proper three-dimensional rotation. Its dimension is
at most two, proving full kernel dimensions \(0,4,8\), and Pfaffian
zero orders \(0,2,4\).

If two real parallel color sections exist, every adjoint plaquette
fixes both. A proper three-dimensional rotation then fixes their
cross product and is the identity. The fundamental plaquette is
therefore \(I_2\) or \(-I_2\), and all four original clover leaves
vanish. The four-dimensional kernel example in the companion proof
does not satisfy this stronger two-color hypothesis and does have
nonzero full physical current saturation. The cases are consistent.

## 6. Independent finite replay

The command actually run was:

    python3 -I -B b08-next40p33b/spectral/verify_full_kinetic_degree_and_mass_roots.py --heat-source b08-next40p33/kinetic_budget/full_kinetic_reflection_budget.md

It exited with status zero and passed all **41 declared grouped
checks**. The complete output is recorded in spectral_replay.json.
The replay is verification of those same 41 checks and is not counted
as another 41 distinct scientific checks.

The reviewer independently obtained the following whole-field values
for the stated \(2^4\) original thermal Wilson fixture:

| Quantity | Exact result |
|---|---|
| Physical matrix size | \(192\times192\) |
| Full Pfaffian degree | \(96\) |
| Real roots | \(0,-2,-4,-6,-8\) |
| Corresponding multiplicities | \(4,16,24,16,4\) |
| Remaining degree from nonreal roots | \(32\) |
| Complete heat trace at \(s=\log2\) | \(875/32\) |
| Scalar periodic heat upper bound | \(1875/64\) |
| Difference of the heat bounds | \(125/64\) |

The third thermal adjoint color contributes exactly

\[
\prod_{k=0}^{3}
\left[(m+1+2k)^2+1\right]^{2\binom3k},
\]

while the two periodic colors contribute all the real roots listed
above. These values agree with the author verifier, which constructs
every original coordinate and the complete invertible Fourier basis.
This small period is explicitly not claimed to be an admitted B08
period. The all-period result comes from the analytic proof.

## 7. Acceptance boundary

A bounded number of possible mass zeros does not bound the distance
to those zeros, their gauge probability, the magnitude of the original
physical vacuum coefficient or the balance of even and odd kinetic
interpolation coefficients. A degree estimate therefore cannot replace
the missing normalized source theorem. The proof explicitly retains
this limitation.

No physical gap, altered thermal condition, source truncation,
selected gauge ensemble or criterion revision has been introduced.
The reviewed result is additional bounded evidence; it does not justify
an increase of the accepted score from \(40.32\).
