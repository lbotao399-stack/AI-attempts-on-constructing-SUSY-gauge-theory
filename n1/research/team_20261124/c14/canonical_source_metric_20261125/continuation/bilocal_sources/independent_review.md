# Independent AI review: complete spatial quadratic sources

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, coordinating
agent. Author reviewed: ChatGPT GPT-6 Astra Pro, separately tasked
quartic_full_space_review. Date: 2026-11-24 (America/Los_Angeles).
Task: Issue 14, Wilson–Majorana C14. This is internal AI mathematical
and scope review, not external human refereeing or formal verification.

**Decision: accept equations (1)–(24) at their stated physical source
scope.** The theorem enlarges the previous diagonal mass-source result
to gauge-covariant spatial scalar kernels, and then supplies a
trace-norm corollary for arbitrary full-spinor spatial quadratic kernels.
It preserves the original normalized Wilson–Majorana measure at every
real mass greater than minus one. It does not close C14 or B08.

Reviewed proof Git blob: 466f50ed4cc3d8a4df22689d18b2f76f1f62ad04.
Replayed script Git blob: b7b98dd6dd48b1abcf43820837afaa71650226cd.
Matched final certificate Git blob: 86e18afc3b616138155a1aee895663f5ca12633c.

## 1. Conventions and exact density

I read the proof, the exact coherent insertion map, the complete
local-mass theorem and the original canonical source-metric proof.
The full original Majorana-to-coherent rewriting is invertible.
A real symmetric spatial/color scalar kernel commutes with the spinor
charge matrix. It changes the spatial scalar matrix B_m by the same
kernel on both coherent spinor entries and leaves the pairing and
temporal overlap unchanged. Thus equations (1)–(2) introduce the
specified physical observable without a new hopping Jacobian.

For the exact polar factor, multiplication gives

\[
 G^{-1/2}G_{B_m+\delta}G^{-1/2}
 =\det(1+B_m^{-1/2}\delta B_m^{-1/2})
   \Gamma\!\left[(1+B_m^{-1/2}\delta B_m^{-1/2})^{-1}\right].
\]

The empty and complete occupations give respectively the full
determinant and one. These occupations are both retained. This proves
the norm equality (5); the positive-order comparison follows from
B_m^{-1} no larger than the identity divided by 1+m.

## 2. Noncommuting scalar kernels, all coefficients and saturation

I checked the coefficient argument independently of the positive-real
parameter norm estimate. Factoring a positive source kernel into
column outer products is an algebraic identity for that external
kernel. For each selected list the two ordering signs in the original
coherent map cancel. The resulting coefficient is an annihilation
product times the complete base density times its adjoint.

After the full density conjugation, the row Gram matrix is exactly
B_m^{-1}. Orthogonalizing only the coefficient rows leaves their
annihilation product unchanged up to the determinant factor; repeated
rows give zero. Its squared norm is the Gram determinant. Summing
selected lists gives the mixed determinant coefficient, including
noncommuting kernels.

Every such coefficient attains the same Gram budget on the polar
image of the empty occupation. The norm equality (6a) is therefore
valid for each slice coefficient. It does not assert saturation of
the later physical transfer trace. The second determinant comparison
is coefficientwise because each selected Gram matrix increases under
the positive matrix bound. Hadamard's inequality and ordered-list
counting give the factorials in (7). All degrees through complete
slice saturation are included.

## 3. Physical denominator and the gauge dependence

The positive coefficient inequality is transported as a bounded
quadratic form between half powers of the same physical transfer.
This does not require an inverse for that trace-class transfer.
Schatten Hölder bounds the exact ordered word by the product of
insertion norms times the original partition. A product of three
positive noncommuting insertions need not have a positive real trace;
the proof correctly uses its absolute value.

For unrestricted same-slice gauge dependence, equation (8) takes the
supremum of each trace norm separately. It does not interchange a
sum of coefficientwise suprema with a supremum of a polynomial.
The stronger determinant envelope requires the single common
unitary conjugation in (9) for all tags at that slice. Its mixed
coefficients are then independent of the gauge field, which
justifies (10). Separate kernel diagonalizations would not suffice.

## 4. Original coincident linear contacts

The inherited coherent map keeps the order of the annihilation
list and the order of the creation list. Equation (12) differentiates
that complete map with respect to the commuting scalar tags.
After density conjugation, its middle coefficient has (6), while
each outer row has the original B_m^{-1} Gram bound. Expanding a
complete Majorana row into its two coherent parts gives the stated
square-root-of-two factor. Consequently the entire joint coincident
polynomial obeys (13).

This argument does not replace a coincident insertion by a product
of individually mapped operators. The full saturation check is
especially relevant: adding a further original annihilation source
to the saturated scalar coefficient gives zero. No pointwise
Pfaffian or physical Dirac inverse is divided out.

## 5. Physical scaling and its limit

I checked all powers of the original spacing explicitly:

\[
 a^7(a^{-3/2})^2=a^4,\qquad
 \|a^4j\|_1=a\|a^3j\|_1.
\]

The time-summed trace budget is therefore uniform precisely under
the condition stated in (15). The parallel-transport example has
six equal nonzero source-kernel eigenvalues and yields all seven
scalar degrees in (17). Its remaining source-kernel eigenvalues
are zero, but every original physical field remains integrated.
The local source instead has the exact budget

\[
 6a\sum_{t,\vec x}|j|
 =6a^{-3}\left(a^4\sum_{t,\vec x}|j|\right).
\]

The theorem correctly retains this loss and supplies neither local
subtraction nor a composite counterterm. The zero-free complex-source
neighborhood follows by subtracting the constant coefficient one
from the full exponential majorant and summing its inverse series.

## 6. Full-spinor quadratic corollary

The sole algebraic condition in (21) makes the full quadratic an
antisymmetric Majorana insertion. The source may have arbitrary
spinor structure, complex coefficients and coherent pairing terms.
Its singular-value expansion is an identity for its external
coefficient matrix; it does not alter the physical measure.

For k quadratic factors, the original factors one half and the
complete coincident row estimate give exactly

\[
 2^{-k}\left(\frac{2}{1+m}\right)^k\frac1{k!}
      =\frac1{(1+m)^k k!}.
\]

This proves (22). The sum of products of singular-vector row norms
is the full Majorana trace norm. The physical transfer argument
and existing linear rows then give (23). The source factorization
need not be gauge invariant term by term; the complete insertion is,
and no separate charged trace is used. Unitarity of C gives the
trace-norm equality in (24). The scalar specialization has twice
the coherent trace norm, so the sharper scalar determinant theorem
is correctly kept separate.

## 7. Independently executed finite checks

I read the complete script and ran

    python3 -I -B next45_sources/verify_spatial_kernel_sources.py

The exact certificate matches. The run uses rational and
Gaussian-rational SymPy arithmetic on every one of the 64 Fock states
of six modes, with nonreal pairing. It checks:

- 72 canonical anticommutator identities.
- All 64 rank-one subset coefficients and all 27 grouped coefficients.
- 27 independently constructed complete shifted-density values.
- 27 nonreal-pairing source coefficient identities.
- Exact positive-form inequalities, including 1,512 positive and
  216 zero pivots in the Gram-budget differences.
- Full saturation coefficient 81 and all twelve additional saturated
  annihilation/creation contacts.
- Three noncommuting time words with their complete complex traces.
- Common-frame mixed determinant invariance and every degree of the
  physical single-profile spacing formula.

The earlier replay used the same frozen script and the preceding
proof text. After the full-spinor corollary was appended, the final
replay checks the new proof identity in the certificate; the recorded
finite algebra is unchanged. The full-spinor corollary is the written
coincident-row argument above, not a new claim about what the
six-mode program executed.

## 8. Scope decision

The original mass domain is every real m greater than minus one.
Uniform physical source control requires the explicit same-slice
time-summed spatial trace-norm condition and the inherited linear
seminorms. The theorem covers every scalar and exterior degree in
that class on the same normalized physical Wilson trace.

Temporal colored dressings, joint spacetime gauge spectators,
retained coarse-gauge conditional norms, the local composite
counterterms and the critical mass trajectory remain unproved.
There is no nonzero lower Ward determinant or signed Ward-response
estimate here. The note accurately preserves those boundaries,
all original fields, and all frozen milestone criteria.
