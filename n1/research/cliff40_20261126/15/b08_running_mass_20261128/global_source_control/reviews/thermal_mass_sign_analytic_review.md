# Distinct internal AI review of the complete source norm and collective Wilson block

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/thermal_mass_sign`. Mathematical author: ChatGPT, GPT-6 Astra Pro,
`/root/global_source_control`. Contributing coordinator: ChatGPT,
GPT-6 Astra Pro, `/root`. 27 November 2026, America/Los_Angeles.
Issue 149, task `cliff40-15`.
Immutable scientific input: `7975559cfced4d02dced8ed40a9e011bf7b3771c`.

**Result: accepted at the stated complete-source and specified-family
scope.** This is a separately tasked internal AI analytic review. The
reviewer did not author the determinant argument, collective field,
joint Hessian estimate, or gauge-saturation argument. It is not external
human refereeing or formal verification. Frozen hashes, the actual
replay, and independent input-tree bindings are recorded in
[the review snapshot](thermal_mass_sign_review_snapshot.json).

## 1. Complete source coefficients, signs, and physical normalization

I checked the ordered complementary-minor formula against the captured
source convention. The raw source family includes all original
`12N^4` coordinates and every output subset. Odd coefficients vanish
by parity; this does not remove their tags. The charge congruence has
Pfaffian modulus one. The original complementary ordering sign is
present before taking the norm.

The doubled matrix in equation (4) is skew because the adjoint of a
complex skew matrix is again skew. In a cross-block Pfaffian matching,
the identity cross block forces the same remaining coordinate set in
both diagonal blocks. Conjugate transposition and the cross-pair
permutation give the common sign

\[
(-1)^{(12N^4)(12N^4-1)/2}=1.
\]

Its complete expansion consequently contains every squared
complementary Pfaffian with the exact weight `t^{|I|}`. The full Schur
determinant identity gives

\[
\|P_m(U)\|_t^4
=\det\bigl(D_W^\dagger D_W+t^2I\bigr).
\]

Both the minor formula and the doubled-Pfaffian identity are polynomial
identities. Extension through a singular physical Wilson matrix does
not use its inverse, divide by its vacuum coefficient, or omit
kernel-saturating sources. Nonnegativity of the norm fixes the fourth
root. At `t>0` it is strictly positive; at `t=0` it can vanish.

The norm convention is important: source weights `h_eta^{2|I|}` mean
`t=h_eta^2`, so the determinant shift is `h_eta^4 I`. The statement is
restricted to the complete raw family with equal weights within each
exterior degree, or a unitary change of that entire family. A general
clover-dressed matrix, anisotropic weights, or extra contacts cannot be
inserted into this determinant formula without their actual rows.

The resulting positive norm laws are auxiliary laws. The original
signed physical partition is not replaced by their normalizers.
Neither a positive norm tail nor the fourth-root determinant is claimed
to bound a physical Ward quotient by itself. This separation is
explicit in the frozen proof.

## 2. Full-column comparison and joint conditioning

Changing one original link changes both endpoint hop blocks. The
adjoint difference has rank at most two; each unchanged full Clifford
factor has rank two. The two disjoint endpoint blocks give rank at
most eight and norm at most two. The thermal seam changes a sign and
does not change either bound.

Whitening all columns of the rectangular matrix in equation (8) gives
an orthonormal comparison matrix and a difference of norm at most
`2/t`, with rank at most eight. A complete unitary column basis can
start with the kernel of this difference. Hadamard's inequality still
uses all columns: at most eight of their norms acquire the factor
`1+2/t`. The full column volume has exponent eight, whereas the source
norm is its square root. This proves the exponent four in equation
(9), in both directions. No physical subspace is removed.

For the joint block, the minimum is over the actual product of all
selected links, with the exterior held fixed. It is not a collection
of separate coordinate minima. Along the complete simultaneous
geodesics, the plaquette second derivative has bound four times the
square of the sum of its generator norms. At most four selected links
occur in a plaquette and each link occurs in six plaquettes. Therefore

\[
4\cdot4\cdot6=96,
\qquad
\frac{96}{2}\cdot(2\sqrt3)^2=576.
\]

The first derivative vanishes at a true joint minimum. The radius
`min{1,g/24}` makes the total energy increase at most `Bg^2`.
The normalized stereographic Haar density supplies

\[
\frac4{\pi^2}\,4^{-3}(2r)^3=\frac{r^3}{2\pi^2}.
\]

These facts produce the exponential loss `e^B`, the Haar factor,
and the full source-comparison exponent `4B` in equation (14).
Every exterior plaquette remains in the derivative calculation.

## 3. General source families and tensorized degree bounds

The degree-four raw-source bound is the captured complete Gaussian
degree theorem. For `2k` original four-leaf clover insertions, each
source row increases the separate-link quaternion degree by at most
one, giving `4+2k`. The imported degree statement retains `N>=6`.
Repeated sites and all spinor outputs are included.

The whole-vector Legendre inequality tensorizes without an output
dimension factor. After applying its single-variable bound, integrating
the other variables gives `integral sup >= sup integral`; repeating
this step gives the product constant times the supremum over the full
block. Fixed gauge-independent weights may be applied before this
argument, including weights that depend on the cutoff.

I checked the integer constants and radius powers:

\[
\frac{4^7}{32}\,42908941=21969377792,
\qquad
\frac{4^9}{32}\,20786783275=170285328588800,
\]

\[
2\cdot4+3=11,
\qquad 2\cdot6+3=15,
\qquad 2(4+2k)+3=11+4k.
\]

The complete family of `q` original four-spinor currents has maximal
degree `4+4q`; equation (17) uses `k=2q`. Its large-cutoff conclusion
requires a fixed finite family, or a separate uniform degree bound.
The raw family can grow with the lattice dimension because its
separate-link degree remains four. Additional gauge-dependent contacts
require their actual degrees and are not covered by the two-current
constant automatically.

During review I requested explicit terminology distinguishing a
complete two-current coefficient tensor from a tensor product of two
separate amplitudes. I also requested the nonzero global-normalizer
condition for every auxiliary probability law. Both clarifications
are present in the frozen proof. An identically zero odd coefficient
has a trivial zero integral and defines no absolute probability law;
there is no division on such a family or on a zero conditional
normalizer.

## 4. Original 343-link geometry and all four clover leaves

The update is applied only to the specified temporal links of the
original periodic flux field, on `6|N`, `N>=12`. Its target matrices
are unitary because their quaternion squared norm is
`16/25+9/25=1`. Only the original temporal-spatial plaquettes incident
to those links change.

I checked the complete internal and boundary counts. They are
`294`, `588`, `98`, and `196` in the four rows of the action table,
totaling `1176`. The exact action difference is

\[
294\left(-\frac{18}{25}\right)
+98\left(\frac25\right)
+196\left(\frac45\right)
=-\frac{392}{25}.
\]

The center clover includes two leaves crossing the changed temporal
slice and two crossing the unchanged preceding slice. Their complete
anti-Hermitian sum gives

\[
F_{01}(0,3,3,3)
=\frac{3i\sqrt3}{25}\sigma_2
-\frac{41i\sqrt3}{100}\sigma_3.
\]

The checker multiplies all four original oriented paths, tests all
six planes at the listed center, boundary, and seam points, and checks
the full four-output current trace relation. Boundary clovers are
nonzero and remain included. The gauge loops are periodic; the
fermionic thermal signs are retained separately in the full hopping
comparison. The displayed clover is not used as a replacement for
the other curvature values.

The affected plaquettes contain `637` distinct temporal links and
`2352` distinct spatial links, hence `2989` distinct links. There are
`4704` original link incidences. After replacing the selected links
by fixed target values, `2646` exterior incidences remain. The
telescoping action error is exactly bounded by

\[
\frac{4(4704+2646)}{3750}=\frac{196}{25}.
\]

Thus the stated open neighborhood retains joint excess at least
`196/25`. The replacement is a fixed target construction; applying
the affine formula to an arbitrary perturbed link would not generally
preserve SU(2), and the proof expressly avoids that mistake.

Gauge transformations map the entire selected-link minimization
bijectively to the corresponding minimization with transformed
exterior. Hence the joint excess is gauge invariant. Its event
contains the entire gauge saturation of the constructed family.
This does not require the auxiliary source law to be gauge invariant
and does not require a union bound over gauge transformations.

## 5. Running curve, limits, and actual verification

The `N^4` translation union gives the exact power

\[
N^{4-196/(25K_0)}.
\]

For each fixed complete source degree, the remaining factor is a
fixed power of `log N`. Thus the displayed upper bound tends to zero
on the stated admitted subsequence whenever `0<K_0<49/25`. No
independence of translated blocks is needed.

This controls the specified family and its gauge saturation. It
does not cover all rough fields, compare its norm mass with the
physical current signal, establish an original signed Ward endpoint,
or construct a tuned mass on the running trajectory. The proof
explicitly preserves those limitations and claims no score change.

The final frozen checker was executed without its write option:

```sh
python3 -I -B running_mass40p45/global_source_control/verify_complete_source_block_improvement.py
```

The actual replay returned exit code zero and confirmed all eight
declared grouped exact checks, all local source pins, and equality
with the frozen certificate. Scientific artifact hashes were unchanged
across the replay. I separately matched all four source files by
Git blob, SHA-256 and byte count to the independently captured complete
immutable input tree.

The dense twelve-coordinate Pfaffian and twenty-four-coordinate
hopping fixtures check the declared algebra. The complete affected
plaquette enumeration at `N=12` and `N=36` checks its actual lattice
geometry. Neither fixture is a complete gauge-integrated physical
calculation. This review adds no new primary check count.

No blocking analytic issue remains at the stated scope. No full
`N=36` physical integral was evaluated, no mass gap is assumed, and
no physical tuning credit is assigned by this review.
