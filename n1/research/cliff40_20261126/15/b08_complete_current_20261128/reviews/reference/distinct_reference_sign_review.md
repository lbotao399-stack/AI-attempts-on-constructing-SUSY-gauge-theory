# Distinct review of the complete finite-period reference signs

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/full_differential_4050`.
Author reviewed: `/root/physical_sign_4050`.
Input: `a539cdbd386742764ec36ba1e963eb8bededdca7`,
tree `b35ef6f10718326a06236506beaf14146032525e`.

**Decision: accept the final stated reference theorems and their
fixed-period small-positive-coupling corollaries. No simultaneous
physical tuning or score increment follows.**

The final proof is `complete_reference_finite_period_signs.md`,
SHA-256
`beb2b950025ced1ca3924b811981c53e7d103d862516f30bcedf72db78d4d7c0`.
The final guarded verifier has SHA-256
`be66e01ade8c5a06669d5782a5ec6ff0279a968f2737d48649180aaef320c894`.
All exact bindings are in the adjacent receipt.

This is a distinct internal AI analytic review and a separate execution,
not external human refereeing or a formal proof-kernel check. I did not
author the reference formula, numerical certificate, or threshold proof.
My independent current-logarithm research did not supply any part of
these reference calculations. My review requested only the explicit
zero-mode upper factor and a verifier input guard, as recorded below.

## 1. What was reviewed

I read the complete authored proof, both verifier programs and their
certificates. I checked the actual imported formulas against all three
pinned source papers:

- `all_period_reference_determinant.md`, including its full
  six-readout table, all-mode hyperbolic formula, compact zero mode,
  numerator double sum and positive determinant;
- `fixed_mass_reference_endpoints.md`, including the
  complete signed-mass dispersion minimum;
- `compact_ward_root.md`, including fixed-period compact
  convergence uniformly on the real mass cap.

I also read the applicable map-1.4 acceptance and original physical
condition. All five registry entries match the actual local source
bytes and the complete input Git tree, including type/content identity.
The imported compact weak-coupling identification is an existing proof
premise; this review does not claim to rederive its entire gauge integral.

## 2. Whole-cap N=36 calculation

The interval program matches the original full formula term by term.
For each nonzero mode, cancellation of the hyperbolic square roots is
exact:

- The bosonic denominator becomes
  `sinh(omega_b)^2 U_17(cosh omega_b)`.
- The complete fermionic thermal denominator is
  `T_18(cosh omega_f)`.
- The scalar odd row uses
  `(b-cosh omega_f) T_h(cosh omega_b) U_(h-1)(cosh omega_f)`.
- The electric/magnetic cross term uses
  `sinh(omega_b)^2 U_(h-1)(cosh omega_b) U_(h-1)(cosh omega_f)`.

Here T and U refer solely to the usual polynomial recurrence types
in the code, not to physical transfer operators. All six original
readouts remain. The differences at h=5 and h=7 correctly implement
the original physical central difference at t=12 because h=18-t.
The numerator is formed after the complete sums, preserving all
cross-momentum products.

The compact spatial zero mode is exactly

\[
\frac1{36^4}
(-12\,\mathrm{scalar},36U,24U,-24\,\mathrm{scalar},
 -12U,36\,\mathrm{scalar}).
\]

Its rational powers of `1+m` retain both antiperiodic images.
It is not replaced by the nonzero-mode limiting expression.

I independently enumerated all `36^3=46656` original spatial
labels and reconstructed their sorted cosine classes. Their full
multiplicity dictionary agrees with the program's 1330 classes,
including the single separate zero class. This is exact regrouping
of identical original scalar summands, not a physical mode removal.

I checked the integer floor/ceiling rules for signed interval addition,
multiplication and division. They enclose all endpoint extrema; division
rejects a zero-containing denominator. The Machin bounds and alternating
series tails are valid. Required cosine arguments are reflected into
the interval below pi/2, where the alternating cosine terms decrease
from their initial term. The Chebyshev endpoint ranges are valid for
arguments at least one: both polynomial families are increasing there,
with the second family expressible as a positive sum of hyperbolic
cosines. Evaluation of each endpoint is itself outward rounded.

The 256 rational boxes cover precisely the continuous cap, with
matching endpoints and no gaps. Every box has a positive original
numerator and determinant. The least outer mass lower endpoint is

\[
\frac{102870545225592255984434411}{10^{30}}
>\frac1{10000}>\frac1{20000}.
\]

Thus the proof of
`mathfrak m_(36,0)(m)>1/20000` throughout the cap is accepted.
It is not just a finite set of tested masses.

## 3. Independent full replay and the argument-guard correction

I executed the entire 256-box certificate once, preserving all original
momentum multiplicities. It exited zero. Every certificate field and
every rational box agrees exactly with the author's result after
removing the explicitly observational runtime field. The reviewer
replay is `independent_n36_replay.json`.

The executed arithmetic program had SHA-256
`62cd1b12e8e423c89031067b7febc6fe06610f5dfb300fe0eec52d090f3cf887`.
Those precise bytes are retained in this review directory and in the
author's history. I then identified that a zero box-count argument
would otherwise produce a vacuous success. The final program adds
exactly the single guard

`if args.parts <= 0: parser.error('--parts must be a positive integer')`.

I compared both complete versions: removing this one line from the final
version reproduces the executed program byte for byte. The full 256-box
arithmetic is therefore unchanged. I separately executed the final code
with zero and negative box counts; both reject with exit 2 and produce
no output certificate. I do not mislabel the full replay as an execution
of the final, subsequently guarded file.

The two distinct-review groups in
`independent_reference_algebra_checks.json` are additional
review evidence only; they do not increase the author's two primary
scientific-group count. The reviewer also preserved a formatting-only
ad hoc guard-string comparison error: the first literal check omitted
spaces around the comparison operator; the direct diff and exact
corrected comparison established the single-line change.

## 4. Complete numerator signs and the threshold9000

Starting directly from the six original readouts and their time
differences, I independently expanded the numerator and recovered

\[
\sum_{i,j}p_i p_j a_iDz_i
\left[(B_iE_j+E_iB_j)Dx_j
 +(E_i+B_i)B_jr_jDy_j\right].
\]

The sign conventions are correct: both physical differences are minus
the displayed h-difference. The full bracket is nonnegative, so its
only possible sign is carried by `a_i`.

At negative mass, `w<=1/100` makes the exact scalar numerator
at most `-2399567/4199040000`. Thus every positive term has
`omega_b>1/10`. The full dispersion minimum and the
two thermal images yield the stated `8/N^2` bound on
`p x`, the `2^13/N^2` differentiated bounds,
and the complete `2^52 N^2` double-sum majorant.
I verified that the zero-mode terms fit within the same total
bounds. The added clarification explicitly uses its exact
`sinh(log(2592/2591))=5183/13431744<1`.

The zero-mode pair has coefficient exactly 144:

\[
4\cdot6^2=144.
\]

Its full hyperbolic factor converts to the retained thermal expression

\[
e^{-(2N/3)\omega_f}
\frac{1-e^{-(2N/3)\omega_f}}
{(1+e^{-N\omega_f})^2}.
\]

Both this identity and its sign were verified independently from the
original zero-mode amplitudes. The bounds `1/500000` and
`1/2000000` retain the exact b-denominator on the two
signed endpoints; their difference is not a normalization error.

The universal negative-tail comparison follows from the positive
64th exponential-series term and the strict exact inequality

\[
10^6\,2^{52}\,30^{64}\,64!<9000^{54}.
\]

I independently recomputed the exact rational quotient printed in
the proof. The power `N^(-54)` decreases for every N beyond
9000, so the estimate is uniform over all required periods in that
range, including odd multiples of three. The hyperbolic addition
identities also remain valid at half-integer h.

Consequently the complete reference numerator margins in equations
(31) and (33) are accepted, and the imported positive reference
determinant gives a reference root at each admitted N>=9000.
No momentum summand is deleted from the definition: ignoring negative
terms only in an upper bound is a valid inequality for the unchanged
complete sum.

## 5. Physical and scoring scope

The fixed-period uniform compact convergence transfers the whole-cap
N=36 positive margin to some sufficiently small positive-coupling
interval. Its endpoint has not been evaluated. This proves the stated
existence of a neighborhood with
`mathfrak m_36(m,g)>1/40000`, not a result at
`g^2=1/log36`.

Likewise the N>=9000 reference signs persist in sufficiently small
coupling neighborhoods separately for each fixed period. No common
`K_0/log N` curve has been shown to lie in all those
neighborhoods.

The first-period result disproves the proposed inference that simply
choosing one fixed positive K_0 sufficiently small produces exact roots
at every original period beginning with36. It does not disprove the
original acceptance, which permits controlled residuals and is
unaffected in its asymptotic limit by finitely many low periods.
It neither disproves all possible fixed positive K_0 nor establishes
failure at the particular unit coefficient.

No full interacting N=36 gauge/Majorana integral was executed. No
original criterion, regulator, field family, physical source,
normalization or accepted score changes. The accepted new statements
remain exactly those named at the top of this review.

