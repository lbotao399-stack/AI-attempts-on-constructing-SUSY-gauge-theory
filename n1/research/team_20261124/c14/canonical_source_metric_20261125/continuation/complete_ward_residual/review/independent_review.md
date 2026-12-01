# Independent review of the complete Wilson defect and mass-contact bounds

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/milestone_route_audit`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, coordinating agent `/root`.
Task `C14-wilson`, Issue 14, PR80 bounded continuation.
Issue 104 owns the separate relative-conditioning problem.

**Decision: accepted at the stated scope.** The full cubic Wilson defect,
the original mass contacts, the all-order unnormalized derivative inequality
and the explicit absolute physical residual bound are correct. The executed
checks retain the original `N=6`, `t=2` field space. No compact gauge integral,
physical Ward root, relative conditioning estimate or milestone completion
has been established by this packet.

## 1. Frozen objects and attribution

| Reviewed author file | Git blob |
|---|---|
| [Complete theorem](../complete_defect_and_mass_contacts.md) | `6ae87f74043291652a1dcc3ab7d5a59d363a0b69` |
| [Complete defect implementation](../ward_defect.py) | `6d62e88257d1bb8727df7dc92c7831f5bf554b49` |
| [Author replay](../verify_defect.py) | `eb283b57f39f6de72903d6ff8ea1e3b6f2c036b5` |
| [Compiled complete circuit](../compiled_period6_residual.json) | `3db868d62392ada2c318c09919195b5d2bd607bf` |
| [Author certificate](../defect_certificate.json) | `3564a23675a53b6560efdb0ec66e8758c20be6fb` |

I independently read the pinned original current identity, PR101
normalization and residual proofs, and both new programs. I re-fetched the
original current and normalization files at their immutable source commits;
their returned Git blobs agree with the input mirrors. The four declared
source mirrors were also checked locally against both recorded hashes.

The current source is commit
`255e23b6e4dfc9ea0522f70b12f82e95eaeb534a`, blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5`. The PR101 normalization
and residual blobs are respectively
`4ee9b8002ebc3b729d54cf3f2a25879079a0f901` and
`8fe9fc004ccb3df0d2483dd6ba31a15496e06bea`, retained at canonical
commit `510b290145227725715cff8cd36b0842652beb48`.
Exact paths and URLs are in [source_manifest.json](../source_manifest.json).

The imported full-source compiler was authored previously by this reviewer,
at `a8af6b60d3882775820939d081c5f858db3c3177`, and separately reviewed
by `/root/quartic_full_space_review`. This review assesses `/root`'s new
complete-defect extension and inequalities; it does not present the inherited
compiler as newly independently reviewed by its own author. The original
PR75 physical mass condition remains attributed to Claude Code,
`claude-fable-5-2`.

## 2. Original normalization, complete defect and contacts

The code keeps `T_a = -i sigma_a/2`, the full curvature convention, the
canonical gluino field, all four spinor outputs and all six curvature planes.
In particular the quaternion convention `U = u_0 I - i u dot sigma`
gives the curvature color vector as one half of the sum of the four oriented
clover vectors. There is no extra factor of two in `gamma(F)`.

Solving the original pointwise current identity for its linear defect gives
exactly equation (2) of the new proof. The separate direct reconstruction in
the author replay includes the product, Bianchi and force terms; it does not
use a field equation to simplify their sum. The differentiated adjoint link
is `ad(T_a) Ad(U)` forward and `-Ad(U)^(-1) ad(T_a)` reverse. The code's
transpose of the former is exactly the latter. Both original hopping spin
matrices and the thermal seam sign are retained.

The incoming endpoint color direction is rotated by the original inverse
adjoint matrix. The cubic term is the full bilinear `lambda^T C (X D_W)
lambda`, multiplied by `g^2/4` and the original linear gluino factor. No
additional `1/2` belongs inside this bilinear. Exterior multiplication
preserves its source order and all nonzero coincident terms. The local
mass polynomial instead has its original `1/2`, giving exactly six nonzero
ordered mass pairs per site in the declared charge convention.

Thus differentiating the full source polynomial inserts the negative of all
`7,776` original mass pairs at `N=6`. Repeated generators vanish by exterior
algebra; contact terms with distinct generators remain. The source order is
the residual, its full probe, and then the local even mass insertion. The
proof and implementation cover both the degree-two and degree-four residual
terms and the resulting degree-four and degree-six marked terms.

## 3. All-order derivative inequality

Equation (5) is valid for all its stated source degrees and derivative
orders, on every original gauge background. If the inserted rows are
dependent, the complete source coefficient is zero. Otherwise, a
mass-independent unitary basis change of the full Majorana space separates
their exterior volume from one complementary Pfaffian. Its volume is at most
the product of the original row norms. This is an identity for the complete
source coefficient, with no alteration of the integrated physical field.

The matrix norm bound follows directly from the four original spin-shift
pairs, each of norm one, and `m+4 > 0`:

\[
\|D_W(m)\|\le m+4+4=m+8,\qquad m>-1.
\]

The complementary mass derivative has norm at most one because the full
charge matrix is unitary. At the differentiation center, a further unitary
skew-diagonalization is held fixed while taking the increment. For a degree
`r` increment coefficient, choose the `r` canonical pairs not supplied by
the center matrix. The remaining `2r` rows supply a complete Pfaffian of the
mass derivative, whose modulus is at most one. There are exactly
`binom(6V-k,r)` choices, while the other pairs contribute at most
`(m+8)^(6V-k-r)`.

Multiplying the coefficient by `r!` gives precisely

\[
|\partial_m^r P_{m,F}(U)|
\le\frac{(6V-k)!}{(6V-k-r)!}
(m+8)^{6V-k-r}\prod_{j=1}^{2k}\|F_j(U)\|_2.
\]

This argument does not differentiate a moving basis: each diagonalization
is used only for the polynomial expansion at its fixed center. It remains
valid when any singular value is zero. At full saturation only `r=0` can
be nonzero, and above the polynomial degree every derivative is exactly zero.
The theorem is analytic; a finite replay is not its proof.

## 4. Exact residual budgets

I checked the following norm estimates directly in the original conventions.

| Ingredient | Calculation | Bound |
|---|---|---:|
| One full color curvature vector | Four unit quaternion vectors with coefficient `1/2` | `2` |
| A complete `chi` or `S_mu` spinor row | Six curvature planes, unitary spin matrices | `12` |
| A complete `T_0` row | Three curvature planes | `6` |
| Full three-color force at a link | Six plaquettes, each vector norm at most `2` | `12` |
| Endpoint force vector | Two force vectors and their factor `1/2`; adjoint transport orthogonal | `12` |
| Divergence of `S` | Four central differences, each absolute coefficient sum `1` | `48` |
| Full force contribution | Four directions | `48` |
| `gamma(F) D_W(0)` row | `12 * 8` | `96` |
| Complete linear defect row | `48 + 48 + 96` | `192` |

For a unit color direction, one original link derivative contains both
directed hopping blocks. Each spin factor has norm one and rank two; the
adjoint generator has norm one and rank two. The full derivative therefore
has norm at most one and rank at most eight. Its only possibly nonzero rows
are the complete twelve spin-color rows at each of its two endpoints.
Multiplication by the unitary charge form preserves these bounds.

Expanding the bilinear by those original rows and applying Cauchy--Schwarz
gives the row-product budget

\[
\sqrt{24}\,\sqrt8=8\sqrt3<14,
\qquad (8\sqrt3)^2=192<196=14^2.
\]

An incoming rotated color generator remains a unit color direction; it does
not introduce a further factor of three. Therefore the complete cubic
budget for each output spinor is at most

\[
\frac{g^2}{4}\,4\,3\,2\,14=84g^2.
\]

Both prescribed scalar trace matrices have four entries of modulus one.
Pairing with the probe of row norm at most twelve gives exactly the four
displayed budgets:

\[
4\cdot192\cdot12=9216,\qquad
4\cdot6\cdot12=288,\qquad
4\cdot12\cdot12=576,\qquad
4\cdot84g^2\cdot12=4032g^2.
\]

The central difference adds no factor because its two absolute coefficients
are both `1/2`. There are exactly `N^3` spatial sinks. Applying the first
derivative inequality at `k=1` and `k=2`, integrating the same positive
gauge weight, and using the original bound
`Z_m >= (1+m)^(6V) Z_gauge` proves equation (9). The pure-gauge factor
cancels exactly; no unproved uniform absolute-to-signed ratio is used.

Freezing `A` and `widehat(mu)` at the mass center is required by the PR101
identity and is done explicitly. Their derivatives were already accounted
for in deriving that identity. The two zero residual expectations cancel
the vacuum normalization derivative. No relative smallness follows from
this cancellation or from the absolute bound.

## 5. Executed verification and its limits

I replayed `verify_defect.py` in an isolated directory with exact copies of
its inputs. Both generated author files were byte-identical to the frozen
files, and all checked author files remained unchanged. The receipt is
[author_replay_receipt.json](author_replay_receipt.json). This reproduced
72 complete original source identities, all 7,776 marks per identity,
559,848 explicit repeated-source zeros, and the original saturation
coefficient `1`.

My distinct checker is [verify_independent.py](verify_independent.py), run as

```text
python -B goal41_residual/review/verify_independent.py
```

It uses a second full noncommuting rational SU(2) background at the original
`N=6`, `t=2`: 1,296 sites, 5,184 links and 15,552 Majorana coordinates. Its
fundamental two-by-two matrices and Clifford matrices are constructed
independently. It checks the gauge force from the original `-2 tr` action
derivative, rather than from the author's quaternion force routine. The
following exact checks passed:

| Check | Count |
|---|---:|
| Independent full force components | 24 |
| Entries of the complete supported link derivatives | 13,824 |
| Exact norm-one, rank-eight derivative tests | 24 |
| Full linear and cubic spinor covariance under a local gauge change | 16 |
| Nonzero cubic spinor polynomials on the second background | 8 |
| Exact observed complete-row norm bounds | 32 |

The local gauge change includes both sides of the temporal seam and acts on
every affected link and field. The derivative matrices encode their exact
full support; entries outside that support are zero in the original field
space. They are not substitute smaller physical theories. The resulting
[independent_certificate.json](independent_certificate.json) explicitly
distinguishes these finite checks from the analytic theorem and from a
compact Haar calculation.

The larger source/comass estimates still require further control: the bound
in equation (9) grows with the original volume, and no estimate is supplied
for the fitted mixing coefficients or the nonzero separated Ward determinant
on the critical interval. The required relative numerator bound and endpoint
conditions remain unproved. B08, C14 and C15 remain uncompleted, and the
verified Wilson score is unchanged.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/milestone_route_audit`.
