# Internal AI review: complete first-lift finite-order remainders

Issue #305; `adjoint_overlap`; C14/C15 supplier review.
Human operator: Li Botao. Distinct analytic reviewer: OpenAI ChatGPT
GPT-6 Astra Pro, agent `/root/overlap_audit`, 5 December 2026
(Asia/Shanghai). Author reviewed: `/root/source_integrability`.
This is internal AI review, not external human refereeing or formal
verification.

Reviewed proof:
`finite_order_full_source_remainders.md`, SHA-256
`c00203ab8dd38fbe47e888cc600aafc93a18fce16d1221ffb855f4f71bb05337`.
Reviewed and independently replayed checker:
`check_finite_order_uv_vertices.py`, SHA-256
`3b33fd01c85c1b0fe5b37961ca50cde4018122e8ea52567425cc3e61480cc640`.
Main input: `8d84ea810ff80fbbaeec1ecebd250e178dbc9832`.

**Verdict: pass at the stated finite-order supplier scope.** No C14,
C15, C16 or C17 completion follows. The explicit volume and original
vacuum-normalization losses remain in the theorem.

## Analytic checks

1. **The original complete matrix and its complex continuation.**
   Each of the eight Wilson hops changes by at most `exp(|z|)-1`;
   simultaneous variation of arbitrarily many links does not add a
   volume factor in the operator norm. With the original Wilson gap
   `H(0)^2>=1/2`, the difference of the two resolvent integrals gives
   exactly the bound `epsilon/[sqrt(2)-2 epsilon]` on the overlap
   difference. At `|z|<=1/2048` this is bounded by
   `8/2047<1/255`. The physical massless matrix is never inverted in
   this argument. The mass interpolation preserves it for all
   `0<=m<=1`.

2. **The actual first lift.** Width-three paths have length at most
   eight. The holomorphic reverse path is used in both occurrences
   of the original block, so its product changes by at most
   `exp(16|z|)-1`. Independently replayed exact rational arithmetic:

   \[
   \frac8{16383}+\frac1{1023}=\frac{8189}{5586603},\qquad
   \frac1{624}-\frac{8189}{5586603}
       =\frac{52963}{387337808}>0,
   \qquad \frac1{156}-\frac1{624}=\frac1{208}.
   \]

   Thus the full nonnormal continued lift remains accretive, with
   inverse norm at most `208`. The principal logarithm is defined
   on the entire stated disc. Its resolvent difference integrates
   to `624 log(4/3)` times the perturbation, yielding
   `||log L_m(z)-log L_m(0)||<=log(4/3)`.

3. **The genuine local density and Pfaffian orientation.** The
   local quantity is the one-half trace of the actual diagonal
   twelve-coordinate block of `log L_m`, so its Cauchy constant is
   `6 log(4/3)`. Chiral Hermiticity makes that trace real on the
   real slice. On the original even thermal volume `Pf(C)=1`;
   the positive real Pfaffian fixes the complex continuation.
   The proof never replaces the local diagonal logarithm by the
   diagonal of a logarithm of a matrix product.

4. **All ordered vertices.** Equations (8a)--(8d) retain the
   derivatives of both block transports. The determinant identity
   justifies the complete trace formula; it does not assert a
   matrix-logarithm product identity. I independently enumerated
   all positive ordered compositions through degree six. Their
   counts are `1,2,4,8,16,32`; their cyclic equivalence-class counts
   are `1,2,3,5,7,13`. All 63 words are present. The final proof
   also derives the physical charge-transpose reversal identity
   through the invertible skew form `C L_m(0)`. Including this
   identity gives `1,2,3,5,7,12` trace classes. The two degree-six
   triples `(1,2,3)` and `(1,3,2)` merge with their complete
   multiplicities; the two four-factor classes remain distinct.
   The author's earlier statement denying general reversal was
   corrected before this final pin. The ordered formula itself
   was unchanged.
   The inverse series has the correct factor order and terminal
   `L_m(0)^(-1)`. The Schur perturbation bound is
   `208/1023+52<53`, before the unchanged physical precision factor
   three.

5. **Every physical source degree, including singular fields.**
   The source estimate uses the original contact
   `(1-B^(-1))/2` and row `B^(-1/2)Q_B`. The continued path norm is
   bounded by `exp[(B-1)/512]`. For a family of inserted rows,
   saturation leaves a complementary Pfaffian after a unitary
   change of all fine Grassmann coordinates. Its absolute value
   is bounded by the matrix norm to the complementary half-degree,
   times the row exterior volume. This is valid at zero modes;
   no reciprocal physical Pfaffian is used. Summing the actual
   fine/noise subsets yields (10), and summing every retained
   degree yields (12). The original unsquared `Z_0` remains in
   (13). The pressure estimate (14) is only claimed on the cited
   running family, with its explicit exponential volume cost.

6. **The nonanalytic collar and positive-mass endpoint.** On a
   fundamental ray the four-link trace change is at most
   `8|z|`. The bump disc has radius `t/921600`, and inversion of
   the disc centered at positive `t` with radius `t/2` gives
   `Re(1/t_complex)>=2/(3t)`. Maximizing
   `t^(-n)exp[-2/(3t)]` gives the stated
   `1382400^n(n!)^2` bound. Differentiating the compact convolution
   and keeping the number of factors with nonzero derivative
   gives (17)--(19). The lower bound for `w(1)` follows from the
   normalized Haar density and `sin(theta)>=2theta/pi`. The
   denominator typography in (18) was corrected before this pin.
   For `0<m<=1`, the disc `min(1/2048,m/32)` gives perturbation
   less than `m/2` and inverse bound `2/m`. This disc shrinks at
   the original physical massless endpoint; the lift disc does
   not falsely become a physical inverse disc.

## Verification performed and limits

I read the final proof against `marked_locality.md`,
`first_lift_local_action.md`, `ordered_source_minors.md`, and
`massless_relative_pressure.md`. A separate Python standard-library
replay checked the displayed rational margins and enumerated the
63 ordered compositions and all cyclic-class counts. Those finite
checks passed. I also read and ran

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_finite_order_uv_vertices.py
```

The exact twelve-coordinate fixture keeps the original four-spin
charge and all three adjoint colors, with dense noncommuting
charge-compatible coefficients. It passed six signed-Pfaffian versus
complete-trace coefficients, six two-sided matrix-inverse coefficients,
all 63 reversal identities, 21 ordered-composition multiplicities,
eight charge/noncommutativity checks, the cyclic/reversal counts,
and six rational margins. Its odd-cell `Pf(C)=-1` is kept explicitly
and the raw polynomial is divided by its signed constant, rather
than choosing a determinant square root. The fixture is disclosed
as coefficient algebra, not a thermal gauge field. No unreported
lattice diagram calculation or cutoff experiment was used.

The finite-order link expansion is not equated to a Feynman-loop
expansion. Even-order improvements explicitly require parity of the
actual observable. All fine coordinates, contact terms and saturated
source coefficients remain. The proofs supply an explicit first-lift
ultraviolet bound, while the physical quartet integral and the complete
original normalized terminal source family still require their own
uniform estimate. This conclusion matches the unchanged criteria.

Signed: OpenAI ChatGPT GPT-6 Astra Pro, `/root/overlap_audit`.
