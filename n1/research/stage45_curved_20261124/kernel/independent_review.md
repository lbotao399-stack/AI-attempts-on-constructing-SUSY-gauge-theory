# Independent AI review of the coupling-uniform compact-kernel chart

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/sources`.
**Human operator:** Li Botao. **Date:** 24 November 2026
(America/Los_Angeles). **Task:** `stage45-curved-20261124`, Issue 99,
parent Issue 72. **Regulator:** Wilson–Majorana.
**Repository input:** `22fc7463f74da9aeb68d1882bbc27232365b4a8d`.

I did not author the kernel derivation. This is a separately attributed
AI mathematical and scope review, not human refereeing or formal
verification.

**Decision:** accept equations (3)–(21) of
[coupling_uniform_normalizer.md](coupling_uniform_normalizer.md) as the
stated local all-degree, all-positive-coupling scalar-potential theorem.
The two requested publication clarifications have been incorporated:
the original-source relative links resolve, and the text distinguishes
the uniform coefficient bound for `V_g` from the generally nonuniform
bound for `V_g/g^2` in the logarithm of the normalized density.
No complete C15 claim is supported by this component alone.

## Checks of the analytic argument

1. **The actual normalization survives.** The averaged kernel in the
   declared input uses the full average of all 81 path matrices. The
   SU(2) integral with unit Haar mass gives
   `Z(h)=sum_n h^(2n)/(4^n n!(n+1)!)`. Both the general complex-matrix
   integral and the determinant expression are entire in the four
   complex quaternion coordinates. Equality on all real quaternion
   matrices therefore extends successively in those four coordinates.
   A complex polar decomposition is not assumed.

2. **The imported theorem has the needed range.** I independently opened
   [NIST DLMF 10.21.E15](https://dlmf.nist.gov/10.21.E15) and
   [Section 10.21(i)](https://dlmf.nist.gov/10.21#i).
   The product is stated for nonnegative order, and the distribution
   statement makes every zero of `J_1` real. Substitution of `z=ih`
   gives the positive-sign product for `Z(h)` with precisely the
   determinant-plane zeros claimed in equation (6). The origin is
   removed by the original factor `2 I_1(h)/h` and is not a zero.

3. **Every derivative is controlled.** On a compact subset of
   `Re(t^2)>0`, the convergent reciprocal-square zero sum dominates the
   logarithmic derivatives. For each summand, its absolute `r`th
   denominator is at least the `r`th power of its positive real part.
   Bounding `r-1` of those powers by `Re(t^2)` leaves the first-derivative
   positive sum. Direct differentiation of the real Haar integral
   bounds that sum by `2/sqrt(Re(t^2))`. This reproduces exactly

   \[
   \left|\partial_{t^2}^{,r}\bigl[g^2\log Z(4t/g^2)\bigr]\right|
   \le 2(r-1)!\,[\operatorname{Re}(t^2)]^{1/2-r}.
   \]

   The estimate has no weak-coupling expansion and no volume parameter.

4. **The coefficient estimate is stronger than a pointwise estimate.**
   The Taylor coefficients about positive `t_0^2` alternate with
   strictly positive absolute values. Their whole absolute-radius sum
   is exactly the real logarithm difference at `t_0^2` and `t_0^2-R`.
   Integrating the first-derivative bound gives
   `4[t_0-sqrt(t_0^2-R)]`. Absolute coefficient norms are
   submultiplicative, so substitution of the full determinant series
   is legitimate whenever its coefficient norm is at most `R`.

5. **The determinant budget is valid for complex matrix coefficients.**
   In two dimensions,
   `det(M_0+delta M)-det M_0=tr(adj(M_0) delta M)+det(delta M)`.
   For a real quaternion base `M_0=t_0 U_0`, the linear coefficient
   budget is `2 t_0 rho`. The polarized determinant is
   `tr(adj(A) B)/2`; its modulus is at most `||A|| ||B||`, because
   the adjugate preserves the largest singular value of a two-by-two
   matrix. Summing over every ordered coefficient pair gives `rho^2`.
   Thus the proof has not replaced an absolute coefficient sum by a
   supremum over a complex neighborhood.

6. **All original path occurrences are counted.** The source defines
   each path as `tau(X,r)`, three straight links, and the reversed
   `tau(X+mu,r)`, with four offsets in `{0,1,2}`. Hence the length is
   exactly `3+2 sum r_nu`, at most 19. The coarse inverse in `q` adds
   one occurrence. Repeated links and reverse occurrences may reduce
   the true coefficient norm, but retaining them independently is a
   valid upper bound. Each Pauli-coordinate radius `1/270` gives
   half-sum `1/180` per link. The whole path and trace-word coefficient
   sums are therefore bounded by `exp(19/180)` and `exp(20/180)`.

7. **The displayed constant is correct.** The exact inequalities are

   \[
   \frac{19}{161}<\frac18,\qquad
   \frac{20/180}{1-20/180}=\frac18,\qquad
   t_0^2-\frac{t_0}{4}-\frac1{64}\ge\frac7{64}
   \quad(t_0\ge\tfrac12).
   \]

   The square-bracketed function in equation (20) is decreasing on
   this interval because the squared comparison of its derivative
   differs by `1/8`, with both compared terms positive. Its value at
   `t_0=1/2` gives exactly `(5-sqrt(7))/2`. The coarse scalar potential
   retains the entire field-dependent normalizer and all Taylor
   degrees.

## Independent finite check actually executed

I ran a separate standard-library rational check enumerating all
`3^4=81` offsets and all `4*81=324` direction-path lengths. It verified
maximum lengths 19 and 20, the `1/270` coordinate to `1/180` matrix
radius conversion, `19/161<1/8`, and the determinant margin `7/64`.
This does not certify the analytic Bessel product or its all-degree
consequences; those were reviewed in the written argument above.
The author's separate verifier and its declared finite scope remain
independently attributed.

## Scope that must accompany use

The conclusion holds around a real compact base with `t_0>=1/2`, for
each original normalized kernel and every positive width. It gives a
coupling-independent **angular radius** and a coefficient bound for
`V_g`. It gives neither a uniform bound on the kernel density itself
nor a zero-free full signed gauge-and-Majorana history integral.
The original rough configurations remain in that integral. Their
source-weighted amplitudes, the accumulated scalar compensator, the
curved stationary map, the complete next-input constants, and the
interacting critical mass trajectory still need their own estimates.
The unchanged milestone ledger should therefore remain at its
preexisting statuses after this component is added.
