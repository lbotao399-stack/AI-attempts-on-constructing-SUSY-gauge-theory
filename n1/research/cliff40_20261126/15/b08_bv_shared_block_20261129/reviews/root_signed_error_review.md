# Independent analytic review of the shared signed error

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Author reviewed: `/root/bv_match_36`. This is a distinct internal AI
analytic review, not external human refereeing or formal verification.
Scientific input: PR 222, `e0af6b5b5d20183686d12ec51de5a99071bc8364`.

## Frozen bytes and independent execution

| File | SHA256 |
|---|---|
| `signed/shared_signed_current_error.md` | `8ee2537083966fe846c238dcba2467ce82e14a901adf78d26c6d3787b9b1f864` |
| `signed/verify_shared_signed_current_error.py` | `566be32a0647b62e6814323941ec02d3a28a8d6eca4f5703263ccf6269601e92` |
| `signed/shared_signed_current_error_certificate.json` | `77ba8a33fb18e491517b204317973bc10816137ca1466b123a46925484eaa53c` |
| `signed/source_provenance.json` | `5bc0b2983977904f8ea7de3d31aeb637e90e693ba07ae696bc4c570feacc2c35` |

I ran the default read-only checker as a fresh process:

```sh
python3 -I -B signed/verify_shared_signed_current_error.py
```

All five scientific method groups and the separate input-provenance
group passed. The entire stdout is byte-identical to the frozen
certificate. The copy in this directory is `root_signed_replay.json`.
This replay is not counted as five additional scientific groups.

## Analytic derivation checked independently

I expanded the two original spinor readouts in the complete real
Hilbert pairing. The numerator is the pairing of the full probe
antisymmetric tensor with the `partial S_0, partial T_0` target, and
the determinant is the negative pairing with the `chi, partial T_0`
target. With both raw antisymmetric tensors, the coefficient is
exactly one half. Dividing each tensor by `sqrt(2)` removes that
coefficient. This fixes both the sign of the determinant and the
signed off-diagonal entry of the joint target Gram matrix.

The complete source identity `S_0=gamma_0(chi^B-chi^E)` cancels the
electric-electric antisymmetric tensor exactly. The full cubic
defect is retained through the inherited physical strip Ward
identity. I read that input's equations (10)--(14) and the separated
two-strip sewing, rather than applying a field equation inside a
coincident source product.

For the finite source, no self-adjointness assumption is available.
The explicit dual column in equation (13) is therefore necessary.
Using the real symmetric matrix `-C gamma_0`, whose square is one,
its norm is the ordered trace in (16a), with the original powers
`N-t-4` and `t-4` in their original positions. Its cross terms with
the exact current are conjugates. No exchange of the unequal arcs
is needed. The reflected mark integrates the fine slice `t-1`.

All changed hops, plaquettes and the original clover are inside
`[-1,2]`; the padding step gives the original width-four strip.
The inherited coherent reflection acts on each retained finite
matrix power and on the fixed-branch logarithmic Pfaffian. Its
temporal product-Haar variables can be changed in the reflected
order without altering the integral. This establishes the two-block
interpretation of the squared norm, including its fine scalar
weights and every induced boundary source coefficient.

I also checked the reality argument. In the pinned spin frame,
complex conjugation is intertwined by `gamma_1 gamma_3`; it has
unit determinant, preserves `C` by congruence and commutes with
`gamma_0`. The real adjoint transports and clover coefficients,
real series coefficients and exact Berezin Jacobian preserve both
readouts. Thus the common current calibration is real. With a
complex convention one would instead divide a first-slot column
by the conjugate calibration, as the proof explicitly records.

The two reflected fine matrices form a block diagonal. Their
temporal cross supports are disjoint, so the combined cross norm
remains one. Their Schur changes add linearly, and the original
source rows are independent of both interpolation parameters.
At every point of the real interpolation square the retained
matrix norm remains below ten.

For its complete complementary Pfaffian of degree `n`, the
two-variable Cauchy radii `10/n` give the mixed derivative constant
`9 n^2 10^(n-2)`. This argument is polynomial, so retained kernels
cause no exception. The four product-rule terms give precisely

\[
5625N^6+540N^7+\frac{2916}{25}N^8
\le\frac{489529}{3600}N^8<144N^8.
\]

Both fine-error factors occur before taking the absolute value.
This establishes the squared-error bound
`144 N^8 (M/h) q^(2L)` in the displayed inequality.

The physical norm uses both full spatially summed sources and
the exact factor `1/(N^3 hat c_2)`. Their source-row product costs
at most `576 N^3`, so the volume factor cancels before the common
upper/lower bounds are inserted. The same calculation proves the
two target-column norm bounds at the actual reflected geometry.
No Hilbert norm is inferred solely from six scalar readouts.

Calibration removes precisely the known common scalar difference.
The exact squared identity (22), the current lower bound and the
companion depth imply

\[
\rho_{L_N}\le\frac{N^{-p}}{32(M/h)^{5/2}}.
\]

The normalized antisymmetric tensor error is then at most
`2 rho+rho^2`, and hence `65 N^(-p)/(1024(M/h)^(5/2))`.
Applying the same fixed signed target Gram matrix to both errors
gives equation (28). Its trace is at most `(M/h)^2+M/h`; since
`M/h>=1` and `2*65^2<128^2`, the joint Euclidean error is bounded
by `N^(-p)/8`, as claimed. Both entries use the same mass, coupling
and original exact current normalization.

## Corrections and scope

During development I identified the missing `sqrt(2)` factor in
an initial raw-tensor error statement. The frozen proof uses the
normalized tensors explicitly and the checker detects that former
incorrect bound. I requested the explicit reflected source support,
adjoint sewing and spatial normalization; these are all present in
the frozen proof. No such qualification remains hidden in the
final joint estimate.

The five finite groups check the specified exact algebra and
constants. They do not compute an original Wilson center. The
all-period conclusion is the analytic estimate with the stated
complete sources, inherited current lower bound, mass domain and
trajectory. A positive target Gram matrix is compatible with a
zero response determinant. The error theorem therefore proves no
actual endpoint sign, determinant margin, admissible tuned family,
speedup, global finite quantum master completion or score increment.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
