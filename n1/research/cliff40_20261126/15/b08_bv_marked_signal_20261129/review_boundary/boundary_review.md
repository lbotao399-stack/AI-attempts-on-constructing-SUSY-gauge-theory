# Independent review: both local electric character boundaries

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root`.
Input PR #232, `836b6f54e8a21c5478d0f681924a3e88bb29420b`,
tree `ed039a5f4a882427ef795901318e3c2a57ae36ca`.

**Accept the stated local boundary theorem.** This is a distinct internal
AI review, not external human refereeing or formal proof verification.
The four author files and five immutable source blobs are bound in
`boundary_review.json`. No author file was edited by this reviewer.

## Exact coefficients and original normalization

The original clover commutator source explicitly uses
\(T_j=-i\sigma_j/2\). Its fundamental Casimir is \(3/4\), and the
complete highest-weight label \(n\) has
\(\sum_j-X_j^2=n(n+2)/4\), including all matrix entries.
The reviewer checks that normalization directly and verifies the
general ladder identity for every weight of label \(n\).

Convolution by \(\operatorname{tr}_{n/2}\) has coefficient
\(1/(n+1)\), while
\(\lambda_n=2e^{-\beta}I_{n+1}(\beta)/\beta\). Dividing the exact
finite electric residual by \(\beta\) and applying both original
inverse kinetic square roots gives the two coefficients

\[
-\frac{I_{J+1}}{2(J+2)I_{J+2}},\qquad
-\frac{I_{J+2}}{2(J+1)I_{J+1}}.
\]

Both characters are retained. Their three-color squares are exactly
the author's equation (9). The bound \(289/4\) follows from the
complete Bessel recurrence and
\(I_{J+1}/I_{J+2}<33+2/\beta<34\), while the other square is less
than \(1/16\). The two convolution labels do not interfere in this
bare operator product. That fact supplies no cancellation across a
source or density multiplication and no cancellation of a physical
\(ww_J\) mixed term.

## Gap, full product and domains

The inherited logarithmic gap is used with its original normalization.
An independent monotonicity check gives

\[
\frac d{dn}\frac{n(n+1)}{2(\beta+n)}
=\frac{n^2+2\beta n+\beta}{2(\beta+n)^2}>0,
\]

and

\[
\frac{(16\beta-2)(16\beta-1)}{2(17\beta-2)}-7\beta
=\frac{(\beta-1)(9\beta-1)}{17\beta-2}>0.
\]

Thus the author's \(7\beta\) gap holds on both boundary labels.
The complete color form is bounded by
\(289[-\log(K_e/\lambda_0)]/(28\beta)\).

All other original finite kinetic factors remain. Their exact relative
eigenvalues are one on their retained labels and zero elsewhere; the
entire product has norm at most one and commutes with the differentiated
link. This evaluates the specified finite operator on the complete
current. It does not replace the physical current, source or transfer
by a restricted family.

The compositions begin on the dense polynomial domain. Their bounded
coefficient operators have a unique extension to the full original
space. No inverse finite-character transfer is introduced. The
nonnegative logarithmic form has the required finite moment on the
complete physical current column by the inherited theorem.

Left and right invariant differentiation, differentiation of either
kernel argument, and reversed link orientation change only the
appropriate regular derivative or common sign. Central convolution
commutes with those derivatives, and their complete Casimir is the
same. A physical input may produce a color-carrying output; the norm
includes all three outputs in the full gauge-function space. The
scalar logarithmic form itself preserves the physical space.

## Actual current, endpoints and remaining scope

The source and transfer must undergo the same original polar unitary.
At the stated kinetic-centered cut their full norm is
\(N^3Z_Nc_2(t)\). The complete logarithmic moment, spatial translations,
cubic rotations and all four spinor outputs give the single-link
moment bound \(2^{45}[1+\log(1+\beta)]/3\).
Consequently the local bound is

\[
\frac{289\,2^{45}}{84\beta}[1+\log(1+\beta)].
\]

Both links of \(D_i^j=L_{(x,i)}^j+R_{(x-e_i,i)}^j\) are retained.
The Hilbert-space identity
\(2(\|u\|^2+\|v\|^2)-\|u+v\|^2=\|u-v\|^2\)
keeps their interference and gives the factor four. The resulting
coefficient is \(289\,2^{45}/(21\beta)\). At
\(\beta_N=4\log N\), the bound is exactly

\[
\frac{289\,2^{43}}{21}
\frac{1+\log(1+4\log N)}{\log N}\longrightarrow0.
\]

This is an actual-current-normalized boundary-leg estimate, uniform
on the original mass window. The full finite electric mark still
places the two boundary legs around the complete fermion source and
spatial density, and coherently sums all endpoint slots. Those
multiplications, source/density contacts, mass derivatives and polar
derivatives cannot be commuted through the estimate. The author
correctly leaves the complete marked-error comparison, electric
origin exclusion, numerator endpoints, determinant margin and
admissible small-ratio family open.

## Replay and credit

The reviewer ran the author verifier read-only; it passed its one
primary exact method group and all five source-byte checks. The
separate review verifier binds the frozen author/source bytes and
checks the original generators, both coefficient squares, the
alternative logarithmic-gap proof, complex endpoint interference
and normalization factors. These review checks add zero primary
groups and zero scientific completion credit. Ward, the ledger,
criteria and reviewed score remain unchanged.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
