# Independent internal AI review: complete kinetic source comparison

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/signed_source`.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/linear_ward`.
Input branch commit: `3c2b94788222790c91d29f72d5ddf5cd53e147ea`.

**Decision: accept the analytic pointwise comparison and its explicitly
unclosed normalized-integral consequence at the written scope.** This is
a distinct internal AI review, not external human refereeing or formal
verification. No additional original B08 acceptance is declared complete.

The frozen author proof is
[`full_kinetic_comparison.md`](../signed_source/full_kinetic_comparison.md),
SHA256 `3c188e2073c8b8e4accd6740ca5c68c7fcb792fc23272641aec985300ffd29d5`.
The verifier has SHA256
`2df06315fdae953f98e18860b4ad6e7b6d333542abd3630d857c76066b4d58de`.
The complete five-file input inventory, dependency checks and read-only
replay are recorded in `signed_source_review_snapshot.json`.

## 1. What was checked analytically

The source identity used by the author is the existing complete one,

\[
\|P_m(U)\|_t=
\left|\frac{\operatorname{Pf}[C(D_W(m)+it\gamma_5F^\dagger F)]}
{\operatorname{Pf}C}\right|.
\]

It retains the imaginary chirality factor, every original field and every
ordered source coefficient. The squared identity extends to kernels by
polynomial continuity, so no original background Pfaffian is divided out.
I checked this input against the exact published reflected-mass source
proof; its bytes and both older source dependencies match the complete
immutable input tree recorded at the preceding publication.

The new comparison retains the complete Hermitian form
\(K=\operatorname{Re}D_W(0)\), rather than its lower bound zero. On each
of the two retained chirality blocks,

\[
\begin{pmatrix}|K_\pm+m|&K_\pm+m\\K_\pm+m&|K_\pm+m|\end{pmatrix}
+t\begin{pmatrix}R_\pm&\pm iR_\pm\\\mp iR_\pm&R_\pm\end{pmatrix}
\ge0.
\]

The first summand is positive by the exact full sum-and-difference change
of basis. The second is a positive scalar two-by-two matrix tensored with
the entire positive source Gram block. There is no assumption that the
source Gram commutes with the kinetic form. Adding a positive identity to
the comparison diagonal, followed by congruence, produces contraction
diagonal blocks while retaining both off-diagonal kinetic blocks.

The full determinant argument then uses the positive product of the
normalized imaginary probe with its adjoint. Its two diagonal blocks are
bounded by \(I+BB^\dagger\) and \(I+B^\dagger B\). The positive-block
determinant inequality and equality of their nonzero singular spectra
give the author's first comparison. This is a full-matrix calculation;
no physical spinor or color subspace is removed.

I checked the orientation separately. The Hermitian comparison part plus
the positive identity is positive, charge compatible and chirality
commuting. Interpolation within its positive cone to a scalar identity
fixes a positive Pfaffian ratio. Restoring the entire anti-Hermitian part
keeps strict accretivity and the original charge/chirality structure,
so the real Pfaffian cannot pass through zero or change its sign.
Continuity as the positive identity tends to zero gives the nonnegative
orientation at all comparison kernels. This justifies taking the
nonnegative square root of the determinant inequality.

For the second comparison, spectral calculus of the same complete
nonnegative K gives
\[
|K+m|\le K+|m|.
\]
The interpolation between these Hermitian parts keeps the original
anti-Hermitian matrix and source Gram fixed. The logarithmic Pfaffian
derivative is nonnegative because
\[
\operatorname{Re}D^{-1}
=D^{-\dagger}(\operatorname{Re}D)D^{-1}\ge0,
\qquad
\frac12\operatorname{Tr}
\bigl(\dot D^{1/2}(\operatorname{Re}D^{-1})\dot D^{1/2}\bigr)\ge0.
\]
No simultaneous diagonalization of D and the correction is required.
The positive-identity limit again covers kernels. Thus the full chain
in equation (4) is proved for all real masses and all nonnegative source
probe values at every compact original gauge configuration.

The matrix function \(|K+m|\) is continuous at a crossing of zero. Its
charge relation follows by continuous real polynomial approximation;
this preserves the original skew Pfaffian matrix. Gauge covariance and
thermal signs likewise remain because the complete K is transformed by
the same full unitary change of variables. No physical mass-gap assumption
enters this comparison.

## 2. Normalization and the remaining estimate

The normalized consequence uses the original
\(Z_N(m,\beta,0)\), with the same physical gauge weight. It neither
redefines that partition nor asserts that the new positive comparison
integral is itself the physical partition at another constant mass.
Every source coefficient and fixed prescribed external radius remains.
Arbitrary bounded gauge spectators can be bounded by their actual
supremum in this absolute-integral estimate.

The pointwise comparison improves the old reflected-mass majorant, but
using the previously proved integral bound still retains
\[
\left(\frac{1+|m|}{1+m}\right)^{6N^4}.
\]
The proof does not supply a smaller uniform normalized bound on an actual
critical negative-mass domain. Its stated limitation is correct.

A trace estimate for the new positive correction would be useful further
input, but alone does not close that normalization problem. Even the
exact auxiliary scalar-matrix identity in any full even dimension is
\[
\frac{\operatorname{Pf}[C(\epsilon I+\delta I)]}
{\operatorname{Pf}(C\epsilon I)}
=\left(1+\frac{\delta}{\epsilon}\right)^{\dim(C)/2},
\qquad\epsilon,\delta>0.
\]
For fixed dimension and fixed positive \(\delta\), the correction trace
is fixed while this ratio is unbounded as \(\epsilon\) decreases to zero.
This is a check of the proposed inference, not a Wilson counterexample.
The author correctly retains the missing original-law denominator and
inverse control.

The new comparison also depends nonpolynomially on the original gauge
links. The old degree-four circle inequality for the vacuum Pfaffian does
not automatically apply to this new positive integrand. The author's
explicit warning against that transfer is necessary and is retained.

## 3. Read-only finite replay

I ran

```text
python3 -I -B /workspace/scratch/a15222d884fb/b08-next40p33/signed_source/verify_full_kinetic_comparison.py --output /workspace/scratch/a15222d884fb/b08-next40p33/reviews/signed_source_replay.json
```

The process exited zero. All **70 declared grouped checks** in **nine
complete auxiliary fixtures** passed. The replay JSON is byte-identical
to the author's certificate. All five author files were hashed before
and after the replay and remained byte-identical.

The finite checks enumerate complete external subsets, including all
4096 subsets in the twelve-generator example. They include noncommuting
source and kinetic matrices, a nondiagonal full kinetic absolute value,
negative-mass kernels, and surviving saturation. The negative-kernel
fixture gives exactly
\[
P_{m,\varnothing}=0,\qquad P_{m,\{0,1,2,3\}}=36,
\qquad
\|P_m\|_t^2=\frac{324^2+39^2}{2592^4},
\qquad
\frac{365}{2592^2}<\frac{391}{2592^2}.
\]
I checked that the proof identifies this as an auxiliary four-generator
algebra, not a physical Wilson background. The separate twelve-generator
fixture remains complete. Finite tests do not establish the all-size
analytic conclusion or critical-domain uniformity; those questions were
reviewed separately above.

During draft review I requested correction of one displayed LaTeX command
and an explicit positive-cone orientation argument. The author made those
clarifications before the frozen revision identified above. I did not edit
the author files, originate the comparison theorem, or write its verifier.

## 4. Acceptance scope

Accept the full pointwise refined source comparison, its kernel extension,
its strict finite comparison examples and its correctly normalized
integral inequality. The actual tuned-mass inclusion, quantitatively
sufficient physical Ward residual, compatible interacting trajectory,
full critical local output and a new theta-interface comparison remain
unproved. This review assigns no B08, C14 or C15 completion and no
historical theta-zero or general-theta score.
