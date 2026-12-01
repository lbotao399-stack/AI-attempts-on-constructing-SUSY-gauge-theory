# Independent review of the 24 November estimates

**Reviewer:** independent audit agent. **Date:** 24 November 2026.
This is a separate agent review, not an external human referee report.

## One-Majorana transfer operator — passed within the stated scope

I read `all_slab_majorana_transfer.md` and independently derived its
one-slice and temporal Grassmann forms. In the displayed temporal-diagonal
spin basis, the Majorana matrix has blocks

\[
CD_3=\begin{pmatrix}-A&\epsilon B\\\epsilon B&A\end{pmatrix}.
\]

With the prescribed independent coherent variables,
`psi=v` and `bar(psi)=u^T epsilon`, one has
`epsilon A epsilon=A^dagger`. Substitution gives the two pairing terms
with the adjoint signs in equation (5), and the temporal term is exactly
`-2 kappa bar(psi)_t psi_(t+1)`. The coherent field count is `6 V_s`
complex modes, corresponding to one four-component adjoint Majorana
field. No extra fermion species has been introduced.

The local Fock operator in equation (9) is a positive congruence of
`det(B) Gamma(2 kappa B^(-1))` when `B>0`. The algebraic Gaussian
identity uses an inverse with the indicated index order, not a
transpose. To check this independently, the replay program evaluates
a two-mode Berezin integral for

\[
B=\begin{pmatrix}2&i\\-i&3\end{pmatrix},\qquad
\det B=5,
\]

and obtains the unnormalized `psi_i bar(psi)_j` contraction matrix

\[
\begin{pmatrix}3&-i\\i&2\end{pmatrix}
=\det(B)B^{-1}\ne\det(B)(B^{-1})^T.
\]

The Berezin top-coefficient convention is checked against
`integral exp(-bar(psi)psi)=1`. This tests an inverse/transposition
ambiguity that a real symmetric spatial `B` could not distinguish.

The full local operator, as a Berezin polynomial, is continuous at
`kappa=1/6` even where individual factors with `B^(-1)` are singular.
Its limiting positivity follows from the positive interior. Continuity
of the full operator rather than of those factors is essential and is
explicitly used in the note.

The gauge convolution has nonnegative Fourier coefficients. The
placement `T=M K M` and `b=M|0>` gives the exact same open-slab
functional at every temporal length. I checked the one-slice and
two-slice contractions and their general multiplication. The lower
bound uses the scalar spectral measure in `b`, so Jensen's inequality
is legitimate; it never infers an inequality of higher operator powers
from an order inequality. The endpoint holonomy example has two
distinct fixed color axes and therefore eliminates every covariantly
constant adjoint spinor. Its open neighborhood has positive gauge
weight. The orientation factor on odd slabs is fixed once at zero
hopping, rather than chosen background by background.

### Independent finite replay

`audit_coherent_transfer.py` checks two spatial backgrounds formed from
generic rational SU(2) adjoint rotations. Their spatial matrices `B`
are genuinely non-diagonal. It computes the middle Fock operator from
all exterior minors of `2 kappa B^(-1)`, instead of the diagonal
occupation-number formula used in the author's original test.

For temporal words `(0)`, `(0,1)` and `(0,1,0)`, at `kappa=1/7`,
the exact full Majorana Pfaffian divided by the Fock vacuum matrix
element is respectively `-1`, `1` and `-1`. These are precisely the
fixed orientation signs for one spatial site. The Pfaffian is computed
by first-pair elimination, independently of the author's last-pair
elimination. All arithmetic lies in the Gaussian rational field.

The script reuses the author's Clifford-matrix and Wilson-matrix
assembly helpers. Thus the two Pfaffian algorithms and middle-Fock
construction are separate, while field assembly is shared. It also
contains the separate four-generator Berezin calculation above.
The structured recorded output is `audit_coherent_transfer_certificate.json`.

These finite computations verify signs, normalization, mode count and
the non-diagonal algebraic formula in explicit cases. They do not prove
positivity on every lattice. The all-size statement rests on the
analytic construction and inequalities in the note. That reasoning
passes this independent reading review.

### Scope retained

The result concerns the Wilson regulator on finite open temporal slabs.
It constructs the specified nonnegative one-step operator and positive
normalization, including non-dyadic and odd lengths. It does not locate
the interacting critical gluino mass, provide ultraviolet-uniform
correlation estimates, or establish a massless continuum theory or its
supersymmetry algebra. It cannot inherit chiral identities from the
different native blocked operator.

The earlier proofs referred to by this extension can be pinned to:

- [One-Majorana link-reflection proof, revision 7dd2f9a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7dd2f9a1126e1532cb0ecde08b77e271f8076fa1/n1/research/continuum_20261123/wilson_majorana_reflection.md).
- [Dyadic normalization, revision dd40dd2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd40dd2cf16359a2d37e3fa16a2da7d1ccc0a7a8/n1/research/ultraviolet_20261123/dyadic_majorana_normalization.md).

## Background response of the higher-degree determinant — passed under its hypotheses

I independently checked `background_locality.md`, concentrating on
its rooted activity derivative estimate (7).

The derivative of each inverse is `-G W_e G`. Thus a length-`r`
trace contains `r+1` local insertions after this differentiation and
has the coefficient bound `K^(r+1) w h^r`. Marking a visit to the
specified root costs at most `r` and cancels the trace-log denominator.
The `r` derivative positions remain. After a closing edge is removed,
there are `r-1` free sites and one free link to sum, yielding `D^r`.
This gives exactly the first contribution `K w r t^r/2`.

Differentiating a perturbation factor uses its mixed derivative, which
is bounded by `b h` only for the stipulated local native perturbation
family. It has at most `n_0` nearby link labels, costs at most
`exp(lambda R_0/2)` for adding the label to the tree, and leaves
`r-1` free sites. This yields the second contribution in (10).
Both terms are necessary. The derivative of the averaging map has not
been dropped.

The half-integer lattice sum has exponent `lambda/8`: in four
dimensions `|z|_2 >= |z|_1/2`, and the grid spacing is `1/2`.
The stated geometric bound is therefore correct and uniform on the
periodic quotient. The sum from `r=5` of `r t^r` is exactly
`t^5(5-4t)/(1-t)^2`. The tree weight and distant-link consequence also
follow with the displayed factors.

The locality hypotheses require a fixed inner admissibility region,
uniform local two-parameter bundle comparisons, and the prior gapped
inverse estimates. These comparisons do not require the background
bundle to be topologically trivial. They also do not say that every
small operator perturbation has local link dependence. Physical scaling
claims must retain the same perturbation-family hypotheses; I asked for
that explicit wording.

No combinatorial or analytic error was found in the displayed bound
under those inputs. Its fifth-order summability does not control the
four lower determinant degrees, the massless site Pfaffian, the
large-field gauge integral, or the relative topological normalization.
It is a useful new local estimate toward a joint multiscale induction,
not that induction itself.
