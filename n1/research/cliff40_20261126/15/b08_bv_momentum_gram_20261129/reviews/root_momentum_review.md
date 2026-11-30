# Distinct review of the complete momentum Gram and original-current witness

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Reviewed author: ChatGPT, GPT-6 Astra Pro,
`/root/staple_tensor_extension`.
Input PR #234: `241518db6c7078a89101b7c955c6997ca5dba7c6`,
tree `05b46f992853aaa063f029d7cc6b3f994bc1ae9e`.

**Decision:** accept the complete equal-momentum representation and
the original-current nonvanishing theorem in every momentum sector,
with the stated distinction between a positive pointwise witness and
an integrated quantitative margin. The actual ordered boundary/current
comparison and the original tuning criterion remain open. New credit
is zero. This is a distinct internal AI analytic review and exact
arithmetic replay, not external human refereeing or formal verification.

## Complete operator and momentum calculation

I checked the two ordered legs against PR #234 sewing equations
(8), (12), (13), and (14). The first-argument residual is skew
adjoint; converting the second-argument derivative in the original
kernel produces the same operator sign for both ordered legs. Each
leg retains both endpoint links, both character-boundary coefficients,
the original full normalized fermion map, and its two adjacent density
factors. The spatial sum is taken before the square.

The translation selection rule is equality of initial and final
momentum. Every common momentum remains in the complete transfer
eigenbasis. The three-by-three matrix contains the actual current,
the first boundary leg and the second boundary leg. Its four boundary
entries sum to the full boundary square. Its current-boundary entries
remain signed complex quantities until the complete Hermitian pairing.
The two arc powers have the original values `t-2` and `N-t-2`.

The matrix element of the spatial sum is `N^3` times the site-zero
element with equal momenta. Squaring it gives `N^6`; the equivalent
displacement representation has one `N^3` from translating each pair
and the full displacement sum. The physical denominator remains
`N^3 Z_N c_2(t)`. There is no missing factor of volume and no
identification of the state momentum with zero.

The complete four-spinor adjoint exchanges the ordered legs. At
`t=N/3`, it relates a leg norm to the other leg at the exchanged
cut. It does not equate their norms at the same asymmetric cut.
The current-first-leg mixed entry at the exchanged cut is the
complex conjugate of the current-second-leg entry at the original
cut. The independent replay checks these statements with complete
noncommuting source matrices and powers 10 and 22.

## Original-field polynomial witness

The original two nonidentity links are unitary with determinant one.
Direct two-by-two multiplication gives their oriented plaquette
holonomy `(63 I - 16 i sigma_3)/65`. The full orbit contains the
traces `63/65`, `3/5`, `5/13`, and `1` with the multiplicities in
the author's proof. There are seven nonidentity plaquettes over all
three spatial orientations, and their exact full action divided by
beta is

\[
\frac2{65}+3\frac25+3\frac8{13}=\frac{40}{13}.
\]

I independently differentiated the four oriented plaquette factors
on both sides with every original generator `-i sigma_j/2`. The
complete eight derivative slots, each with three colors, have total
square

\[
8\frac{64}{4225}=\frac{512}{4225}
=2\left[1-\left(\frac{63}{65}\right)^2\right].
\]

These particular field evaluations are tests of the full original
operator; they do not restrict the gauge measure, remove a color,
or substitute a background for the physical current.

The degree-six polynomial and its product with the original
plaquette trace vanish to second order at all other orbit values.
Thus the entire first-order middle expression annihilates their
values at those other translated fields. This includes the magnetic
multiplier, derivatives of the density and source coefficient, and
every induced cubic contact. Their vanishing on these test vectors
is not deletion from the operator. At the distinguished field the
degree-six value is

\[
\frac{1824^2}{65^6}=\frac{3326976}{75418890625}>0.
\]

The complete commutator is the inherited original current
commutator. Its coefficient `D_i^j f` is real, so the complete
canonical scalar metric applies before any complex Fourier sum is
formed. Twice applying the full density lower bound gives precisely
the factor `exp(-36 N^3)(2591/2592)^(12 N^3)`. The resulting
pointwise witness coefficient is

\[
16\frac{1-(63/65)^2}{1+(63/65)^2}
\left(\frac{1824^2}{65^6}\right)^2
=\frac{2048\,1824^4}{4097\,65^{12}}
=\frac{22668839535771648}{23303773131544105712890625}.
\]

The remaining factors in the proof are the squared full spatial
weight `N^(-320/13)`, `beta_N^(-2)`, and `(m+7)^(-1)`.
The denominator `1+(63/65)^2` follows from Cauchy--Schwarz for
the two entire current columns, with all four output spinors kept.

For each spatial momentum, the complete character sum contains all
translations. At the distinguished field every nonidentity translate
of the entire current image is zero. Its value is therefore the
same nonzero pair of columns for every character. This argument
does not apply a real-coefficient CAR identity to complex Fourier
coefficients. It uses linearity after the real commutator calculation.

## Passage to the actual thermal norm

The two tests have maximum per-link character label seven. The full
positive convolution has a well-defined coefficientwise inverse on
these finite polynomial vectors. Only those finite vectors are
inverted; no bounded inverse on the full Hilbert space is asserted.
The full outer density has a bounded inverse at fixed admissible
`N,m`, and both inversions preserve gauge invariance and momentum.
Injectivity of the remaining full convolution and invertibility of
the outer density carry the nonzero middle-current image to the
original full mark.

Continuity turns its nonzero pointwise value into a nonzero physical
Hilbert vector. The complete transfer is positive, injective and
trace class. Its eigenvectors give a complete basis in each momentum
sector, and all thermal weights there are positive. Consequently
every sector's actual complete-current square is strictly positive.
No claim about distinct transition eigenvalues is needed. In
particular this proves neither strict derivative-Gram positivity
in each individual momentum nor a sectorwise Wronskian.

The resulting boundary/current ratio is exactly the weighted mean
of the complete sector ratios, with positive weights supplied by
these actual current squares. This is a valid representation at the
unchanged normalization. It supplies no numerical upper bound for
those ratios. The pointwise witness does not become a lower thermal
margin without an additional quantitative integration and propagation
estimate.

## Independent arithmetic evidence and remaining scope

The independent program checks the original matrix derivatives,
all required double zeros, the exact witness constant, and the
complete 36-period character difference sums in the cyclotomic
polynomial ring. Its separate six-state algebra fixture contains
all three of its translation momenta, both states in each, all four
spinor outputs, both ordered legs, and every mixed Gram term. The
fixture's complete mixed-leg real part is exactly

\[
-\frac{328991116034460043032742142743948740826146}{104329},
\]

so its nonzero contribution is retained in both the complete square
and the checked weighted-average identity. The full nine Gram
entries are recorded in the replay receipt. This fixture is solely
an independent verification of the algebra; it evaluates no original
interacting Haar integral and is not a reduced physical model.

The author's separate replay verifies the original complete field
at periods 36 and 39 and the declared all-period identities. The
all-momentum physical theorem rests on the analytic proof and its
pinned full-source lemmas, rather than a finite matrix substitution.
Neither replay adds a primary method group or scientific credit.

No one-slice summability is promoted to thermal summability, no
pointwise middle-matrix inverse is promoted to a convolution inverse,
and no weighted cancellation is inferred from unweighted Haar
orthogonality. Full density and Wilson contacts, the original
Pfaffian polynomials, both arcs, independent histories, mass,
coupling and normalization remain. The signed endpoints, determinant
margin and original admissible small-ratio sequence remain unproved.
Ward and the canonical ledger are unchanged.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
