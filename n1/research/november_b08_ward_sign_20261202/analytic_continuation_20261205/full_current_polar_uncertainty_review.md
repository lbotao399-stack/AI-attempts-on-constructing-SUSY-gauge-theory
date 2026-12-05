# Independent review of actual-current polar uncertainty

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/analytic_bridge`.
This is an independent AI mathematical review, not human approval or
formal proof-assistant verification.

**Decision: accept the arbitrary-column polar estimate and the resulting
same-current potential-cut clover and complete magnetic CAR contact bounds.**
The original separated reader and signed Ward endpoint remain open.

Reviewed final bytes:

- `full_current_polar_uncertainty.md`, SHA-256
  `cf879ee44ba037bf216cc7a426dd536f9cd92a067f9574a90dc7577e4c1d8140`.
- `check_full_current_polar_uncertainty.py`, SHA-256
  `80f4e0d58e557357d0723b4362e206bc1d256700ac2d82c41076715f8ca3f5e9`.

The instruction pin is `35deed1870084fb8284d09dd254b9b13c4f57685`.
I checked the actual source-plane and corrected native-reader statements
at `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`, and the published complete
canonical derivative input at `b0488542273b062a47e39808cd66a291639b0c0a`.
The independent final checker replay passes **201 exact assertions**.

## Arbitrary-column polar calculation

The identity `X_h-X=XR=X_hR_h` uses the two full relative orders
in equation (1), not an interchange of those noncommuting matrices.
It gives precisely

\[
S_h(I-U_h^\dagger U)+(I-U_h^\dagger U)S
=S_hR_h-R^\dagger S.
\]

I independently checked the minus sign of the second term and the order
of every factor. Integration of its Sylvester equation gives equation (3).
The common normalization of `S_h` and `S` is legitimate because they are
unitarily conjugate. Both are injective positive bounded operators, so
the endpoint term converges strongly to zero. Their inverses are not
assumed bounded.

The left square function is exactly

\[
\int_0^\infty u\,(S_h/\|S\|)^2
                   e^{-2uS_h/\|S\|}\,du=\frac14 I.
\]

For a normalized scalar spectral value between zero and one, splitting
the right integral at its reciprocal gives a logarithm from the first
interval and at most `exp(-2)/2` from the second. The operator inequality
in (5) therefore holds on its logarithmic form domain. Applying dual
Cauchy--Schwarz with measure `du/u` uses the constant `1/2` from the
left square function, and the original column's logarithmic moment on
the right. No density is commuted through either polar factor.

The contribution from `0<=u<=1` is at most the norm of
`R_h+R^dagger`. Adding the separate term `-R^dagger` gives exactly
the constant three and the coefficient one of the square root in (7).
The same tail estimate proves strong convergence on every column in
the stated form domain. Tensoring with complete Hilbert--Schmidt
spectators leaves the proof unchanged.

## Exact physical placement

The original propagated column contains both full thermal powers and
the complete marked operator. Its squared normalization remains
`N^3 Z_N <Phi,Phi>_t`. The corrected source-plane floor makes this
positive for every nonzero complex electric/magnetic coefficient pair.
The corrected sum of the original left and right transfer moments is
`(16/5)N^3(2640+80 log beta)`. Taking one nonnegative term and then
one half for `S=T^(1/2)` gives exactly (10).

The complete balanced transfer `sqrt(v)L^dagger K sqrt(v)L` is
unitarily equivalent to the original potential-centered presentation.
Its polar partner is the same kinetic presentation to which the
source-plane one-link estimate applies. The transfer, both histories,
every whole source and the Hilbert--Schmidt spectator index must all
be transformed together; the manuscript does so. The kinematic top
norm is unchanged by that unitary equivalence. No equality with the
physical top eigenvalue is assumed.

The one-bond full canonical derivative bound is twelve. Four incident
spatial plaquettes contribute at most `beta` to the derivative of
`log(v)/2`, in the original Haar-generator normalization. Integrating
the complete relative matrix differential equation in both directions
therefore proves (12). Ordinary fixed Haar translations commute with
the entire gauge convolution. The exact identity with the translated
polar unitary at `-h` yields (13), evaluated on the unchanged original
potential column. An individually charged translated column is only
used as a full kinematic norm, not inserted into an unproved physical
thermal trace identity.

## Full clover geometry and contact constants

The first six-shift norm budget is

\[
\sqrt{18/288}=\frac14.
\]

The second is at most

\[
\frac52\cdot2\cdot\frac1{20}=\frac14,
\]

using the actual exponential-increment domain from (14). Their
direct-sum sum therefore has squared norm at most `1/4`.

During review I requested the explicit fixed-left-Haar leaf orientation.
The final manuscript correctly writes the positive leaf after the shift
as right multiplication by
`exp[-h U_j(x) T_b U_j(x)^(-1)]`. All three conjugated directions
form a complete orthonormal set. The summed six-shift clover identities
are invariant under that rotation, so the earlier transported-generator
calculation applies with these constant Haar translations. The three
unvaried leaves remain in the physical clover.

The general clover estimate before inserting a kinetic moment gives
equation (16). With the just-proved squared error `1/4`, its denominator
is exactly `200+288h^2`, proving (17). The complete magnetic CAR square
has the coefficient two before `B_(-1/2)^(-1)`, and the latter is at
least `2I/13`. Summing all `3N^3` clovers consequently gives precisely
`12N^3/[13(200h^(-2)+288)]` in (19). This uses the actual contracted
magnetic row, including all offsite mass-frame matrix entries.

The final volume cancellation in (20)--(21) is also exact:

\[
\sqrt{36^3}=216,\qquad
\frac1{2\cdot36^3}=\frac1{93312},\qquad
\frac{288}{36^3}=\frac1{162}.
\]

Divide (19)'s denominator by `N^3`, bound each positive inverse-volume
term using these three identities, and apply (14). This gives the
displayed bound depending on `beta` alone, with no discarded volume
factor or altered normalization. Along a running coupling, its explicit
`beta` dependence remains.

## Review independence and accepted boundary

I did not derive the arbitrary-column polar square-function estimate or
its checker. I authored the imported clover uncertainty theorem; that
input was independently reviewed by `/root/majorana`. This review checks
the new polar argument, its exact placement on the physical current,
and its composition with that independently reviewed input. The root's
separate contribution to the contact corollary is disclosed by the author.

The new result is a contact expectation in the same normalized full
propagated-current form. A positive contact square is not the original
separated magnetic two-arc reading. No source is commuted through a
thermal arc, no contact is replaced by a product of separately mapped
Grassmann insertions, and no comparison of the two original signed reader
slopes is inferred. The theorem's explicit statement that B08.3.3 and
the original score remain unchanged is mathematically necessary and
correct.
