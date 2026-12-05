# Independent review of the complete mass-frame kinetic domain

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/analytic_bridge`.
This is an AI mathematical review, not a human approval.

**Decision: accept the stated one-link theorem and its stated scope.**
The original two-arc Ward sign and every score gate remain open.

Reviewed exact files:

- `full_mass_frame_kinetic_domain.md`, SHA-256
  `9e31d152c2324e043c9fc466d1bd082fe90b8718682b65a6ebe13233e5932634`.
- `check_full_mass_frame_kinetic_domain.py`, SHA-256
  `465b82d1108c6e2b2bc7f7e3fb18d67e220096df9f7f727b4047199bae37b4e9`.

The instruction input is main
`35deed1870084fb8284d09dd254b9b13c4f57685`; the physical source and
corrected source-plane input remain
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`. The latter correction is
`reader_slope_20261202/native_reader_frame_correction.md`, rather than
the superseded mixed filled-state calculation in the earlier coercivity
manuscript. I independently replayed the checker: **1546 exact assertions
passed**. That replay is not a gauge integral or an all-period Ward-sign
calculation.

## Independent calculation

1. In the original matrix (2), varying one spatial link changes precisely
   the two mutually adjoint off-diagonal blocks with coefficient `-1/2`.
   Ordered Haar derivatives remain products of norm-one adjoint generators
   and the adjoint link. Differentiation commutes with matrix adjunction,
   even when the different Haar derivatives do not commute. The resulting
   two-block matrix has norm at most `1/2`; the manuscript's norm-one bound
   is therefore conservative and independent of the spatial volume.

2. The integral for the full inverse square root is norm convergent for
   `m>-1`. Repeated differentiation of the inverse produces ordered
   nonempty blocks. For six derivatives their multiplicities, before the
   resolvent integral, are `1, 62, 540, 1560, 1800, 720`. Multiplication by
   `binomial(2k,k)/4^k` gives exactly the six coefficients in (6). At
   `m=-1/2`, the resulting factor is `32839 sqrt(2)`. Expanding the third
   power of the complete Haar Laplacian produces 27 ordered terms, so
   `886653 sqrt(2)` in (7) follows without any commutation assumption.

3. The lower Bessel sum in (8) has at least `j` indices at least `j`;
   concavity of `arsinh` gives the displayed factor `j/2`. For `j>=1/2`,
   both bounds `2j+2s <= (2s+1)2j` and
   `2j+2s+1 <= (2s+2)2j` are valid. They give (9), while the case `j=0`
   is covered separately by the exact sum
   `sum_(nu=1)^(2s) (nu+1)/beta = s(2s+3)/beta`.
   The right-Haar product rule adds the complete spin generators; all
   tensor-product spins are retained. Their largest convolution logarithm
   is the one at `j+s`. This proves (10) on the full finite-representation
   core, and then on the closed form domain. A scalar matrix entry inherits
   the same upper bound by inserting one full input column and retaining
   the nonnegative full sum of output-row forms. No factor depending on
   the one-particle dimension is introduced.

4. The Fourier coefficients are full one-particle operators depending on
   the remaining links. They are constant with respect to the varied link
   and therefore commute with its kinetic logarithm. Three integrations
   by parts give (11). The complete inversion factor and the number of
   scalar matrix entries are respectively `2s+1` and `(2s+1)^2`; hence
   their product is `(2s+1)^3`, as used in (12). Both the operator series
   and the logarithmic-form series converge absolutely in their respective
   norms. Operator-norm convergence identifies the full sum with the
   original inverse square root; closedness of the kinetic form identifies
   its form-domain action. These arguments are uniform in the exterior
   links and remain valid after their original integration.

5. The corrected second numerator is
   `s(2s+3)=ell(ell+3)/2`. The previous denominator `4` was wrong and
   is not used in the reviewed bytes. Direct squaring gives

   \[
   \left[\frac{3(2\ell+3)}8\right]^2
      -\frac{\ell(\ell+3)}2
   =\frac{4\ell^2+12\ell+81}{64}>0.
   \]

   Together with (13), this bounds the entire second series by
   `72 sum_(ell>=1) 1/[ell(ell+1)]=72`. The corresponding first bound
   is 192. Thus the coefficients are exactly
   `1+192*886653=170237377` and `72*886653=63839016`.
   The corrected checker includes an explicit negative control detecting
   the former factor-two mistake at the first nontrivial spin.

6. Applying (14) to the three full scalar clover daughters and using the
   complete four-leaf bound gives (16). Squaring with the elementary
   inequality for two nonnegative terms gives exactly

   \[
   25\cdot170237377^2\langle-\log(K_e/\lambda_0)\rangle
    +\frac{5\cdot170237377^2+16\cdot63839016^2}{\beta}.
   \]

   The pointwise lower metric is `B_(-1/2)^(-1) >= 2I/13`.
   Combining it with the complete-clover uncertainty lower bound proves
   (18). Spectral Jensen for the full three-color family then proves (19):
   the function consisting of its squared norm times the exponential of
   minus its energy divided by that norm is increasing in the squared
   norm and decreasing in the energy. The simultaneous lower norm and
   upper energy bounds therefore have the required directions.

## Scope and independence

I did not derive the mass-frame theorem or its checker. I authored the
imported complete-clover uncertainty theorem; that input has a separately
signed independent review by `/root/majorana`. I also independently reviewed
the earlier one-link clover smoothing theorem. This review checks the new
inverse-square-root resolvent/Fourier argument and its exact composition
with those inputs; it is not an independent reauthorship claim for them.

The theorem acts on the original open one-particle coefficient leg.
Tensoring an original source-plane column with a fixed unit vector in that
space preserves the moment and proves the stated coefficient-leg
application. It does not identify that tensor with the contracted physical
magnetic CAR mark. The theorem also does not control the nonlinear Fock
operator `Gamma(B_m^(-1/2))`, change the original polar frame, or commute a
source through either thermal arc. These distinctions are explicit in the
reviewed manuscript. No score, completed gate, field restriction, omitted
source contact, or change of the original Pfaffian normalization follows
from this bounded result.
