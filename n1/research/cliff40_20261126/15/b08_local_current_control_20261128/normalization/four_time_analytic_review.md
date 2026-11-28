# Distinct analytic review of the original selfcorrelation certificate

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author: `/root/normalization`. Input: 201720ebb3bd51c92b7aa53740ef96082a27a7e5.

**Decision: accept the new inequalities and sufficient search-domain
certificate at their stated scope. No B08.2.2.2 completion is established.**
This is a distinct internal AI analytic review, not external human review
or formal verification. The reviewer did not author the moment inequalities.

The imported full-current source theorem gives the complete thermal spectral
coefficients with `b_j>=|a_j|` and the original centered-difference factor
`sinh(E_j)`. Its positive pair formula bounds the original Wronskian below
by the sum of `b_i b_j (sinh E_j-sinh E_i) sinh[(N/6)(E_j-E_i)]` over distinct
occupied absolute energies. This is a lower estimate on the full identity;
it does not define a restricted field theory or remove source coefficients.

For `12|N`, the square bracket in equation (2) is exactly the variance of
`cosh(NE/12)` under the complete positive spectral weights. The second
moment uses `2 cosh^2 u=1+cosh(2u)`. For a pair of unequal energies,
the difference of the two cosines is at most
`(N/12)(E_j-E_i) cosh(NE_j/12)`. The positive Wronskian pair factor is at
least `(N/6)(E_j-E_i)^2`. Their ratio gives exactly `N/24` in equation (7).
The fourth moment uses `8 cosh^4 u=cosh(4u)+4cosh(2u)+3`, yielding `N/192`
in the complete Cauchy--Schwarz denominator. Equation (2)'s constant is
therefore exactly `192/N`, with no lost factor of two.

Every readout in that formula is an original normalized selfcorrelation at
an integer time. Positivity of these denominator readouts follows from the
explicitly pinned full physical faithfulness input. The variance is strictly
positive precisely when at least two distinct absolute energies carry
positive source weight. A saturated single-energy source correctly gives
a zero certificate; no uniform exclusion of that case has been proved.

For an odd period, the symmetric pair around `floor(N/2)` has weight
`b_j cosh[(N/2-floor(N/2))E_j]`. The braces in (8a) are four times that
weighted variance. Cauchy--Schwarz squares this extra weight in its second
factor. Since the offset is zero or one half, both resulting moments are
bounded by the two original denominator readouts in (8a). The exact factor
is `N/[96 floor(N/12)^2]`. The earliest time is at least `N/6-3/2`, hence at
least four under the stated integer conditions. All other times remain
within the admissible two-step source range. There is no insertion at a
half-integer time and no replacement of the original `N/3` determinant.

The original two-readout Ward identity is imported, not counted as new.
Its vector triangle inequality gives equation (10). Substituting the new
Wronskian lower bound and imposing equation (11) produces equation (12)
without dividing by the unknown Ward determinant. The derivative norm
cannot vanish when that Wronskian bound is strict. At an exact numerator
zero, removal of the error term doubles the displayed constant as stated.
Every product consists of independently integrated original amplitudes.

The physical scaling check is exact: scaling each selfcorrelation by
`N^4/g^2` makes the fraction in (2) contribute `g^4/N^8`; its prefactor
then gives `g^4/N^9`. This establishes that the certificate introduces no
additional algebraic power loss. It does not establish any positive
scaled shape margin or electric-response margin on the tuning domain.

The reviewer ran
`python3 -I -B continuation40p33/normalization/verify_four_time_conditioning.py --check`.
All **48 grouped exact checks** passed with the frozen certificate unchanged.
They include the imported source pins, symbolic identities, odd-period
fixtures and complete auxiliary thermal trace controls. The fixtures are
not evaluations of the actual interacting Wilson integral.

The failed unaveraged-kernel Sylvester inference is correctly excluded:
equality on the physical space does not identify an unaveraged gauge kernel.
Neither that argument nor genericity supplies the missing physical lower
scale. Original mass tuning, trajectory closure and all score records remain
unchanged. The adjacent snapshot pins this review and the accepted artifacts.
