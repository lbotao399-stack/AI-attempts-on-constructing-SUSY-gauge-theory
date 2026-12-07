# X3: chiral-polarized original cubic and a two-color local mass coefficient

All weights below are the original massless AP overlap, smooth collar and Wilson factors, at their original coupling. The estimates concern an allowed spin polarization of the original onsite epsilon cubic, not a substitute clock. The required native partition derivative is still open.

## The only possible singular contribution is neutral and mixed

Use the three original epsilon legs at x in chirality χ and the three at y=x+R e₄ in chirality −χ. The free forward signal survives: Πχ γ₄ C⁻¹ Π−χᵀ has rank two, so the two spin readings can be chosen with nonzero free forward coefficient. On a regular field the centered inverse B=D⁻¹−I is chiral-odd, while the contact D⁻¹−B=I obeys charge covariance and is color diagonal. Thus all onsite same-chirality contractions at either epsilon vanish before filtering; the original unfiltered source is its crossed color determinant, with the prespecified Grassmann ordering. It is not necessary, or generally correct, to declare each filtered local onsite contact color diagonal in isolation.

The adjoint chiral kernel dimensions qχ,q−χ are both even by charge antiunitarity; untwisted index divisibility by four implies total q in 4Z. The raw six-row term is zero for q≥8. At q=4 with nonzero index, all exact modes have one chirality and there are only three available rows there. The saturated wedge vanishes pointwise. At the remaining neutral mixed type (2,2), exactly two null rows must be taken at each end, and the complementary pair is crossed. Its amplitude is the reduced physical Pfaffian p_red times the two locally projected null wedges contracted with the crossed residual inverse. Its absolute value is bounded by C p_red times the product of the two two-volumes, times the remaining projected inverse norm. On a connected real-analytic gapped component with any invertible field, the singular set is Haar-null; that argument alone does not cover all neutral components.

## An exact new partition derivative isolates the crossed soft matrix

Let P_x=P_{x,χ} and P_y=P_{y,−χ} include all color and both projected spin components at their indicated site. They are mutually orthogonal, commute with chirality, and are charge-compatible. With the same native rounded F=F_s(D†D), put
  T(a,b)=F(aP_x+bP_y)F,    S=(I−T)^(1/2),    D_T=S D S+T.
For 0≤a,b<1/2, D_T has the positive oriented Pfaffian continued through physical δ mass if necessary. The Pfaffian is real analytic in a,b around zero with uniform positive radius; no determinant ratios at a singular D are needed to define its Taylor coefficients. At each fixed cutoff the gauge-space matrices are uniformly bounded and the finite derivatives at zero may be integrated. Define
  L_xy(s) = Z₀⁻¹ [ab] ∫ p(D_T) dμ_gauge,
where [ab] is the coefficient of a b (one derivative in each variable) at zero.

For regular U, set A=P_x F B F P_y; the opposite signed block is −A† and no diagonal block remains by chirality. The determinant lemma with rectangular compression identifies det(D_T)/detD with the determinant of the two-by-two block matrix having diagonal identities and off-diagonal blocks bA, −aA†. Hence the quotient is det(I+ab AA†). Taking the positive Pfaffian lift gives
  [ab] p(D_T) = (p₀/2) ||A||_HS².
This equality directly checks the factor 1/2, without a normalization convention for quartet eigenvalue lists.

For singular U, let Qχ,Q−χ denote the exact zero projections. Substitute a=t a₀ and b=t b₀ with fixed strictly positive a₀,b₀ and use the zero-mode Schur formula from the mixed singular wedge note. The leading order t^(q/2) equals
  p_red t^(q/2) a₀^(qχ/2)b₀^(q−χ/2)
  × sqrt(det[Qχ P_x Qχ | kerχ]) sqrt(det[Q−χ P_y Q−χ | ker−χ]),
with unit determinant for a trivial kernel. If a restricted projection is singular, an exact zero vector is annihilated by T and the whole inserted Pfaffian vanishes identically. The residual determinant tends to one as t→0. Comparing homogeneous quadratic coefficients for all a₀,b₀>0 now gives zero [ab] at pure charged q=4 or any q≥8, and the stated product of nonnegative volumes precisely at neutral mixed q=4. In particular
  L_xy(s) = (1/2) E₀||P_x F B F P_y||_HS²
    + Z₀⁻¹ ∫_{qχ=q−χ=2} p_red sqrt(det[Qχ P_x Qχ]) sqrt(det[Q−χ P_y Q−χ]) dμ_gauge ≥0.
The omitted kernel restriction notation on the last line is as above. This is one exact positive coefficient in the ambient phase measure, with two endpoints and no charged-sector leakage, and can be much smaller than the whole one-parameter insertion excess. It controls the original regular one-soft crossed contribution after Cauchy–Schwarz against the native hard moments. It also controls the neutral singular contribution when the residual crossed covariance is on the hard window, with a factor at most C/s. It gives no automatic bound for terms with two or three soft cross factors or for an unfiltered soft residual on neutral singular configurations.

This isolates a new observable for actual partition estimates, not a score or a closure of the ambient X3 gate. The source selection and exact chirality decoupling were independently developed in the X3 lane.
