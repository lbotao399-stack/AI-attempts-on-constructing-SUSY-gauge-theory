# X3: sum rules for separated chiral insertion coefficients

This note relates the two positive native coefficients of the [crossed cubic](x3_complete_crossed_low_band_two_partition_coefficients_0842.md) to a mixed susceptibility retaining one fixed marked site. All integrals use the original Wilson, smooth-collar, massless AP Pfaffian measure. It is an exact relation, not a bound on the susceptibility.

Let P_x include the full spin/color space of chirality χ at x, P_y the opposite chirality at site y, and P_- = Σ_y P_y the diffuse opposite-chirality identity. Use the same rounded F_s and insertion D_T as the previous notes. Denote by L_i(x,y) the normalized [a^i b^i] coefficient for T=F_s(a P_x+b P_y)F_s and by G_i(x) its semi-diffuse analogue for T=F_s(a P_x+b P_-)F_s. For any finite cutoff, finite L_i and G_i follow from analyticity in a,b near zero and compactness of the underlying Wilson collar. Then
  Σ_y L_1(x,y) = G_1(x),       Σ_y L_2(x,y) ≤ G_2(x).
Both statements hold sector by sector for contributions to the original bare gauge integral (and already pointwise after including the appropriate Pfaffian factor). They allow arbitrary separated-site subsets, with no independence assumption.

## Regular part

Put A_x=P_x F_s(D⁻¹−I)F_s P_- and A_xy=A_x P_y. By charge compatibility, one can work with quaternionic coordinates on the two chiral spaces; if the block is anti-intertwining with the antiunitary convention, multiply it by a unit phase first. This preserves all singular values.

Coefficient one is its squared quaternionic Hilbert–Schmidt norm, half of the complex squared norm. It is additive over the orthogonal domain decomposition Σ_y P_y=P_-. Coefficient two is the degree-two elementary symmetric polynomial of the squared quaternionic singular values. In an orthonormal quaternionic column basis it equals the sum, over distinct unordered columns u,v, of
  ||u||² ||v||² − |<u,v>|² .
To verify this without a quaternionic determinant convention: compute e₂ from half-complex traces, i.e. the quaternionic trace of the Hermitian squared singular matrix and of its square; subtract the diagonal terms. Choose this column basis as a disjoint union of bases of P_y. Each L₂ summand uses the pairs entirely within its own P_y. All missing pairs have nonnegative Gram area, so the sum is bounded by G₂.

## Singular part

Only balanced chiral kernel dimensions contribute to the diagonal powers. Write p_red for the positive reduced Pfaffian magnitude. For a neutral (2,2) kernel, each chiral kernel is one quaternionic line. The compression Q_- P_y Q_- restricts to a nonnegative quaternionic scalar w_y on that line. Its complex determinant square root is exactly w_y and Σ_y w_y=1. The left zero-mode volume w_x is fixed. Thus the coefficient-one singular density Σ_y p_red w_x w_y is exactly the diffuse coefficient p_red w_x.

For coefficient two at the same neutral (2,2) stratum, the Schur-projected left map M_x is independent of y, and the right map in the diffuse packet is M_-=R F_s P_- where R is the complement of the exact kernel. The localized right map is M_- P_y L_y, with L_y the orthogonal projection off that site's right zero-mode row directions. Hence its residual crossed Hilbert–Schmidt norm is at most that with M_-. With the nonnegative weights w_y summing to one, summing the localized coefficient-two contribution gives at most the diffuse one. Deficient zero-mode evaluations simply contribute zero. At a neutral (4,4) kernel, coefficient two is a leading zero-mode volume alone. On the opposite quaternionic two-dimensional kernel the matrices C_y=Q_- P_y Q_- are positive, and sum to I₂. The volume on that kernel is the product of the two quaternionic eigenvalues of C_y, bounded by (tr_H C_y/2)². The nonnegative half traces sum to one, so summing the volumes gives at most one, the diffuse volume. Higher or unbalanced kernels make no contribution to these diagonal coefficients.

## Consequence for many displacements at an unchanged clock

For any finite nonempty collection J of candidate sites y at the same prescribed time relative to x, let bars denote averaging over J. Positivity gives bar L_i≤G_i/|J|. Applying the earlier original crossed-cubic bound and Cauchy–Schwarz over these sites yields an upper bound on the arithmetic mean of the absolute normalized low-band errors,
  C [ sqrt(G_1 H_s/|J|) + G_1/(s|J|) + sqrt(G_1 G_2)/|J| ],
where H_s=1+log(1/s)+(β⁻¹+N⁻⁴)/s⁴ and constants are uniform for bounded endpoint test rows. This can be paired with a benchmark uniform over a permitted spatial window; it does not repair a specific fixed displacement by averaging over unrelated ones. Crucially G_2 retains the x anchor: taking both insertions diffuse would generally leave a much larger disconnected volume-squared coefficient. Obtaining a useful native rate on these single-anchor susceptibilities or actual signed cancellation remains necessary.
