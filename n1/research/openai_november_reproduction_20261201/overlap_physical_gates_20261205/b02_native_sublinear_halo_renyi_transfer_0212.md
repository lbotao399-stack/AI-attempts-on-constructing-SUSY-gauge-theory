# B02: sublinear-halo moment transfer for the soft guard loss

Analytic reduction only. Work one positive heavy seam row at a time with the original AP, Pfaffian, Wilson and strict collar law. Let A=N³, V=N⁴, rank Q=O(AR), R=O(log N), t comparable to N^(-1), and absorber eta bounded. Keep t at the physical scale.

Split the guard's soft spectral contribution at s*=N^(-alpha), 1/4<alpha<1/2. The compressed determinant estimate charges the entire ultralow band at most

    (1/4) rank 1_{|H|<=s*} log(1+eta/t).

Consequently only E rank = o(A/log N) is required at this one scale; no seam-local information or inverse at wavelength N is needed for this band. A global fourth-power estimate at s* would be sufficient, but is not assumed as a proved result.

For each dyadic s between s* and lambda comparable to beta^(-1/2), use

    Y_s = Tr(Q exp(-H²/s²) Q)/(AR),   0 <= Y_s <= C.

The low spectral projector at scale s is bounded by e exp(-H²/s²). Hence the averaged soft determinant cost above s* divided by A is bounded by C eta R sum_s (E Y_s)/s, with constant rescalings of the final bin allowed.

## Observable locality

Take W_s=C_K log N/s. For two admitted completions of the same gauge-link halo of this width (same AP convention), their Y_s values differ by O(N^(-K)). Indeed the overlap sign comes from a finite-range Wilson kernel with uniform gap. Contour resolvents, conjugated by small exponential distance weights, give exponentially small compression of H-H' on the inner half of the common halo. Use Duhamel for exp(iuH)-exp(iuH'), splitting H-H' into inner-inner and terms with at least one outer leg. The latter are bounded by exponential spatial decay times exp(C|u|), via the corresponding conjugation of H and H'. Thus the Q-compressed difference is O(W_s exp(-cW_s)) for |u|<=c' W_s; use norm <=2 above this. Fourier integration against the exact Gaussian exp(-s²u²/4) produces error O((1+W_s)exp(-cW_s)+exp(-c(sW_s)²)). Multiply by rank Q and divide by AR. The widest halo is O(N^alpha log N)=o(N).

## A sufficient L^p marginal criterion

Let mu be the true normalized heavy row and nu a comparison law at the same AP/collar convention. Suppose its reference moment obeys E_nu Y_s <= C (s^4+V^(-1)). The requisite regularity can be restricted to this halo: let h_s be the density of the true halo marginal relative to the comparison halo marginal. If for fixed p>4 its L^p norm is bounded by L_N uniformly over s, Hölder and boundedness give

    E_mu Y_s <= C L_N (s^4+V^(-1))^(1-1/p) + O(N^(-K)).

To see this without comparing exterior laws, take the reference conditional mean of Y_s given the halo. It is between 0 and C and differs from the true conditional mean by at most the deterministic completion oscillation. Its first moment is the reference first moment and its higher moment is at most C^(q-1) times the first moment, q=p/(p-1). This proves the inequality. It requires no absolute continuity of full four-dimensional histories.

Here s^4 dominates V^(-1). Consequently the expected cost per area above s* is O(R L_N lambda^(3-4/p))+o(1), or O(L_N beta^(-(1-4/p)/2))+o(1). Thus L_N=o(beta^((1-4/p)/2)) is sufficient, and in particular uniformly bounded L^p works. If a stronger reference tail estimate becomes available, replace the bounded-variable interpolation with its true L^q moment. Fixed-cut translation covariance alone does not imply this marginal condition.

Combining with the separate ultralow rank condition controls only the one-sided pressure loss: for a nonnegative absolute cost X, -log E_mu exp(-X)<=E_mu X=o(A). Establish the density bound for the exact heavy row that absorbs the loss and the single native ultralow rank bound before using this in physical odds. Neither is proved here. This estimate also makes no claim about the full signed odds or score.
