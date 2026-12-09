# B02: compressed soft guard pressure from a local spectral count

Status: draft analytic estimate for the native sharp two-cut guard. No score credit. Retain the original AP Hermitian overlap dilation H, physical positive t proportional to 1/N, orthogonal guard projection Q, and fixed absorber eta >= 0. The exact physical Pfaffian is not replaced.

## Compressed determinant estimate

For a union of spectral slices of |H| let K = I + i eta Q(H+it)^(-1) Pi_sel Q on Ran Q, and L = (1/4) log |det K|. For a new orthogonal slice Pi_j with lower endpoint a_j, set s_j = sqrt(t^2+a_j^2). Then

    4 |Delta L| <= Tr_Q log(I + (eta/s_j) Q Pi_j Q)
                <= (eta/s_j) Tr(Q Pi_j Q).

Indeed Herm K >= I for either selection, so each inverse is a contraction. For B = Pi_j Q, the change is i eta B* T B with ||T|| <= 1/s_j. Multiplicative singular-value inequalities, applied to the exterior powers, give weak log-majorization by the squared singular values of B scaled by eta/s_j. The inverse contraction preserves that bound. Applying x -> log(1+exp(x)) then bounds each determinant ratio, both directions. No componentwise singular-value inequality for B* T B is required.

## A sufficient native one-row criterion

Let Q have rank O(A R), A=N^3, R=O(log N); put lambda proportional to (log N)^(-1/2). Let nu denote a normalized row law, without altering its gauge, Pfaffian or collar factors. Suppose for t <= u <= 2 lambda the actual row has

    E_nu Tr[Q 1_{|H|<=u} Q] <= C A R (u^d + b_N).

Use [0,t] and dyadic annuli up to lambda (shorten the final annulus if necessary). If X is the sum of the nonnegative absolute slice bounds including their factor 1/4, then |L-L_hard| <= X and

    E_nu X <= C eta A R [lambda^(d-1) + b_N/t]   (d>1).

This follows from the geometric sums of s_j^(d-1) and 1/s_j. Hence E_nu X=o(A) when d>3 and R b_N/t=o(1). An atom O(1) in the expected global count under translation invariance corresponds to b_N=O(N^-4), which meets the condition. Whenever the row is invariant under translations that are transitive on sites of the dilation (with the AP sign implemented unitarily), this local hypothesis follows from the same bound per volume for the global spectral count: the diagonal trace over spin/color is then site-independent. This is not asserted for a mixed seam with a pinned cut. Alternatively the identical argument averaged over all translations of Q requires no stationarity at all; the average of translated Q is its spatial-temporal rank fraction times the identity on each internal block on which Q cuts complete sites. A small translation average does not control the original fixed cuts.

The bound controls the **loss** of pressure for such a row: -log E_nu exp(-X) <= E_nu X by Jensen, with no exponential moment needed. The opposite sign is not controlled by this argument. For the physical odds it is necessary to identify the exact row in which the factor is a loss (including which compensator has been incorporated into the base law), and establish the local count for the corresponding fixed-cut measure.

## Flat benchmark and missing step

For flat free/AP including a constant flat temporal toron, spatial Fourier blocks of the full guard have rank O(R); soft modes have |p| <= C lambda and all nonzero spatial p have a uniform low-branch bound c|p|, regardless of the shifted temporal momenta. The zero spatial block uses only the floor t. Grouping directly by p gives O(R[log N + A lambda^3 (1+log(1/lambda))])=o(A) for the pointwise soft determinant difference. This is consistent with the closing native guard gap. It is not yet a bound under the true fixed-cut seam laws or a sign for their full pressure combination. In particular, even translation-invariant thermal-law density information alone would not certify a seam-conditioned estimate.
