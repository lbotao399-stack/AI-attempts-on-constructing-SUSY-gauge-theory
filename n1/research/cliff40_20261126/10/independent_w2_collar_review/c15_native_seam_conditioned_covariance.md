# Exact seam-paired C15 normalized covariance on the original law

Use the actual full native positive first-lift law μ, original λ-mass and spatial marked-edge transported staple conventions of c15_native_staple_site_orbit.md and c15_native_center_seam_body_ratio.md. Full original tags are retained. The center seam involution C preserves adjoint spectral readings A,B,M and their combinations. With s the sum of the original 4096 unmarked coarse seam scores at V=I, its true density is r=d(C_*μ)/dμ=exp(−2zs), s(Cx)=−s(x). For every bounded h,
  Eμ[h | seam orbit]={h(x)+r(x)h(Cx)}/{1+r(x)}.
At s=0 the weights are half, and if the two h values agree the conditional operation is identity. Proof: right side is orbit invariant because r(Cx)=1/r(x); for every even test multiply by its average, substitute C in the second part and recover the original integral. One may not replace r with 1. **The raw spatial staple R=|Im(PQ^-1)|² itself is even**, since the marked prediction is spatial and periodic center twist is temporal. Pairing R alone therefore gives no immediate variance reduction; the paired integration matters after taking the true single-site gauge average.

## Compute the nontrivial combined orbit conditional

Let G be the tail site SU(2) action, define G-orbits y, and write Rbar=Eμ[R|G]. C commutes with G, so the true seam RN ratio on the G quotient is
  Ω(y)=Eμ[r|G](y)=exp(−2 z s_out)·Z(z||S'||)/Z(z||S||),
where S=sum of seven incident quaternion likelihood vectors, S' changes the sign of the one incident seam vector, and outside seam score s_out is unchanged on G. This follows by integrating the native tilted density against exp(−2zs); inserting the sign-flipped tilted normalizer is mandatory. Then on combined G-and-seam orbits:
  Rhat(y)=(Rbar(y)+Ω(y)Rbar(Cy))/(1+Ω(y)).
The conditional Rhat is exact by tower. It differs from Rbar on a genuine nonzero-mass neighborhood of the two paired flat controls, since Rbar(U−)>Rbar(U+) and Ω>0; no claim that its **effect on signed covariance** is nonzero. In particular Rbar(Cy) is not generally even despite raw R being C-even: the independent site-average posterior itself has changed. Averaging R under unweighted gauge Haar first instead would incorrectly give 3/4 on every orbit.

For any bounded E invariant under G and C (e.g. E=A or E=Ψ:=B+(A−EμA)(M−EμM)), the exact two-independent-history estimator for Covμ(E,Rbar) is
  Y=(E_1−E_2)(Rbar_1−Rbar_2)/2.
Using Rhat instead retains expectation and gives precise variance reduction, with
  Var(Y)−Var(Yhat)
     = (1/4) E[(E_1−E_2)^2 (v_1+v_2)],
  v=Varμ(Rbar|G,C)= Ω(Rbar−Rbar∘C)^2/(1+Ω)^2.
Proof is conditional independence of the two full outer histories, never their internal tags, then total variance. Overall difference is nonnegative; strictness additionally requires spectral/source variation on the actual law, so flat controls alone do not give strictness. For Ψ with unknown means use the native independent-three-history estimator of the mixed connected term and condition each appearance of R on its own combined orbit; all other readings are orbit even. H=−g Covμ(E,Rhat) with the actual g from the prior soft-staple law. No two-history same-ensemble iid sampler claimed.

## Exact orientation obstruction and the shortest sign gate

The Radon–Nikodym ratio depends only on s. For a C-even E, its conditional distribution given s is identical at s=a and s=−a (disintegrate the exact density over s; the same e^(−2za) cancels from numerator and denominator). Thus Eμ[E|s] is even on symmetric marginal support. A pointwise monotone version on both signed halves must be constant on paired support. The actual flat controls have s=±4096 with identical adjoint spectral data and nearby positive-volume mirrored windows; they show why strict signed seam orientation versus adjoint mark is impossible. They do NOT refute monotonic regression in |s| or in Rhat. In particular after G,C pairing both flat controls are the same combined orbit, so cannot be a claimed opposite-sign empirical pair.

One clean sufficient condition for H<0 is: on the combined orbit law, Eμ[E | Rhat=t] nondecreasing in t, with positive-probability strict ordering on two separated t sets. Then independent-pair covariance is positive; decreasing gives the reverse. If using the fundamental seam instead, let T=|s| (or any genuine invariant statistic on combined orbits, e.g. absolute trace of a temporal winding based at a site away from v). Covμ(E,R)=E[Cov(E,R|T)]+Cov(E[E|T],E[R|T]); aligned monotonicity in T controls only the second term, so a sign for the first or a certified dominance bound is extra necessary. An evenness argument does not establish either. Under pure seam-only orbits R is already even; under combined-orbit version T must also be G invariant, so raw |s| is not a valid statistic on that quotient. No sign or Calendar membership claimed.
