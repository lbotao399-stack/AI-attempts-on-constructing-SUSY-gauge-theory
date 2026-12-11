# R145 addendum: whole-space basic heat approximation at the actual long clocks

Original D06 **Issue #300**, evidence **PR #303**, same strictly subpole smooth positive Wilson–Majorana representative, input d2d303c6a2fec476e739babbf374805c341b3406. Native OpenAI Dot Astra geometric referee authored this addendum after independent mathematical review; cross-review by the distinct Cartan author and root. This uses the full unanchored actual group action before restriction to a true spatial character. It is a statement about the ordinary stochastic heat, not physical OS evolution or interacting Spin(4) recovery.

Use the notation and proof of cartan_geometry_ref145.md §§1–4 and cartan_horizontal145.md. In particular Hα=H₁+A B*B, A=β+R²(1+logβ)²≫β²; H_b is the genuine compact Hodge form restricted to G-invariant horizontal one-forms. Let i be isometric inclusion of its L² Hilbert space in the full L² one-forms selected here (all or a true translation character). Its true adjoint i* is horizontal projection composed with Haar averaging over G, **not** just horizontal projection on arbitrary noninvariant input. The two operations commute. Write U(T)=exp(−T Hα), V(T)=exp(−T H_b), Π=1_[0,λ](Hα), where 0<λ is below the volume-uniform charged-sector gap and ≤1. In these estimates sp is smaller than each fixed negative power of N uniformly in the stated strict masses.

The earlier mixed-domain estimate controls ||V(T) i*Π−i*U(T)Π||≤Cβ²/A+sp√T. Since the low band and its true heat are invariant, the missing orthogonal component on that band is just Q. Its operator norm obeys
  ||(1−ii*) U(T)Π|| ≤ C β^(3/2)/A min(√λ,C T^(-1/2)) + sp ,
by the improved L² vertical estimate applied to U(T)Π. This compares U(T)Π against i V(T)i*Π in the **whole** one-form norm. No such low-band argument alone applies to arbitrary initial data.

There is a reverse high-energy bound WITHOUT an estimate of H_b acting strongly on projected one-forms. The exact form inclusion is
  i(D(h_b)) ⊂ D(hα),    ||Hα^(1/2) i w||² = hα(iw) = h_b(w),
since B i w=0 and both use the same compact weighted Hodge quadratic form. For every initial b of the full basic Hilbert space, spectral calculus therefore yields
  ||(1−Π)i V(T)b|| ≤ λ^(-1/2)||Hα^(1/2)i V(T)b||
                  = λ^(-1/2)||H_b^(1/2)V(T)b|| ≤ (2e Tλ)^(-1/2)||b||.
Taking the adjoint gives ||i V(T)i*(1−Π)||≤(2e Tλ)^(-1/2); the direct high part of U(T) is bounded by exp(−Tλ). Splitting the original domain into Π and its complement and summing, for all T>0,
  ||U(T)−i V(T)i*|| ≤ C β²/A + sp(1+√T)
      + C β^(3/2)/A min(√λ, T^(-1/2)) + (2e Tλ)^(-1/2) + exp(−Tλ).    (1)
This is the operator norm on **all** original inputs, and the readout is in the full space as well. No assumption of any gap inside the neutral sector.

The R144 weighted-subspace pin estimates, including rare inverse tails and domain membership in weighted_vertical_band144.md (4)–(9), are uniform for every 0≤λ≤1; none needs λ shrinking as a power of a. Choose once and for all λ=λ₀>0 below the charged gap and ≤1. In particular, for T≥1,
  ||U(T)−i V(T)i*|| ≤ C(β²/A + T^(-1/2)) + sp(1+√T).                 (2)
This gives o(1) uniformly along divergent polynomial clocks in both original R142 schedules, including the earlier time s. For example t=1 does NOT give an o(1) statement from (2); at t=0 the projection ii* differs from the full identity. If one instead insists on the physical R142 λ*, the earlier sλ* tends to infinity on each schedule as explicitly verified in hodge_retardation142.md §3 (blob daf888b3ba1020593972701fba2d806780c8cb51); (1) then also vanishes. Uniform on mass means separate true compact Hilbert spaces at their strict masses; not a mass-averaged generator.

The genuine unrestricted late-time stochastic approximation is stronger than the low-data statement alone. It is nevertheless only an *absolute ordinary heat operator norm*. Neither (1) nor (2) says the error survives multiplication by the large Taylor/twist or physical source normalizations in the unresolved quartic. No replacement of the R142 high Schur/state retardation readouts, proof of a small signed shear difference, ultraviolet reentry, tuned graded spacetime hierarchy, D10, or credit.
