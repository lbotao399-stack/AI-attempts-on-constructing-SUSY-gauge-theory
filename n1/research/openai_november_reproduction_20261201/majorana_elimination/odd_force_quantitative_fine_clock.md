# An explicit growing fine-clock window for the native odd force

Work in the signed-microscopic interval of the
[original local inverse theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/local_pfaffian_force.md),
with \(\beta=4\log N\), \(m\ge-d_0(\beta)/2\),
\(|m|\le C/\beta\), and \(d_0^{-1}=O(\beta)\).
This includes zero bare mass and only the stated part of the negative
logarithmic window. Preserving \(Z_m\) and the original AP boundary,
this makes the refinement-first odd force estimate of
[the cubic input](wilson_force_cubic_spectrum.md) quantitative at a
slowly growing range of fine clocks.

## Local inverse comparison with a cutoff column

Place the thermal seam away from a cube of radius \(4L\) in
the fine lattice, \(1\ll L\ll N\), and use the same coordinate
tree frame as the donor. For every bond in this cube the rooted
link loop is filled by \(O(L)\) plaquettes: commute the last bond
successively back through the later coordinate segments, also
for negative coordinate paths. Each plaquette chord has absolute
vacuum mean at most \(C/\sqrt\beta\) by the donor's plaquette
energy estimate, uniformly in the base position. Thus the
absolute vacuum mean of the framed link chord is
\(O(L/\sqrt\beta)\). Only first moments are used, with no
simultaneous small-field event in the cube.

Let \(G_0(z-y)\) be the massless infinite-lattice free Wilson
column for one unit source at \(y\) in the inner cube.
The same near-zero dyadic symbol estimate used for the microscopic
force gives \(\|G_0(z-y)\|\le C(1+|z-y|)^{-3}\).
Truncate it by a cutoff equal to one at distance at most \(L/2\),
zero past \(L\), and with neighbor differences at most \(C/L\).
Its free equation is the original point source plus a shell residual
\(r\) of pointwise norm \(O(L^{-4})\), with
\(\|r\|_1=O(1)\), \(\|r\|_2^2=O(L^{-4})\).
For the shell in the original gauge frame, magnetic heat
domination from the donor gives
\[
 (r,(H_0+d_0)^{-1}r)\le C(L^{-2}+(N^4d_0)^{-1}).
\]
Indeed integrate the semigroup up to \(L^2\) using its \(\ell^2\)
contraction, then from \(L^2\) to infinity using the scalar
\(O((1+s)^{-2}+N^{-4})\) kernel with the shell's \(\ell^1\)
norm and \(e^{-sd_0}\). The good-event accretive factorization
then bounds the shell correction to any one inverse entry by
\(C(L^{-1}+(N^4d_0)^{-1/2})\).

The remaining equation error is \(D_m(U)-D_0\) acting on the
truncated column. Its absolute vacuum mean in \(\ell^1\) is at
most \(C(L/\sqrt\beta+|m|)L\), since the column has
\(\ell^1\) norm at most \(CL\) and the original stencil is
nearest neighbor. The uniform entry bound for \(D_m(U)^{-1}\)
on the good event can therefore be used for this term. Thus for
all \(x,y\) in the inner cube at mutual distance \(\le L/2\)
the good-event mean difference of the original Green entry and
the corresponding free entry is bounded by
\[
 C\big[L^{-1}+(N^4d_0)^{-1/2}
          + L^2/\sqrt\beta+|m|L\big].
\]
The estimates are in one common gauge frame; the spin seam and
\(C^{-1}\) on the covariance retain their original conventions.
Take \(L\) a constant times \(\beta^{1/6}\), giving \(O(\beta^{-1/6})\).

## The odd microscopic series and the original macroscopic lag

Use the exact disjoint-link Haar replacement of the gauge-force
source by \(2Q/\beta\) in the cubic input. It has a fixed number
of bounded transported rows at the two endpoints. On the good
event expand each complete six-row minor by its Pfaffian and use
entrywise telescoping: each factor is uniformly bounded, the
inverse entry error is \(O(\beta^{-1/6})\) in mean, and the
nearby transport factors cost \(O(L/\sqrt{\beta})\) in the same
common frame. On the exceptional set the inherited fixed-degree
local-comass resampling estimate bounds the undivided lost
mass uniformly for this fixed row count, regardless of their
positions; its superpolynomially small \(\varepsilon\) also bounds
the vacuum discrepancy and the sign-normalization loss.
This gives the uniform additive \(O(\beta^{-1/6})\) comparison
of the spin Gram to the free cubic comparison at disjoint lags
\(R\le c\beta^{1/6}\). It is not a relative approximation
throughout that entire interval.

For every fixed \(0<\eta<1/66\), choose \(R=\lfloor\beta^\eta\rfloor\).
The comparison is then relative at both \(R,2R\), since the
original free cubic limit is a positive scalar times
\(R^{-11}\) with \(O(R^{-12})\) error, uniformly in the external
unit spin row. The original positive slab transfer gives log
convexity on the disjoint clocks. Applying it at \(R,2R,N/3\)
yields a lower bound for each genuine reflected cubic spin norm
\(H_N(t)\) of the form
\[
 H_N(N/3)\ \ge\ c_\eta\,\beta^{-11\eta}
                        \exp[-C_\eta N/\beta^\eta] .
\]
This sharpens the **rate statement** from fixed clocks alone
but is still weaker than any polynomial at physical time.
It does not put strength into the \(O(\log N/N)\) band,
establish a common critical massless history, or give a mixed
Ward lower bound. The assumptions on the original signed
microscopic window are essential.
