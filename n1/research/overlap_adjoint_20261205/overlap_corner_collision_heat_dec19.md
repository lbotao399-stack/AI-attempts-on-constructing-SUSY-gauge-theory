# The collision heat window at the corner-pressure error

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing PRs #646, #647 and #649.

**Status.** The smaller unrestricted pressure error of #649 propagates through
the complete count Fisher estimate and the noisy-gauge observation of #647.
It gives a strictly shorter unresolved heat interval and a stronger uniform
count-information coefficient.  The middle heat energy remains unbounded, so
this does not close the collision gate, C14--C18, the interacting limit or a
score.

## 1. Complete law and the new pressure scale

Keep the full thermal adjoint half overlap, positive Majorana exponent,
original smooth collar, periodic gauge and spatial variables, antiperiodic
time, `N=32*3^i`, `V=N^4`, and `beta/log N` in a fixed compact positive
interval.  At every fixed polynomial strength `0<u<=1`, keep the entire
terminal source and all quartet residues.  Put

\[
 \ell=1+\log\beta,
 \qquad s_c=\ell^{33}\beta^{-3/2},
 \qquad \eta_c=\beta s_c=\ell^{33}\beta^{-1/2}.             \tag{1}
\]

The corner-pressure theorem #649 gives, in the normalization of the actual
strength law, the real second moment and every physical coefficient contour
at logarithmic cost `C_l V s_c`.  In particular the proof of the all-link
Fisher estimate of #647 can be repeated with `s_c`: the collar derivative
bounds are unchanged, the new complex contour supplies its equation (5),
`V s_c` still dominates `sqrt(V)`, and
`D_0=C_l(Vs_c)^2` still exceeds `beta^4`.  Hence

\[
 \sum_X\left(I_X+E_uF_X(u)+E_u\|XA_u\|_{\rm HS}^2\right)
       \le C_l(Vs_c)^4 .                                      \tag{2}
\]

Here `X` runs over every positive link and all three colors.  Common zeros
are assigned their smooth undivided values exactly as in #647.  Equation (2)
uses one power of the complete physical law; it does not insert a probe.

## 2. Conditional plaquette profile at the new scale

Let `E_f=1-Tr(U_f)/2`.  Let `B` be any observation of the same physical
sample with mutual information at most `C_l V s_c`.  This includes the
complete selected count, bounded lists of gauge readings, and the heat
observation below.  Set

\[
 b_f=E_u[\beta E_f\mid B]-3/4.                              \tag{3}
\]

Repeat the real face-profile proof of #647 with

\[
 H=3^{\lfloor(\log_3\beta)/8\rfloor},
 \qquad \beta^{1/8}/3<H\le\beta^{1/8}.                     \tag{4}
\]

The pure tilted profile is unchanged.  Its small conditional readings cost
`C_l V ell^2/H`; the large readings cost `C_l V beta s_c` after the entropy
comparison with the new physical law.  Therefore

\[
 \boxed{\quad
 \sum_fE_u b_f^2
 \le C_lV\left({\ell^2\over H}+\beta s_c\right)
 \le C_l'V\ell^2\beta^{-1/8}.
 \quad}                                                       \tag{5}
\]

The last inequality is uniform for all sufficiently large cutoffs because
`ell^31 beta^(-3/8)` tends to zero.  The exponent `1/8` is the endpoint of
this box proof: its nonlinear Gaussian error requires `H^8<=C beta`.

## 3. Information retained by a heat observation

Observe every original link through the independent `SU(2)` heat kernel at
time `t`, after independent Haar vertex frames as in #647.  Write `Y` for the
observation, `J` for the complete selected count and `z=e^{-3t}`.  Assume the
same absolute lower time as #647 and `z^10<=s_c`; then the mutual information
needed in (5) is at most `C_l V s_c` by the corner-pressure second moment and
the heat-channel entropy comparison.  Neither the Dirac matrix nor a
transported terminal row is evaluated at `Y`.

The predictive-density expansion of #647 has, at each exposed link, a
difference from its count-independent reference bounded by

\[
 C z^4\beta^{-1}\sum_{f\ni e}|b_f|+Cz^5.                   \tag{6}
\]

Squaring, summing the six incident faces and the four appearances of every
face, then using (5), gives

\[
 \boxed{\quad
 I(J;Y)\le C_lV\left(\ell^2\beta^{-17/8}z^8+z^{10}\right),
 \qquad
 v(t)\le {l^2\over2}I(J;Y).
 \quad}                                                       \tag{7}
\]

Here

\[
 v(t)=\operatorname {Var}_u(E_u[J\mid Y]).                  \tag{8}
\]

The term from `beta s_c` in (5) would be
`ell^33 beta^(-5/2) z^8`, which is eventually smaller than the displayed
box term.  The old coefficient was `beta^(-103/50)`; the new coefficient is
`ell^2 beta^(-17/8)`, and their ratio tends to zero.

## 4. Shorter collision window

Let `m_u` be the physical conditional count mean, let

\[
 d(u)=E_um_u,
 \qquad
 \mathcal E(t)=\int q_t\sum_X|Xm(t,Y)|^2\,dY,              \tag{9}
\]

with the complete heat-smoothed density and posterior mean of #647.  Then
exactly

\[
 v'(t)=-2\mathcal E(t),
 \qquad
 E_u\sum_i x_i^2=d(u)-u d'(u)+v(0).                       \tag{10}
\]

Fix `0<delta<2` and set

\[
 t_-=(Vs_c)^{-4}\beta^{-\delta},
 \qquad
 t_+={\log V+2\log\ell-(17/8-\delta)\log\beta\over24}.   \tag{11}
\]

Equation (2) gives `0<=v(0)-v(t_-)<=C_l beta^(-delta)`.  At the upper
time, the first term of (7) is exactly `C_l beta^(-delta)`, while

\[
 Vz^{10}=V^{-1/4}\ell^{-5/2}
          \beta^{(17/8-\delta)5/4}=o(\beta^{-\delta}).     \tag{12}
\]

At this time `z^10<=s_c` for all sufficiently large cutoffs, so the
information hypothesis used in §3 is satisfied.

Thus

\[
 \boxed{\displaystyle
 0\le E_u\sum_i x_i^2-
 \left[d(u)-u d'(u)+2\int_{t_-}^{t_+}\mathcal E(t)\,dt\right]
 \le C_{l,\delta}\beta^{-\delta}.}
                                                                  \tag{13}
\]

For all sufficiently large `beta`, the new `t_+` is smaller than the #647
value because

\[
 t_+^{\rm new}-t_+^{\rm old}
 ={2\log\ell-(13/200)\log\beta\over24}<0.                 \tag{14}
\]

Hence (13) localizes the exact collision to a strictly shorter heat interval.
A fixed strict upper margin below one for its bracket would close the #641
vacancy gate in original massless-vacuum units.

## 5. What remains physical and open

The unresolved quantity is the middle integral in (13), not either discarded
endpoint.  It contains the response of the complete physical count to every
link, including transported rows and the variance of every discarded
conditional mean.  Exact and accidental kernels, thermal resonance, charged
saturation and all image multiplicities remain in `J`, `m_u` and the heat
energy.  The random vertex frames belong only to the observation channel and
do not alter the gauge sample or source.

No charge sector, topology component, source origin or research route is
pooled.

One- or two-loop running can now target the shorter interval, but only with a
uniform complete-law remainder.  A chiral cancellation of a scalar first
variation does not by itself bound the positive energy in (13).  The new
translated scale is `eta_c=ell^33 beta^(-1/2)`, stronger than the prior
`beta^(-3/50)` gain.  Any comparison whose only translated suppression is
`eta_c` would require at least
`eta_c^(-1)=beta^(1/2)/ell^33` cyclic growth to absorb a persistent
fixed-strength noncontact term.  The distinct `eta_c^(4/3)` terminal-transfer
interface of #649 would instead require `eta_c^(-4/3)` growth and is not
replaced by this statement.

No conditional or finite statement above is claimed as the full interacting
limit.  The next supplier is a cutoff-uniform strict bound on the bracket in
(13), or independently the complete tail count of #646.

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_corner_collision_heat_dec19.py
```

The checker verifies the exponent propagation, box-scale constraints, heat
time identities, incidence factors, collision truncation and comparison with
the old window.  It does not evaluate the interacting middle heat energy.

## 7. Independent review

- Technical review: OpenAI `/root/corner_heat_technical`, distinct from the
  author, checked the #649 contour input, repetition of the all-link Fisher
  proof, box endpoint, conditional profile, information exponent, both heat
  endpoints, `z^10` remainder, window difference, collision identity and
  common-zero treatment.  It required the explicit `t>=t_0`, `z^10<=s_c`
  hypotheses, the missing `ell` typesetting and distinct cyclic costs.  All
  corrections were applied; 1,390,498 checks replayed; final pass.
- Scope review: OpenAI `/root/corner_heat_scope`, distinct from the author,
  checked the complete source and original units, observation-only heat
  field, kernels, resonance, charged and image copies, discarded means, no
  pooling, nonduplication of #647/#649 and non-scoring status.  It required an
  explicit no-pooling sentence and qualification of the cyclic-growth
  interface.  Both corrections were applied; final pass.
