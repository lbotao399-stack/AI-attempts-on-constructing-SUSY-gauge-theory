# Bare equation contacts along the prescribed paths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use the law and notation of [equation §1](overlap_mixed_equation_dec25.md)
through **824df0c0eba9d0b3a7eb8cc137aa9fc0a0b59352**,
[moving (1)–(2)](overlap_division_moving_dec24.md),
blob **b5982635eb9b6684ffd25ef458cc7a617da4b343**,
[conditional (3)](overlap_division_conditional_dec25.md),
blob **4d84092270ce5f5e2ca81398c493a138155552e5**
and [the two-path geometry §1](overlap_spectrum_paths_dec25.md),
blob **91293c030551f52a8dd0dda1db1b60f580dabc15**.
Here $d|\rho_t|=\|T\|\,d\mu/\mathcal Z$ as in
[the Fourier estimate §1](overlap_division_fourier_dec25.md).

## 1. A single root

For a single cell or a ray from a fixed anchor use
coordinate-monotone paths on the common lift of the
two-path geometry. The spans are at most half the
period. Fix the paths, weights and spin-color data
before sampling links or tags. Take one transported
datum per
site $u$ in this set, of norm at most one before
multiplying by a complex weight $c_u$ with
$\sum_{u\ {\rm sites}}|c_u|^2\le1$.
Use these data for $v$ in $e=a^{-1/2}v^T C^{-1}B_t^T$.
The signed adjoint transport back to the root acts
on the color of the microscopic field.
We prove
$$
                  \int\|e\|^2\,d|\rho_t|\le C_d a^{7/2}.             \tag{1}
$$

For a unit datum at $u$ the absolute column sum of
$B_t$ on each of the twelve coordinates at $u$ costs
at most $C_d a^{12/5}$ by moving (1), since
$L^t\le(\log y)^{1/8}$ and $5/2-1/100>12/5$.
On fixing all later links and the reference choices,
the dependence of this column on the fine links is
confined to the first-step windows meeting $u$,
of fixed radius $C_L$. This follows also directly
from the raw tree formula of
[integrand §1](overlap_occupied_integrand_dec24.md).
The first output and its tags are fixed in this
assertion. Differentiating the ket still requires
the full moving estimate.

Set $D_*=\lceil a^{-1/20}\rceil$.
Expand the square of the output norm. For endpoint
distance at most $100D_*$ the contribution is at most
$$
               C_d K_t' a^{-1+24/5}D_*^4.
$$
Here $K_t'=\exp(C(1+x_t+w_0)V_t)$ may increase by
a fixed factor in its exponent. We used
$2|c_u c_{u'}|\le |c_u|^2+|c_{u'}|^2$ and counted
possible neighbors. This includes one-site data.

For two more distant endpoints use the stretch
between $D_*$ and $2D_*$ steps back on the longer
path. By the two-path geometry it misses the other
path and both $C_L$ windows with a margin much larger
than $30a^{-1/100}$. The length contains
$$
              b'=\left\lceil
                  400\log(1/a)/\log y\right\rceil
$$
segments with the spacings in conditional §3.
Use the complete-line evaluation on $T$ to
represent its norm in $d|\rho_t|$ by
[variation (2)](overlap_division_variation_dec24.md).
Conditional (3) applies with **zero** extra slots,
since all the microscopic endpoint dependence of
the two column factors lies outside the selections.
Their products summed over the common output index
are bounded by $C_d a^{24/5}$, after separating
the bounded number of path matrix entries.
This sum can be made in the multiplier, which is
fixed under changes of the selected variables.
Along the stretch just one adjoint matrix traverses
the selected links. The resulting signed integral
has the gain $y^{-b'/32}\le a^{8}$, with the norm
$2^{3V_t}$ of the reading absorbed into $K_t'$.
Thus the distant part of the square costs at most
$$
            C_d K_t' a^{-1+24/5} a^8(d/a)^4
$$
by the counting Cauchy–Schwarz inequality.
Both estimates prove (1) since
$-1+24/5-1/5=18/5>7/2$ and the volume factors
obey [moments §1](overlap_spectrum_moments_dec25.md).
No assertion of cancellation for a path multiplied
by an arbitrary function of its own selected links
was used.

## 2. All elementary tags

Use all tree levels and weights of
[profiles (2)](overlap_division_profiles_dec24.md).
Within a width the cross term between distinct
roots in the integrated squared norm vanishes.
Indeed rotate the full history by independent
microscopic site gauges. Every output action
cancels against its paired output index, including
at a root of an auxiliary cell. Endpoint rotations
cancel by transmission and the remaining adjoint
at an unmatched measured root has Haar mean zero.
The measure $|\rho_t|$ is invariant. Thus (1)
at that width costs its displayed bound times
the sum of squared weights at the roots.
Sum across widths by Cauchy–Schwarz in their
number, at most $C(1+\log(d/a))$. This includes
the original noisy rows on their equation side
and the two other prescribed path rules.
The ray weights $a^2$ on a fixed box have
bounded counting norm. A finite number of
anchors just costs a fixed factor. In particular
$$
 \int\|e\|^2\,d|\rho_t|\le C_d a^{17/5},\qquad
 \frac1{\mathcal Z}\int\|(e\zeta)T\|\,d\mu
                          \le C_d a^{3/2}.                          \tag{2}
$$
The second estimate uses $\|(e\zeta)T\|\le\|e\|\|T\|$
and $\int d|\rho_t|\le K_t'$.
Together with [local (4)](overlap_mixed_local_dec25.md)
this controls one contact of **each** of the elementary
equation types in [contacts §1](overlap_spectrum_contacts_dec25.md).
For the local types it is important that the last
inequality used here is not needed in the opposite
direction.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
