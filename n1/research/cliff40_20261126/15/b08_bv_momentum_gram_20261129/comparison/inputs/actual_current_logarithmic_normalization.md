# Actual complete-current normalization at logarithmic coupling

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Original Wilson–Majorana B08.3; task `cliff40-15`, Issue 149.
Input commit `a539cdbd386742764ec36ba1e963eb8bededdca7`, complete tree
`b35ef6f10718326a06236506beaf14146032525e`.

**Complete author submission for distinct review; no scoring claim.** This manuscript supplies
the density absorption, interpolation and propagation steps combining
the new complete middle-current anchor with the complete fractional
smoothing upper bound. Its companion theorems require their own frozen
proofs and distinct reviews. All constants below are deliberately
explicit; no optimization is asserted.

Every original gauge link, fermion occupation, spinor output, spatial
site and thermal image remains. The full current is the original
electric plus magnetic current. No actual numerator sign, admissible
tuned mass, or full interacting `N=36` integral is asserted here.

## 1. Exact canonical operators and the two imported new bounds

Use the original `3|N`, `N>=36`, `t=N/3`,
`|m|<=1/2592`. In this proof `beta>=4`; every prescribed fixed positive
`K_0` family eventually lies in this range. The complete canonical
potential-centered transfer and its full two-step marked current are

\[
\begin{aligned}
T&=(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2},\\
T_{\chi_a}
&=(vF_m^{\rm can})^{1/2}K
\left[vF_m^{\rm can}\!\left[\sum_x\chi_a^B(x)\right]
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}\right]
K(vF_m^{\rm can})^{1/2}.
\end{aligned}
\tag{1}
\]

Here the original endpoint derivative is `D_i^j=L_(x,i)^j+
R_(x-e_i,i)^j`. Its two terms act on the distinct outgoing and
incoming links. The braces retain both ordered compositions, including
the entire density and source derivative. The canonical normalization
in (1) is exact: `F_m^can=(2 kappa)^(-6N^3)F_kappa`.
It absorbs the outer and middle powers in the original two-step
kernel, not any source-specific or thermal normalization.

The source map, including its different annihilation and creation
orders, and the original physical restriction are inherited from the
pinned source theorem. In particular,

\[
T_{\chi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi_b},
\qquad (-C\gamma_0)^\dagger(-C\gamma_0)=I_4.
\tag{2}
\]

The coherent formulas in (1)–(2) use the original transfer's
temporal-diagonal Clifford frame. A later off-diagonal Clifford frame
is equivalent only after transforming the complete source column and
the coherent dictionary together. The companion anchor's correction
record verifies that full unitary change and preserves the rejected
mixed-frame draft. Its corrected pointwise electric source has
adjoint matrix `+C gamma_0`; the skew Haar derivative restores the
full mark's `-C gamma_0` in (2). No phase is changed in the physical
source or in `c_2`.

The companion complete-current anchor proves, on the **physical**
Hilbert space and with the complete four-row Hilbert–Schmidt norm,

\[
\begin{aligned}
&\left[\sum_a\left\|
K^{1/4096}
\left[vF_m^{\rm can}\!\left[\sum_x\chi_a^B(x)\right]
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}\right]
K^{1/4096}\right\|_2^2\right]^{1/2}\\
&\hspace{20mm}\ge
\exp\{-512N^3[1+\log(1+\beta)]\}.
\end{aligned}
\tag{3}
\]

Its witnesses are the invariant full canonical vacuum multiplied by
the actual complete density, one invariant original plaquette, and
the entire original commutator source. Fractional inverse powers act
on those complete functions. Thus (3) is not inferred from a lower
bound on a larger unphysical space.

The companion complete smoothing upper theorem proves, for every
real `s>=1/8192`,

\[
\begin{aligned}
&\left[\sum_a\left\|
K^{s}
\left[vF_m^{\rm can}\!\left[\sum_x\chi_a^B(x)\right]
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}\right]
K^{s}\right\|_2^2\right]^{1/2}\\
&\hspace{20mm}\le
\exp\{N^3[282+\tfrac{15}{2}\log(1+\beta)]\}\\
&\hspace{20mm}\le
\exp\{512N^3[1+\log(1+\beta)]\}.
\end{aligned}
\tag{4}
\]

The upper bound is first proved on the entire kinematic gauge space
with all `2^(6N^3)` fermion states; it therefore holds on its invariant
physical subspace. The same source and all four rows occur in (3)
and (4). The constants in (3)–(4) are not assumed here without their
companion complete proofs.

The full canonical density, uniformly on the original mass cap, obeys

\[
e^{-24N^3}I\le F_m^{\rm can}
\le e^{18N^3}(m+7)^{6N^3}I\le e^{36N^3}I.
\tag{5}
\]

For the lower bound, both pairing factors and their inverses have
norm at most `exp(9N^3)`. The middle determinant/exterior factor has
each eigenvalue equal to a product of the unoccupied eigenvalues of
`B_m`, so its minimum is at least `(2591/2592)^(6N^3)`.
Since `log(2592/2591)<1`, congruence gives (5). The upper bound uses
the same complete factorization, `m+7<8` and `log 8<3`.
Every occupation is included.

## 2. Absorbing the negative outer spatial densities

The spatial action divided by beta is the original sum
`sum_p[1-tr(U_p)/2]`; the temporal one-step action divided by beta
is `sum_e[1-tr(U_e^(-1)W_e)/2]`. The following exact inequality uses
those complete sums:

\[
\begin{aligned}
\sum_p\left(1-\tfrac12\operatorname{tr}U_p\right)
\le{}&2\sum_p\left(1-\tfrac12\operatorname{tr}W_p\right)\\
&+32\sum_e\left(1-\tfrac12\operatorname{tr}(U_e^{-1}W_e)\right).
\end{aligned}
\tag{6}
\]

Indeed, for each complete plaquette, telescope the difference of its
four-link unitary products. The Frobenius norm is invariant under
unitary multiplication, and
`||I-U||_F^2=4[1-tr(U)/2]` for `U` in SU(2). The triangle inequality,
`(a+b)^2<=2a^2+2b^2` and
`(b_1+b_2+b_3+b_4)^2<=4 sum b_i^2` give the plaquette bound with
coefficient eight in front of its four edge distances. Each original
spatial link belongs to four plaquettes. The complete sum therefore
has coefficient `8*4=32`. Inverse link orientations give the identical
distance; they are not discarded.

Applying (6) to both external configurations gives the pointwise
positive kernel inequality

\[
\begin{aligned}
&v(U)^{-1/128}K_\beta(U,W)v(W)K_\beta(W,V)v(V)^{-1/128}\\
&\hspace{12mm}\le
K_{3\beta/4}(U,W)v(W)^{31/32}K_{3\beta/4}(W,V)\le1.
\end{aligned}
\tag{7}
\]

The three coefficients are exactly
`1-16/64=3/4`, `1-2/64=31/32`, and the unchanged normalized Haar
measure has total mass one. This is a bound for the original Wilson
kernel. It is not a change of the coupling in the physical measure;
the smaller-coupling kernel occurs only in this positive upper bound.

The magnetic source has complete four-row coefficient norm at most
`36 N^3 exp(150N^3)`: there are three spatial planes, three colors,
`N^3` sites, each clover color coefficient has absolute value at most
two, and the complete linear-source column costs
`2 exp(150N^3)`. Every gamma matrix multiplying that column is unitary.

For each original skew Haar derivative, the electric kernel has the
exact integrated form

\[
\begin{aligned}
&\bigl(K\{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}K\bigr)(U,V)\\
&=\int dW\,\left[
-(D_{i,W}^jK(U,W))v(W)F_m^{\rm can}[\lambda_b^j(x)](W)K(W,V)
\right.\\
&\hspace{32mm}\left.
+K(U,W)v(W)F_m^{\rm can}[\lambda_b^j(x)](W)
D_{i,W}^jK(W,V)\right].
\end{aligned}
\tag{8}
\]

Equation (8) is Haar integration by parts on the full compact group.
Its exact identity retains the differentiated density and source;
their two product-rule contributions combine to the displayed
derivative placement. It does not set any fermion connection, cubic
source or contact term to zero.

An original normalized color generator on one Wilson factor satisfies
`|X K_beta| <= (beta/2) K_beta`. The two original endpoint derivatives
therefore give `|D_i^j K_beta|<=beta K_beta`. Both terms of (8), the
original factor `1/beta`, all `9N^3` direction/color/site choices and
the four-row source bound give another
`36N^3 exp(150N^3)` times the complete positive two-kernel envelope.
Together the magnetic and electric contributions cost
`72N^3 exp(150N^3)`.

The factors `(F_m^can)^(-1/128)` at both endpoints each have norm at
most `exp(3N^3/16)` by (5). A full Fock-operator column has its
Hilbert–Schmidt norm bounded by `2^(3N^3)` times its operator norm.
The complete two external Haar measures have total mass one.
Equations (7)–(8) consequently prove the unambiguous physical upper
bound

\[
\begin{aligned}
&\left[\sum_a\left\|
(vF_m^{\rm can})^{-1/128}
\left[(vF_m^{\rm can})^{-1/2}
T_{\chi_a}(vF_m^{\rm can})^{-1/2}\right]
(vF_m^{\rm can})^{-1/128}
\right\|_2^2\right]^{1/2}\\
&\quad\le72N^3 e^{(150+3/8)N^3}2^{3N^3}
\le e^{160N^3}.
\end{aligned}
\tag{9}
\]

Here `72N^3<=exp(5N^3)` and `log2<1`, so the last exponent is
at most `(150+3/8+3+5)N^3<160N^3`.
All negative multiplication powers in (9) are bounded at each fixed
finite regulator; estimate (7) is what removes their otherwise
unhelpful `beta N^3` cost. Multiplication and the complete contracted
source preserve the original physical subspace. The upper estimate
on the larger kinematic space is used only for an upper bound.

## 3. From the middle anchor to the original complete mark

The logarithm of the complete squared Hilbert–Schmidt norm of the
middle expression in (4) is convex as a function of `s`. In a complete
joint left/right eigenbasis of the positive injective `K`, its square
is a sum of nonnegative squared full-current matrix elements times
`(lambda_r lambda_l)^(2s)`. Scalar Holder proves convexity on the
whole interval `s>=1/8192`. This argument includes the physical
restriction because `K` preserves it. No finite spectral replacement
is introduced.

Apply convexity between `s=1/8192` and `s=1`, evaluated at `s=1/4096`.
The coefficients after solving for the norm at `s=1` are exactly
`8191` and `8190`. With (3)–(4),

\[
\begin{aligned}
&\left[\sum_a\left\|
(vF_m^{\rm can})^{-1/2}T_{\chi_a}
(vF_m^{\rm can})^{-1/2}\right\|_2^2\right]^{1/2}\\
&\quad\ge
\exp\{-8387072N^3[1+\log(1+\beta)]\},\\
&(8191+8190)512=8387072.
\end{aligned}
\tag{10}
\]

Next the norm of the middle operator in (10), multiplied on both
sides by `(vF_m^can)^(s/2)`, has convex logarithm in real `s` on
`[-1/64,1]`. This is again scalar Holder in the full spectral measure
of the **same positive multiplication operator** on both sides.
The endpoint norm at `s=-1/64` is (9); the norm at `s=1` is the
original complete mark. At zero the convex weights are `64/65` and
`1/65`. Therefore,

\[
\begin{aligned}
\left(\sum_a\|T_{\chi_a}\|_2^2\right)^{1/2}
&\ge
\exp\{-[65\cdot8387072+64\cdot160]
N^3[1+\log(1+\beta)]\}\\
&\ge
\exp\{-2^{30}N^3[1+\log(1+\beta)]\},\\
65\cdot8387072+64\cdot160
&=545169920<1073741824=2^{30}.
\end{aligned}
\tag{11}
\]

This lower bound is for the original physical current itself, at its
actual interacting coupling and signed mass. The density powers are
used in a proof of (11), not to replace the current or its measure.

## 4. The negative fractional transfer moment

The exact operator inequality for `0<epsilon<=1` is

\[
\left\|T^{-\epsilon/2}
(vF_m^{\rm can})^{1/2}K^{\epsilon/2}\right\|
\le \|(vF_m^{\rm can})^{1/2}\|^{1-\epsilon}.
\tag{12}
\]

The displayed expression means its bounded closed extension with the
required range inclusion. It is not an inverse transfer applied to
arbitrary vectors. To see the domain assertion, normalize the positive
multiplication `(vF_m^can)^(1/2)` to a contraction. The operator
concavity inequality for the power `x^epsilon`, whose value at zero
is zero, gives

\[
T^\epsilon\ge
\|(vF_m^{\rm can})^{1/2}\|^{2\epsilon-2}
(vF_m^{\rm can})^{1/2}K^\epsilon(vF_m^{\rm can})^{1/2}.
\tag{13}
\]

For completeness, the contraction form follows directly from
`K^(1/2)[(vF_m^can)^(1/2)/||(vF_m^can)^(1/2)||]^2K^(1/2)<=K`.
Take the inverse of each side after adding the same positive scalar,
and sandwich the resulting resolvent inequality by
`K^(1/2)(vF_m^can)^(1/2)/||(vF_m^can)^(1/2)||` and its adjoint.
The exact identity exchanging the two factors in a resolvent gives
the contraction inequality for `x/(x+t)`. Integrating it in the positive representation
`x^epsilon=(sin(pi epsilon)/pi) integral_0^infinity
t^(epsilon-1) x/(x+t) dt` proves the claimed power inequality.
Positive regularization gives the same statement for the injective
operator with spectrum accumulating at zero. The factorization
consequence of (13) yields (12) and its range inclusion. The endpoint
epsilon one is equivalently the exact polar isometry of
`(vF_m^can)^(1/2) K^(1/2)`.

Use (12) at `epsilon=1/4096` on both sides of the entire original
current (1). The two bounded outer factors leave exactly the middle
expression of (4) at `s=1-1/8192`, not a differentiated or shortened
source. Schatten ideal multiplication gives its full four-row norm
bound. The original largest-transfer upper bound is

\[
\|T\|\le
\lambda_0(\beta)^{3N^3}e^{18N^3}(m+7)^{6N^3},
\quad
\lambda_0(\beta)=2e^{-\beta}I_1(\beta)/\beta<1.
\tag{14}
\]

Combining the factor in (14) to the power `1/4096` with the two
outer factors in (12) costs at most `exp(36N^3)`. Equations (4),
(11) and (12) now give the complete normalized moment ratio

\[
\boxed{\begin{aligned}
0\le{}&\log\frac{
[\lambda_0(\beta)^{3N^3}e^{18N^3}(m+7)^{6N^3}]^{2/4096}
\sum_a\|T^{-1/8192}T_{\chi_a}T^{-1/8192}\|_2^2}
{\sum_a\|T_{\chi_a}\|_2^2}\\
\le{}&2(548+2^{30})N^3[1+\log(1+\beta)]\\
\le{}&2^{32}N^3[1+\log(1+\beta)].
\end{aligned}}
\tag{15}
\]

The numerator is finite by the bounded factorization above. Its ratio
is at least one because all transfer eigenvalues are at most (14).
This is an actual full-current negative transfer moment with its
actual current normalization, uniform throughout the original mass
cap. It is no longer conditional on an unknown signal rate.

## 5. Long propagation and exact cancellation of the transfer scale

The original complete source identity, with its exact two-step marks,
is

\[
\begin{aligned}
N^3Z_Nc_2(t)
&=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2\\
&=\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2.
\end{aligned}
\tag{16}
\]

Take the complete nonnegative squared matrix-element measure of the
unpropagated full mark, divided by `sum_a||T_(chi_a)||_2^2`.
By (2), its two transfer indices have a symmetric joint measure.
Subtract the logarithm of each transfer eigenvalue from the logarithm
of the positive scale (14). The resulting two random variables are
nonnegative and have equal means. The exponential moment of their
sum, with coefficient `1/4096`, is exactly the ratio in (15).
Jensen therefore bounds the sum of their means by `4096` times
the logarithm of that ratio. A second scalar Jensen inequality on
the positive propagation exponential proves the exact long-source
lower bound

\[
\begin{aligned}
N^3Z_Nc_2(t)\ge{}&
[\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}]^{N-4}
\sum_a\|T_{\chi_a}\|_2^2\\
&\times\left[
\frac{[\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}]^{2/4096}
\sum_a\|T^{-1/8192}T_{\chi_a}T^{-1/8192}\|_2^2}
{\sum_a\|T_{\chi_a}\|_2^2}
\right]^{-2048(N-4)}.
\end{aligned}
\tag{17}
\]

Every quantity is positive. The exponent `N-4` belongs to the
unpropagated two-step mark in the first line of (16). It is not
replaced by the exponent for a padded mark. The entire proof is a
complete positive spectral sum; it assumes no spectral gap, simple
eigenvalue, dominant state or independent thermal history.

On the other hand (14), with the source kept complete, gives

\[
\sum_a\|(TT_{\chi_a}T)T^{(N-t-4)/2}\|_2^2
\le
[\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}]^{N-t}
\sum_a\|T_{\chi_a}\|_2^2.
\tag{18}
\]

The difference between exponents `N-t` and `N-4` is `4-t`.
Consequently, the complete scale logarithm cancels exactly from the
ratio that occurred in the preceding volume-cancellation theorem.
Since `(N-4)/(N/3-4)<=4` for `N>=36`, (15), (17) and (18) give

\[
\boxed{\begin{aligned}
0\le{}&18+6\log(m+7)+3\log\lambda_0\\
&+\frac1{(t-4)N^3}
\log\frac{
\sum_a\|(TT_{\chi_a}T)T^{(N-t-4)/2}\|_2^2}
{N^3Z_Nc_2(t)}\\
\le{}&2^{45}[1+\log(1+\beta)].
\end{aligned}}
\tag{19}
\]

The lower bound follows from the original complete source moment
inequality; alternatively use (14) to bound the removed left power
in (16). The upper constant is exactly `2*4096*2^32=2^45`.

## 6. Actual normalized kinetic and spatial consequences

First use the common original polar unitary to put the transfer in
kinetic-centered form `T=K^(1/2)vF_m^can K^(1/2)`, transforming the
**entire** marked source by that same unitary. Norms, (2), and every
ratio in (15)–(19) are unchanged. The distinct complete logarithmic
volume-cancellation theorem then gives, for every original spatial
link,

\[
\boxed{\begin{aligned}
&\frac{\sum_a\left\|
(K^{-1/2}U_eK^{1/2}-U_e)
[T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\otimes I_2]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\hspace{15mm}\le
\frac4{\beta^2}+\frac{3\cdot2^{45}}\beta
[1+\log(1+\beta)].
\end{aligned}}
\tag{20}
\]

All four source outputs and the auxiliary full fundamental index
are retained. The latter contributes the exact factor two in the
denominator. Spatial translation and cubic symmetry of the complete
source supply the single-link statement. The link multiplier in
(20) is the displayed bare multiplier in the kinetic-centered
presentation; it is not identified with the polar transform of an
unspecified physical composite.

There is also an actual physical plaquette statement. Work in the
original potential-centered presentation (1). By (14) before taking
norms, positivity gives

\[
0<T\le
\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}vI.
\tag{21}
\]

Monotonicity of the operator logarithm, with positive regularization
at zero spectrum, yields the nonnegative form inequality

\[
\beta\sum_p(1-\tfrac12\operatorname{tr}U_p)
\le
-\log\frac{T}{\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}}.
\tag{22}
\]

Apply (22) to the complete propagated column in (16). The same
Jensen removal of the left factor bounds the logarithmic expectation
by `N^3` times (19). Translation and cubic symmetry of the original
complete four-row source make every one of the `3N^3` plaquette
expectations equal. Thus each original spatial plaquette obeys

\[
\boxed{\begin{aligned}
&\frac{\sum_a\left\|
(1-\tfrac12\operatorname{tr}U_p)^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\hspace{18mm}\le
\frac{2^{45}}{3\beta}[1+\log(1+\beta)].
\end{aligned}}
\tag{23}
\]

This is the positive local multiplication at the stated cut of the
actual full-current Hilbert–Schmidt column. It is not silently
substituted for an arbitrary time-ordered mixed Ward insertion.
Every original spatial link is integrated. Positivity is in this
complete operator norm, not an assumption of a nonnegative
many-time Majorana Pfaffian.

Finally, on the exact original family `beta_N=4 log N/K_0`, with any
fixed positive `K_0`, the right side of (20) is

\[
\frac{K_0^2}{4(\log N)^2}
+3\cdot2^{43}K_0
\frac{1+\log(1+4\log N/K_0)}{\log N}
\longrightarrow0.
\tag{24}
\]

The right side of (23) is

\[
\frac{2^{43}K_0}{3}
\frac{1+\log(1+4\log N/K_0)}{\log N}
\longrightarrow0.
\tag{25}
\]

Both limits are uniform in the original signed mass cap and include
the requested `K_0=1` specialization. They follow from the elementary
exact limit `log(1+a x)/x ->0` at fixed positive `a` as `x` tends to
infinity. Equations (20) and (23), not any approximation, are the
quantitative estimates.

## 7. Scientific scope and review requirements

The new conclusions are an unconditional logarithmic bound for the
actual complete current normalization and the two actual normalized
moments (20) and (23). The proof retains full sources, complete
canonical normalization and complete physical Hilbert space.

These moments do not alone price every ordered differential and
fermion connection term in the original Ward defect. The full
kinetic-score term, all covariant time placements, polynomial and
cubic sources, original numerator signs, and admissible tuning
remain distinct mathematical requirements. No fraction of a
completed endpoint-sign theorem is asserted merely from (24).

A distinct whole-chain review must verify the two frozen companion
bounds, all physical witness and domain assertions, the complete
canonical source normalization, all constants and the same-source
propagation exponents. Credit requires a separate scope audit under
the user's authorized refinement, followed by the original
preservation and bookkeeping gates.

## Sources and provenance

All inherited sources are read at the pinned input commit. The adjacent
registry binds their exact bytes and the frozen new dependencies.

1. `b08_actual_admissibility_20261128/relative/sources/source_transfer_theorem.md`:
   full coherent source order, all occupations, and the physical space.
2. `b08_actual_admissibility_20261128/relative/sources/thermal_response.md`:
   complete canonical density and mass normalization.
3. `b08_actual_admissibility_20261128/relative/sources/physical_current_discrete_wronskian.md`:
   original two-step mark, complete reflected adjoint and exact current norm.
4. `b08_physical_sign_search_20261128/acceptance/complete_temporal_clover_commutator.md`:
   full temporal derivative identity, both endpoints and coefficient derivative.
5. `b08_actual_admissibility_20261128/relative/weighted_wilson_source_transport.md`:
   original Wilson spectrum, complete density bounds, common polar unitary.
6. New `complete_current_logarithmic_volume_cancellation.md`:
   actual logarithmic energy and full spatial averaging.
7. New `fractional_inverse_spatial_density.md`:
   complete density/polynomial inverse powers and canonical coefficient budget.
8. New `complete_electric_commutator_anchor.md`:
   complete physical witnesses, source ordering and exact positive lower bound.
9. New `complete_current_smoothing_upper_bounds.md`:
   full derivative/domain estimate and complete original thermal cancellation.
10. `b08_actual_admissibility_20261128/relative/sources/current_and_ward.md`:
   original `1/8` clover convention, all four leaves, and color normalization.
11. `b08_relative_transport_20261128/plaquette_control/sources/all_slab_majorana_transfer.md`:
   original temporal-diagonal coherent Clifford frame and source dictionary.
