# Complete local Haar averaging and logarithmic current transport

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/ward_mass`. Original Wilson–Majorana B08.3,
Issue 149, task `cliff40-15`. Exact input:
`a539cdbd386742764ec36ba1e963eb8bededdca7`, PR 166.

The coordinating author `/root` proposed normalization by the complete
operator norm and then the total logarithmic kinetic energy. This note
derives the one-link Haar maximum/mean estimate, its norm-contraction
improvement, the coefficient `5` in the complete Wilson transport
bound, and their actual full-current application. The inherited full
source, density, Bessel and connection results are credited below.

The first missing estimate is the complete current-bearing energy per
spatial link in (19). No endpoint sign, admissible tuned mass, or
scientific score increment is asserted. The original physical problem,
all four output spinor rows, both coherent orders, both thermal arcs,
and every gauge and fermion mode are retained.

## 1. The complete original one-link density

Use the kinetic-centered presentation of the actual positive transfer,

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
|m|\le\frac1{2592},\qquad \beta>0.
\tag{1}
\]

This is the presentation in the inherited source transport theorem,
equations (15a)–(15b). Its displayed polar unitary is applied to every
original marked source as well as to the transfer. All subsequent
current norms are in that same presentation. No parameter derivative
of that unitary is taken. The full gauge-function space tensored with
the entire canonical Fock space will be called the kinematic space.
The original physical space remains its gauge-invariant subspace.
The norm `||T||_kin` below is explicitly the norm on the kinematic
space; it is not identified with the physical top eigenvalue.

For one original spatial bond `e`, a unit Lie-algebra derivative has

\[
\|D_e B_m\|_1\le4,\qquad
\|D_e A_{\rm can}\|_1\le4,
\qquad
\left\|(F_m^{\rm can})^{-1/2}
(D_e F_m^{\rm can})(F_m^{\rm can})^{-1/2}\right\|
\le\frac6{1+m}.
\tag{2}
\]

Here the generator has the original normalization `T_j=-i sigma_j/2`;
any real unit linear combination has the same bound. The full
canonical density formula (22) of the inherited current response
theorem gives `4+4/2=6` for a single bond. Its published `12/(1+m)`
bound includes two incident bonds. In the single-bond one-particle
matrix, the derivative has the two endpoint blocks, two complete
canonical spin positions and all three adjoint colors. Its nonzero
singular values are eight copies of `1/2`, so its trace norm is four.
The pairing block has the same singular values. The complete Fock
number term is a complementary occupation sum; the Hermitian pairing
term costs half the antisymmetric trace norm. Thus (2) includes every
occupation and is not an estimate on a chosen Fock sector.

The two Loewner signs follow from self-adjointness of the middle
operator in (2). The full fermion density depends on each original
link through its adjoint matrix and is unchanged by the individual
center flip of that link. Any two adjoint link values can therefore
be joined by an original-generator path of length at most `pi`.
Integrating both Loewner differential inequalities along that path
gives, with all other original links fixed,

\[
F_m^{\rm can}(U_e,U_{\ne e})
\le e^{6\pi/(1+m)}F_m^{\rm can}(V_e,U_{\ne e})
\qquad(U_e,V_e\in SU(2)).
\tag{3}
\]

There is no assumption that the full many-time Majorana determinant
is nonzero in (2)–(3). Only the original positive slice density is used.

Exactly four spatial plaquettes contain a specified spatial bond.
At fixed other links their scalar Wilson weight, up to a positive
factor independent of that bond, is `exp[q cos(theta)]` after an
ordinary change of the full Haar integration variable, where
`0<=q<=4 beta`. The upper bound follows from the norm of the sum of
the four unit-quaternion staples. The variable `theta` in this single
integral is the usual SU(2) class angle; it is unrelated to a vacuum
theta parameter. Its normalized radial Haar measure is
`(2/pi) sin(theta)^2 dtheta`, for `0<=theta<=pi`.

On `0<=theta<=(1+q)^(-1/2)<=1`,
`sin(theta)>=5 theta/6` and `cos(theta)>=1-theta^2/2`. Consequently

\[
\begin{aligned}
\int_{SU(2)} e^{q\cos\theta}\,dU
&\ge \frac2\pi e^{q-1/2}\frac{25}{36}
\int_0^{(1+q)^{-1/2}}\theta^2\,d\theta\\
&=\frac{25}{54\pi\sqrt e}\,
e^q(1+q)^{-3/2},\\[2pt]
\frac{v(U_e,U_{\ne e})}
{\displaystyle\int v(V_e,U_{\ne e})\,dV_e}
&\le\frac{54\pi\sqrt e}{25}(1+4\beta)^{3/2}.
\end{aligned}
\tag{4}
\]

The final bound also holds at `q=0`. Multiply (3) by the positive
scalar `v(V_e,U_{ne e})`, integrate over the entire link, and then
use (4). The resulting full operator-valued density bound is

\[
\boxed{\begin{aligned}
&v(U_e,U_{\ne e})F_m^{\rm can}(U_e,U_{\ne e})\\
&\quad\le
\frac{54\pi\sqrt e}{25}\,
e^{6\pi/(1+m)}(1+4\beta)^{3/2}
\int v(V_e,U_{\ne e})F_m^{\rm can}(V_e,U_{\ne e})\,dV_e.
\end{aligned}}
\tag{5}
\]

The Haar integral is an auxiliary comparison of the complete density.
It does not alter a link or average the source in the physical model.
It preserves gauge covariance: endpoint gauge transformations are
absorbed by Haar invariance in the integrated bond and act by the
original full Fock gauge transformation on the remaining density.

## 2. Exact norm normalization without a volume factor

Write `K_e` for the original one-bond factor of the complete product
convolution `K`. Its norm is its already established constant-mode
eigenvalue,

\[
\|K_e\|=\lambda_0=\frac{2e^{-\beta}}\beta I_1(\beta).
\tag{6}
\]

Conjugating the full kinematic transfer by all left translations of
one bond and taking their full Haar average replaces only the density
in (1) by its integral in (5). Centrality of the Wilson convolution
means that these translations commute with every factor of `K`.
The averaged operator is the tensor product of `K_e` with the positive
transfer on the other original links and the entire Fock space,
obtained from that integrated density. Averages of unitary conjugates
cannot increase the full kinematic operator norm. Thus the norm of
that remaining transfer, multiplied by `lambda_0`, is at most
`||T||_kin`.

Congruence of (5) by `K^(1/2)` and this norm comparison prove

\[
\boxed{
\frac{T}{\|T\|_{\rm kin}}
\le
\frac{54\pi\sqrt e}{25}\,
e^{6\pi/(1+m)}(1+4\beta)^{3/2}
\left(\frac{K_e}{\lambda_0}\otimes I\right).
}
\tag{7}
\]

The identity in (7) acts on every other gauge factor and the complete
Fock space. Individual single-link translations can leave the physical
space; all averaging and norm comparisons above are therefore made
on the kinematic space. Their resulting operator inequality restricts
to the original physical space. No projection, chosen gauge sector,
or identification of the two top eigenvalues was used.

Apply the positive one-link averaging maps successively to (5).
They commute for distinct bonds and preserve operator inequalities.
After all `3N^3` bonds have been averaged, the remaining positive
matrix is on the entire Fock space. The same unitary-average norm
argument gives the complete product inequality

\[
\frac{T}{\|T\|_{\rm kin}}
\le
\left[
\frac{54\pi\sqrt e}{25}\,
e^{6\pi/(1+m)}(1+4\beta)^{3/2}
\right]^{3N^3}
\frac K{\|K\|},
\qquad \|K\|=\lambda_0^{3N^3}.
\tag{8}
\]

The logarithm is operator monotone on positive operators. Apply its
resolvent representation first after adding a positive scalar to the
injective operators and then pass to the quadratic-form limit. This
proves, on the complete form domain,

\[
\boxed{\begin{aligned}
-\log\frac K{\|K\|}
\le{}&3N^3\left[
\log\frac{54\pi\sqrt e}{25}
+\frac{6\pi}{1+m}+\frac32\log(1+4\beta)\right]I\\
&-\log\frac T{\|T\|_{\rm kin}}.
\end{aligned}}
\tag{9}
\]

Both negative logarithms are nonnegative. No commutativity between
the density and the convolution is needed for (7)–(9).

## 3. A complete logarithmic bound for a fundamental transport error

The inherited exact Wilson eigenvalues on representation label
`n>=0` are `lambda_n=2 exp(-beta) I_(n+1)(beta)/beta`. Every magnetic
quantum label and both allowed coupling branches are retained.
The inherited recurrence and ratio monotonicity imply

\[
\begin{aligned}
\frac{\lambda_n}{\lambda_{n+1}}
&=\frac{I_{n+1}}{I_{n+2}}
=\frac{2(n+2)}\beta+\frac{I_{n+3}}{I_{n+2}}
\le1+\frac{2(n+2)}\beta,\\
-\log\frac{\lambda_n}{\lambda_0}
&\ge\frac{n(n+1)}{2(\beta+n)}.
\end{aligned}
\tag{10}
\]

The ratio for the inward branch, when present, has the smaller
`n+1` in place of `n+2`. Either reciprocal or direct square-root
difference is bounded by the larger of the reciprocal pair. For
every nonnegative integer `n` and every positive `beta`,

\[
\begin{aligned}
\left(\sqrt{1+\frac{2(n+2)}\beta}-1\right)^2
&\le\frac{2(n+2)^2}{\beta(2\beta+n+2)}\\
&\le\frac{5n(n+1)}{2\beta(\beta+n)}+\frac4{\beta^2}\\
&\le\frac5\beta\left[-\log\frac{\lambda_n}{\lambda_0}\right]
+\frac4{\beta^2}.
\end{aligned}
\tag{11}
\]

The first inequality uses `(sqrt(1+x)+1)^2>=4+x`. The numerator
of the second inequality, on the positive common denominator
`2 beta^2 (beta+n)(2 beta+n+2)`, is exactly

\[
6\beta^2n(n-1)
+\beta\,[n^2(n-1)+18n+16]+8n(n+2)\ge0.
\tag{12}
\]

At `n=0` the terms containing `n` vanish. At every integer `n>=1`
all displayed terms are nonnegative. Thus (11) is a proof for the
entire representation sequence, not a finite verification.

The full operators `K` and `U_e^dagger K U_e` commute. This follows
either from the inherited exact scalar/vector conjugated-Wilson
formula or from the complete coupled Casimir decomposition. The
same assertion holds with the opposite link orientation. On the
finite-polynomial core the four complete positive products are

\[
\begin{aligned}
&\left(K^{-1/2}U_eK^{1/2}-U_e\right)^\dagger
\left(K^{-1/2}U_eK^{1/2}-U_e\right)
=\left[\left(K(U_e^\dagger KU_e)^{-1}\right)^{1/2}-I\right]^2,\\
&\left(K^{1/2}U_eK^{-1/2}-U_e\right)^\dagger
\left(K^{1/2}U_eK^{-1/2}-U_e\right)
=\left[\left((U_e^\dagger KU_e)K^{-1}\right)^{1/2}-I\right]^2,\\
&\left(K^{-1/2}U_e^\dagger K^{1/2}-U_e^\dagger\right)^\dagger
\left(K^{-1/2}U_e^\dagger K^{1/2}-U_e^\dagger\right)
=\left[\left(K(U_eKU_e^\dagger)^{-1}\right)^{1/2}-I\right]^2,\\
&\left(K^{1/2}U_e^\dagger K^{-1/2}-U_e^\dagger\right)^\dagger
\left(K^{1/2}U_e^\dagger K^{-1/2}-U_e^\dagger\right)
=\left[\left((U_eKU_e^\dagger)K^{-1}\right)^{1/2}-I\right]^2.
\end{aligned}
\tag{13}
\]

Each complete joint representation has
the two adjacent eigenvalue ratios used in (11), including all their
degeneracies. Therefore (13) and (11) prove the full quadratic-form
inequality

\[
\boxed{\begin{aligned}
&\left(K^{-1/2}U_eK^{1/2}-U_e\right)^\dagger
\left(K^{-1/2}U_eK^{1/2}-U_e\right)\\
&\qquad\le
\frac5\beta\left(-\log\frac{K_e}{\lambda_0}\right)\otimes I_2
+\frac4{\beta^2}I.
\end{aligned}}
\tag{14}
\]

The same right-hand side bounds each of the other three complete
products in (13), by the reciprocal-ratio estimate used in (11).
There is no additional factor for adding branches: (13) is their
exact positive product. Closure extends all four estimates to the
full logarithmic form domain.

## 4. The actual spatially summed source and its thermal energy

The original marked `T_(chi_a)` is spatially summed, as stated after
equation (8) of the inherited physical Wronskian theorem. Spatial
translation invariance supplies the original factor `1/N^3` when its
point probe is also summed. The unchanged positive source norm is

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2,
\qquad t=N/3,\quad 3\mid N,\quad N\ge36.
\tag{15}
\]

All four spinor outputs occur in this direct sum. The positive
operator obtained by summing each entire column times its adjoint is
spatially translation invariant. The original periodic spatial
boundary conditions are also invariant under the spatial cubic
group. Under a spatial rotation the complete current column is
multiplied by its full unitary spin representation, which cancels in
the four-row sum. The kinetic polar unitary is covariant under the
same operations. Thus the source-weighted expectation of
`-log(K_e/lambda_0)` is the same for each of the `3N^3` bonds.
Only spatial rotations are used; no temporal axis is exchanged with
a spatial one, and neither separation nor thermal sign is changed.

The product structure of `K` gives

\[
-\log\frac K{\|K\|}
=\sum_{e\text{ spatial}}-\log\frac{K_e}{\lambda_0}.
\tag{16}
\]

Apply (14) to every entire column in (15) tensored with `I_2`.
Its squared norm is exactly twice the original one. Use (16), the
spatial symmetries just established, and then (9). The result is
the actual current-relative inequality

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left(K^{-1/2}U_eK^{1/2}-U_e\right)
\left[T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\otimes I_2\right]\right\|_2^2}
{2N^3Z_Nc_2(t)}\\
&\quad\le\frac5\beta\Bigg[
\log\frac{54\pi\sqrt e}{25}
+\frac{6\pi}{1+m}+\frac32\log(1+4\beta)\\
&\qquad\qquad+
\frac{\displaystyle\sum_a
\left\|\left[-\log\frac T{\|T\|_{\rm kin}}\right]^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2}
{3N^6Z_Nc_2(t)}\Bigg]
+\frac4{\beta^2}.
\end{aligned}}
\tag{17}
\]

The identical right-hand side bounds each of the other three
orientation and half-conjugation choices explicitly displayed in
(13), with that full operator in the numerator of (17).

The denominator in the energy term is exactly `3N^3` times the
denominator in (15). This averaging factor does not come from
discarding a source support or a spinor row. Every source factor,
including the complete electric connection and induced fermion
terms, remains inside that same current column. The output of the
bare fundamental multiplier can be charged; its norm is taken in
the complete original kinematic gauge space, with every physical
input state. No charged intermediate factor is replaced by a
physical-state sum.

Both logarithmic forms in (17) are finite at every original finite
parameter: the positive powers of `T` control its logarithm, and
(9) then controls the sum of kinetic logarithms. The full source
marks and original thermal traces retain the inherited boundedness
and trace-class properties.

For a fully explicit bound on the last term, spectral Jensen for the
entire positive column measure gives

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left[-\log\frac T{\|T\|_{\rm kin}}\right]^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad\le
\log\!\left[
\|T\|_{\rm kin}
\frac{\displaystyle\sum_a
\left\|T^{(t-5)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\right].
\end{aligned}
\tag{18}
\]

Indeed the ratio inside the logarithm is the complete positive
expectation of `exp[-log(T/||T||_kin)]` in the left spectral variable
of the actual column. The positive powers remain sufficient since
`t>=12`. Jensen uses all eigenvalues and all source matrix elements.
The logarithm is nonnegative because `T/||T||_kin<=I`. The thermal
word in the numerator has one fewer ordinary step, explicitly as
written; it is not identified with a same-period current or with
an unmarked partition ratio.

## 5. Exact remaining acceptance boundary

Under the one original prescribed family `beta_N=4 log(N)/K_0`,
with one fixed positive `K_0`, the explicit terms in (17) tend to
zero. A sufficient remaining condition for the complete fundamental
transport constituent in (17) to vanish is

\[
\lim_{\substack{N\to\infty\\3\mid N}}
\frac{\displaystyle\sum_a
\left\|\left[-\log\frac T{\|T\|_{\rm kin}}\right]^{1/2}
T^{(N/3-4)/2}(TT_{\chi_a}T)
T^{(2N/3-4)/2}\right\|_2^2}
{N^6\log(N)\,Z_Nc_2(N/3)}=0.
\tag{19}
\]

This note does not prove (19). Its energy is measured above the
complete kinematic top eigenvalue, whose relation to the physical
top eigenvalue has not been supplied. Nor does this note turn one
fundamental multiplier estimate into the full four-step defect
estimate: the product, Bianchi, force, Wilson, cubic and normalization
derivatives must still be handled with their exact ordered source
map. In particular, the bounded fermionic connection does not
remove the unbounded original angular derivative in the electric
source, and no bare positive insertion at an arbitrary thermal time
is treated as a positive current event.

The new gain is the exact polynomial one-link maximum/mean control
and the logarithmic all-representation error inequality. They remove
the explicit spatial-volume factor from (17) after the actual source
symmetries are used, and replace a quadratic high-representation
moment by the full logarithmic kinetic energy. The actual energy
term and complete Ward remainder are retained. The accepted score
remains `2021/50=40.42`.

## Sources and verification

`source_registry.json` pins all imported files to their immutable
input-tree Git blobs and SHA-256 hashes. The imported results are:

1. `weighted_wilson_source_transport.md`: complete kinetic polar
   identification, actual source norm, all-label Bessel tail, and
   original weighted half-conjugation domains.
2. `polynomial_full_current_response.md`, equations (22)–(23):
   full canonical-density derivative, including the two-bond count.
3. `concurrent_complete_fermion_connection_bound.md`: complete
   connection, original creator and annihilator order, and its scope.
4. `physical_current_discrete_wronskian.md`, equations (8)–(14):
   spatially summed source, all spinor rows and full physical traces.
5. `thermal_response.md`: exact canonical density and kinetic transfer.
6. `source_transfer_theorem.md`: original full one-particle number and
   pairing matrices, both coherent orders, and the complete Fock map.
7. `concurrent_complete_temporal_clover_commutator.md`: full coupled
   Casimir and conjugated-Wilson identity used for the commutativity
   and all four positive products in (13).

The accompanying finite checker tests the one-bond full one-particle
rank/singular-value identities, Haar-cap constants, coefficient
algebra, complete spatial orbit, and exact source normalization
powers. It is not a calculation of the physical gauge integral and
does not verify the unproved limit (19). No formal proof assistant
or external human referee is claimed.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ward_mass`.
