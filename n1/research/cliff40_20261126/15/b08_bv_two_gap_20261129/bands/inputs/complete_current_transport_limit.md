# An actual uniform current-relative transport limit

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author of this assembly: ChatGPT, GPT-6 Astra Pro, `/root`.
Original Wilson–Majorana B08.3, task `cliff40-15`, Issue 149, PR 166.
Input commit: `a539cdbd386742764ec36ba1e963eb8bededdca7`.

This theorem supplies the current-energy hypothesis that the preceding
published calculation left open. It is a statement about the entire
original interacting physical current. It does not supply the complete
mixed-source Ward remainder or the required integrated endpoint signs.

## 1. Complete short-time source supplier

Keep `3|N`, `N>=36`, `|m|<=1/2592` and `beta>=1`. The complete
two-step source is `T_(chi_a)`, with the original free spinor index `a`,
the entire spatial sum, all clover leaves and both coherent orders. The
norm `||.||_2` is the Hilbert–Schmidt norm on the full physical space.
The complete-source calculation [1] proves

\[
e^{-2000N^3}\beta^{-64N^3}
\le\sum_a\|T_{\chi_a}\|_2^2\le e^{200N^3},
\tag{1}
\]

\[
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2
=\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2\le e^{200N^3},
\qquad \|T\|_{\rm kin}\le e^{40N^3}.
\tag{2}
\]

The inverse products are the closed Hilbert–Schmidt extensions proved
there by the exact full-source factorization. The norm on the right is
the full kinematic norm of the original positive transfer. Every physical
trace remains physical; no equality of the physical and kinematic top
eigenvalues is assumed.

The proof of (1) is a positive-overlap calculation for the complete
source. Its complete electric–magnetic cross term is an exact Haar total
derivative of a magnetic clover in the absent spatial-link direction.
All other terms of the full current remain in the norm. It is not a
fixed-field evaluation of a physical mass.

The exact ratio which enters the thermal interpolation is now bounded:

\[
\frac{\displaystyle\|T\|_{\rm kin}
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}
\le e^{2240N^3}\beta^{64N^3}.
\tag{3}
\]

## 2. Both original long-time energy moments

The accepted complete-source norm is

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad t=N/3.
\tag{4}
\]

The independently reviewed full-source interpolation [2] gives the
coefficient `16/5` for the logarithm of (3). Thus

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left[-\log\frac T{\|T\|_{\rm kin}}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad+
\frac{\displaystyle\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\left[-\log\frac T{\|T\|_{\rm kin}}\right]^{1/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad\le\frac{16}{5}N^3(2240+64\log\beta).
\end{aligned}}
\tag{5}
\]

The two logarithmic forms are nonnegative, so each one satisfies the
same bound. The precise coefficient follows from the original arc
lengths:

\[
2\frac{N-4}{2(N/3-2)}\le\frac{16}{5}
\quad(N\ge36).
\tag{6}
\]

No long-distance individual-current lower bound was used. In particular
the original `N^3 Z_N c_2(t)` stays in (4)–(5), with its entire actual
decay. The very small but explicit short-time bound (1) enters only
through the logarithm (3).

## 3. Full fundamental transport in the actual current norm

For this calculation use the exact kinetic-centered transfer and apply
the same polar unitary to every entire marked source. The source norms
and both energy moments in (4)–(5) are unchanged. The original product
Wilson convolution is `K`, and `U_e` is one full fundamental spatial-link
multiplier in this presentation. Its two-dimensional matrix index is
retained by tensoring each complete source column with `I_2`.

The all-representation theorem [3] and (5) prove

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left(K^{-1/2}U_eK^{1/2}-U_e\right)
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\quad\le
\frac5\beta\left[
\log\frac{54\pi\sqrt e}{25}
+\frac{6\pi}{1+m}
+\frac32\log(1+4\beta)
+\frac{16}{15}(2240+64\log\beta)
\right]+\frac4{\beta^2}.
\end{aligned}}
\tag{7}
\]

Exactly the same right-hand side holds with each of

\[
K^{1/2}U_eK^{-1/2}-U_e,\qquad
K^{-1/2}U_e^{\dagger}K^{1/2}-U_e^{\dagger},\qquad
K^{1/2}U_e^{\dagger}K^{-1/2}-U_e^{\dagger}
\tag{8}
\]

in the numerator. These are complete fundamental matrix operators, with
both angular-momentum coupling branches and every representation. Their
possibly charged outputs are measured in the complete kinematic space,
with every original physical input retained.

The factor `1/(3N^3)` in [3] comes from exact spatial translation and
cubic covariance of the original spatially summed four-output current.
It cancels the extensive factor in (5). No temporal axis is exchanged
with a spatial one. All powers in (7) are the actual original thermal
powers, and no unweighted norm is substituted for the current norm.

## 4. The prescribed simultaneous coupling limit

For one fixed allowed `K_0>0`, put exactly

\[
g_N^2=\frac{K_0}{\log N},\qquad
\beta_N=\frac{4\log N}{K_0}.
\tag{9}
\]

For every original cap mass, including any mass varying with `N`, the
right-hand side of (7) is at most

\[
\begin{aligned}
&\frac{5K_0}{4\log N}\left[
\log\frac{54\pi\sqrt e}{25}
+\frac{15552\pi}{2591}
+\frac32\log\!\left(1+\frac{16\log N}{K_0}\right)
+\frac{16}{15}\left(2240+64\log\frac{4\log N}{K_0}\right)
\right]\\
&\hspace{4cm}+\frac{K_0^2}{4(\log N)^2}
\longrightarrow0.
\end{aligned}
\tag{10}
\]

This proves the actual uniform current-relative limit for all four
complete constituents (7)–(8). The finite requirement `beta_N>=1` holds
eventually on every such fixed positive family. The result does not
choose or tune the cap mass.

## 5. Remaining physical comparison

The original full Ward remainder contains weighted local electric
sources, density derivatives with their cubic terms, and ordered products.
They must be compared with the original complete `chi` current on the
same physical law. Equation (7) does not make a half-conjugated product
bounded, does not identify a kinetic power with a physical-transfer
power, and does not replace the kinetic multiplier by the simultaneous
unitary transform of an arbitrary composite source.

The complete readout determinant bound [4] retains both original spinor
readouts in one inequality. It sharpens how a proved full remainder
norm would enter the numerator and determinant. That full comparison
and the leading integrated endpoint signs are still required. No tuned
mass sequence or original `N mathfrak_m_N -> 0` conclusion follows from
(10) alone, and no completion credit is assigned here.

## Proof dependencies and review

1. [Complete original short-time current and inverse-form bounds](integrated/complete_current_short_time_lower_bound.md),
   authored by `/root/integrated_tuning`; original density and source
   factors are pinned to the actual input commit in that subpacket.
2. [Complete unpadded source-energy interpolation](acceptance/complete_unpadded_source_energy.md),
   jointly derived by `/root` and `/root/acceptance_audit`, independently
   reviewed by `/root/ward_mass`.
3. [Full local Haar and logarithmic kinetic estimate](current/local_haar_current_transport.md),
   authored by `/root/ward_mass` with the stated root contributions,
   independently reviewed by `/root/acceptance_audit`.
4. [Complete two-readout remainder bound](readout/complete_readout_determinant_bound.md),
   authored by `/root`, independently reviewed by `/root/acceptance_audit`.

Separate receipts bind final source bytes and the distinct analytic
reviews. Finite checks supplement these proofs at their stated scopes;
they do not execute the full interacting period-36 gauge integral.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
