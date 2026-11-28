# The complete two-step source and its one-sided inverse form

28 November 2026 UTC. Human operator: Li Botao. Authors of the
derivation: ChatGPT, GPT-6 Astra Pro, `/root` and
`/root/acceptance_audit`. Written by `/root/acceptance_audit`.
Original Wilson–Majorana B08.3, Issue 149, task `cliff40-15`, PR 166.
Input commit: `a539cdbd386742764ec36ba1e963eb8bededdca7`.

The coordinator identified that the original two-step current itself,
without the two extra ordinary padding factors, is the suitable
short-time object. The coordinator also proposed paying the short-time
norm through its one-sided inverse form. The interpolation and coherent
adjoint argument are those authored in
`complete_short_time_source_energy.md`. The calculation below verifies
the resulting constants `8/5` and `16/5` in the complete original
normalization. Neither contributor independently certifies this joint
corollary; a distinct review is requested.

## 1. Exact original source and domains

Keep the original parameters, complete physical space, four spinor
outputs and the full kinematic norm of the transfer. As in the preceding
proof, every source is transformed by the same polar unitary if the
kinetic-centered presentation is used. The exact two-step norm is

\[
N^3 Z_N c_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad t=N/3,\quad 3\mid N,\quad N\ge36.
\tag{1}
\]

This is the preceding proof's equation (2), after combining each
ordinary transfer immediately beside the complete two-step mark with
the adjacent thermal power. It preserves the same thermal word.

Assume the complete one-sided inverse form is Hilbert–Schmidt:

\[
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2<\infty.
\tag{2}
\]

Here the inverse form means the closure of the indicated complete
operator composition, not an inverse applied to arbitrary physical
vectors. A separate source calculation must justify (2) and bound it.
The coherent adjoint of the full four-output current implies the exact
right-sided identity

\[
\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2
=\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2.
\tag{3}
\]

## 2. Paying the short-time ratio

On the direct sum of the four complete Hilbert–Schmidt spaces, left and
right multiplication by the normalized positive transfer commute. Their
inverse square roots therefore also commute on their full form domain.
Cauchy–Schwarz in the positive vector state determined by the four
unnormalized marks, followed by (3), gives

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\langle T_{\chi_a},
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{-1/2}
T_{\chi_a}
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{-1/2}
\right\rangle_2}
{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}\\
&\quad\le
\frac{\displaystyle\|T\|_{\rm kin}
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}.
\end{aligned}
\tag{4}
\]

The inner product in (4) is the complete Hilbert–Schmidt inner product.
Its sum is the positive form of the product of the two commuting
inverse square-root multiplications. Convexity of `x^(-1/2)` for
positive `x`, applied to the product of the two positive transfer
multiplications in the same full vector state, yields

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}
{\displaystyle\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
T_{\chi_a}
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
\right\|_2^2}\\
&\quad\le
\left[
\frac{\displaystyle\|T\|_{\rm kin}
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}
\right]^2.
\end{aligned}}
\tag{5}
\]

Both ratios in (5) are at least one. The inequality uses all entries of
the original current and only the complete positive trace; it does not
replace either original Ward contraction by a selected source.

## 3. Complete physical transfer-energy bound

Repeat the preceding proof with the two arc exponents `t-2` and
`N-t-2`, and with the complete unpadded `T_(chi_a)` in place of
`TT_(chi_a)T`. The coherent adjoint brings the two arc exponents to
their arithmetic mean, and the same convexity calculation gives the
coefficient

\[
\frac{N-4}{2(t-2)}
=\frac{3N-12}{2N-12}\le\frac85
\quad\Longleftrightarrow\quad N\ge36.
\tag{6}
\]

Combining this exact bound with (5) proves

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|
\left[-\log\frac{T}{\|T\|_{\rm kin}}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad+
\frac{\displaystyle\sum_a
\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\left[-\log\frac{T}{\|T\|_{\rm kin}}\right]^{1/2}
\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad\le\frac{16}{5}\log
\frac{\displaystyle\|T\|_{\rm kin}
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}.
\end{aligned}}
\tag{7}
\]

All powers of the kinematic norm cancel in the left-hand quotients,
so (7) is written directly in the original physical normalization.
The complete columns in (7) equal the four-step padded columns of
the preceding proof exactly. Thus the energy numerator is exactly the
one required by the complete local Haar transport estimate; no
thermal step has been added or removed from the physical observable.

## 4. Quantitative scope

To use (7) quantitatively, the actual source calculation must supply
a nonzero lower bound for the full sum `sum_a ||T_(chi_a)||_2^2`, an
upper bound for the complete inverse form in (2), and an upper bound
for the retained kinematic norm. Their precise ratio is the one in
(7). A physical-top-eigenvalue normalization cannot be substituted
without its own comparison.

The present corollary proves that these short-time source bounds imply
the original long-time energy bound. It proves no numerical lower
bound for the short-time source by itself, no original integrated
endpoint sign, no actual tuned mass, and no B08.3 score increment.
The input score remains `2021/50=40.42`.
