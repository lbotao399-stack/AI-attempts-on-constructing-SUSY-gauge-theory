# Complete physical source energy from the original short-time norm

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_audit`. Original Wilson–Majorana B08.3,
Issue 149, task `cliff40-15`, PR 166. Input commit:
`a539cdbd386742764ec36ba1e963eb8bededdca7`; input tree:
`b35ef6f10718326a06236506beaf14146032525e`.

The coordinator proposed controlling the actual source energy by an
explicit short-time physical source estimate. This note supplies the
exact interpolation, its complete coherent-adjoint improvement to the
constant `7/4`, and its normalization. These are authored contributions;
the author does not independently certify them. A distinct whole-proof
review must be recorded separately.

## 1. The actual transfer and source

Retain the complete original physical Hilbert space, all four current
spinor outputs, every gauge and Majorana state, both thermal arcs, the
original temporal spin structure and the physical partition. The original
parameters are

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta>0,\qquad |m|\le1/2592.
\tag{1}
\]

Use the transfer `T` and complete two-step current `T_(chi_a)` from [1].
The Hilbert–Schmidt norm `||.||_2` is the norm on the entire physical
space. The operator norm `||T||_kin` is the norm of the same transfer on
the full kinematic gauge–fermion space; it is not silently replaced by
the physical norm. The restriction of `T/||T||_kin` to the physical space
is an injective positive contraction. Its logarithm is defined by the
ordinary functional calculus for that positive operator.

One may use either of the two exactly unitarily equivalent transfer
presentations in [2, equations (15a)–(15b)], provided that every marked
source and every transfer power is conjugated by the same polar unitary.
The source norms in this note are unchanged by that simultaneous
conjugation. No derivative of this unitary is asserted here.

The accepted full-source theorem gives

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2>0,
\tag{2}
\]

and the exact coherent adjoint is

\[
T_{\chi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi_b}.
\tag{3}
\]

The existing charge and Clifford matrices make `-C gamma_0` unitary on
the complete four-output spinor space. Consequently taking the adjoint
of all four `TT_(chi_a)T` marks preserves their summed squared norm.
The marks in (2) are Hilbert–Schmidt: the original complete current is
bounded, and a positive transfer power is Hilbert–Schmidt at every fixed
finite admitted parameter. Their nonvanishing follows from the accepted
complete-current faithfulness theorem. Injectivity of `T` then gives

\[
0<\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
\right\|_2^2
\le\sum_a\|TT_{\chi_a}T\|_2^2<\infty.
\tag{4}
\]

## 2. Exact bound for the complete long-time energy

The sum of the two transfer-logarithm moments satisfies

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|
\left[-\log\frac{T}{\|T\|_{\rm kin}}\right]^{1/2}
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(t-4)/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-t-4)/2}
\right\|_2^2}
{\displaystyle\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(t-4)/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-t-4)/2}
\right\|_2^2}\\
&\quad+
\frac{\displaystyle\sum_a
\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(t-4)/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-t-4)/2}
\left[-\log\frac{T}{\|T\|_{\rm kin}}\right]^{1/2}
\right\|_2^2}
{\displaystyle\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(t-4)/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-t-4)/2}
\right\|_2^2}\\
&\quad\le
\frac{N-8}{2(t-4)}\log
\frac{\displaystyle\sum_a\|TT_{\chi_a}T\|_2^2}
{\displaystyle\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
\right\|_2^2}\\
&\quad\le
\frac74\log
\frac{\displaystyle\sum_a\|TT_{\chi_a}T\|_2^2}
{\displaystyle\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
\right\|_2^2}.
\end{aligned}}
\tag{5}
\]

In particular either one of the two nonnegative moments is bounded by
the same right side. Every denominator on the left equals exactly
`||T||_kin^(-(N-8)) N^3 Z_N c_2(t)`. The marks themselves have not been
rescaled; the common transfer normalization is explicit and cancels in
each moment quotient.

### 2.1 Bringing both arcs to the same length

Apply Hilbert–Schmidt Cauchy–Schwarz to the complete four-output columns
with the two thermal exponents exchanged. Their squared norms agree by
(3). Their Hilbert–Schmidt inner product is the complete norm with equal
thermal exponents. Hence

\[
\begin{aligned}
&\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(t-4)/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-t-4)/2}
\right\|_2^2\\
&\quad\ge
\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-8)/4}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-8)/4}
\right\|_2^2.
\end{aligned}
\tag{6}
\]

This is a bound for the original two arcs; neither arc nor either
thermal image has been deleted.

### 2.2 The short-time norm controls the right side of (6)

On the direct sum of four complete Hilbert–Schmidt spaces, left and
right multiplication by `T/||T||_kin` are commuting positive
contractions. Apply scalar convexity of the power `(N-8)/2>=1` to their
product, in the positive vector state given by the four unpadded marks.
The resulting exact inequality is

\[
\begin{aligned}
&\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-8)/4}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-8)/4}
\right\|_2^2\\
&\quad\ge
\left(\sum_a\|TT_{\chi_a}T\|_2^2\right)
\left[
\frac{\displaystyle\sum_a\left\|
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{1/2}
\right\|_2^2}
{\displaystyle\sum_a\|TT_{\chi_a}T\|_2^2}
\right]^{(N-8)/2}.
\end{aligned}
\tag{7}
\]

The argument uses the entire positive measure of the commuting
multiplication operators. It chooses no eigenstate, representation or
occupation subset.

### 2.3 Removing equal positive time from both arcs

In the positive vector state given by the four columns on the left of
(6), apply convexity of the exponential to the sum of left and right
multiplication by `-log(T/||T||_kin)`. Multiply this sum by `t-4`.
The exponential moment removes `t-4` from both squared-norm exponents;
its numerator is precisely

\[
\sum_a\left\|
(TT_{\chi_a}T)
\left(\frac{T}{\|T\|_{\rm kin}}\right)^{(N-2t)/2}
\right\|_2^2
\le\sum_a\|TT_{\chi_a}T\|_2^2.
\tag{8}
\]

Here `N-2t=N/3>0`, and the remaining positive power is a contraction.
Consequently `t-4` times the sum of the two moments in (5) is no larger
than the logarithm of the unpadded norm divided by the left side of (6).
Combining (6)–(7) proves the first bound in (5). All logarithmic moments
are finite: each logarithm is multiplied on its side by a strictly
positive transfer power, and `x^(t-4)(-log x)` is bounded on `0<x<=1`.
The exponential moment is finite by the exact expression (8).

Finally, using the original separation gives

\[
\frac{N-8}{2(t-4)}=\frac{3N-24}{2N-24}
\le\frac74
\quad\Longleftrightarrow\quad N\ge36.
\tag{9}
\]

The endpoint `N=36` saturates only this numerical comparison. No
finite-period field integral has been replaced by it.

## 3. Exact scope and the needed quantitative input

Formula (5) uses the actual complete short-time norm ratio, rather than
an individual long-distance current lower bound. It establishes no
numerical bound for that short-time ratio by itself. An explicit upper
bound on its logarithm, with its full dependence on `N,m,beta`, is still
required before using (5) in a running-coupling estimate.

If a separate complete-source calculation bounds that logarithm by
`3N^3` times a specified quantity, division of (5) by `3N^3` gives the
source transfer-energy density at most `7/4` times precisely that
quantity. No change from the kinematic norm to the physical norm is
implicit in this statement.

No original integrated Ward endpoint sign, common-zero exclusion,
regular tuning mass, asymptotically vanishing original Ward residual or
complete B08.3 child is proved here. The accepted score remains
`2021/50=40.42`; no new acceptance subdivision or scientific credit is
claimed.

## Sources

All paths below are beneath `n1/research/cliff40_20261126/15/` at the
input commit. The exact source receipts are recorded separately.

1. `b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md`,
   sections 1–3: complete current, coherent adjoint, faithfulness and
   original transfer normalization.
2. `b08_actual_admissibility_20261128/relative/weighted_wilson_source_transport.md`,
   equations (15a)–(17) and their domain justification: simultaneous
   polar unitary, complete physical norm and the exact two-arc padding.
3. `b08_actual_tuning_20261128/tuning/original_ward_common_zero_geometry.md`,
   section 1: original mass, coupling, current and partition conventions.
