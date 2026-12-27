# Bounded insertions of completed products between two time planes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Local (1)–(4) and corollary](overlap_diagonal_density_local_dec26.md)
  **35515869cc1bde938293cc00fcd9a11ad9090df2**.
* [Norm (1)–(7)](overlap_diagonal_density_norm_dec26.md)
  **9aa07406d81c0526053dc4e3a9777ad3fe560c8b**.
* [Operators §§1, 3–7, (1)–(10), (19), (24)–(28)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Reflection §§4–5, (10), (13)–(14)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.

## 1. Local tests for the operator norm

Use the zero-energy-density selection and hypotheses of
Local. The massless adjoint Majorana overlap has four
antiperiodic spin axes, periodic SU(2) links and trivial
center background. The original normalization retains
all saturations, taking the cutoff limit before the
period limit. By Local the Hilbert space $\mathcal H$
of completed products is the one of Operators. Use
$H,\mathbf P$ for the translation generators and
$\Omega$ for the vacuum. By Positive energy §3 the
closed charges agree too.

**Lemma.** The identity and separated words supported
in any nonempty open subset of positive time span a
dense subspace. Strictly ordered disjoint time intervals
for the fields suffice.

*Proof.* Use the centered fields of Operators, and
fix the list of field components in any order. For
strictly increasing positive times, the point vector
of Operators (26) is real analytic in the points
in Hilbert norm. In fact write each spatial shift
between adjacent fields by translation invariance,
keeping the initial spatial shift. Split each positive
time interval into thirds. At real arguments the
two thirds next to the fields supply the heat
factors of Operators (24), including the available
heat on the vacuum at the right end. The middle
third with sufficiently small complex changes of
the interval and spatial displacement is a norm
holomorphic bounded multiplier by $H\ge|\mathbf P|$.
The first interval is treated in the same way.
This gives a bounded holomorphic product locally
about each real configuration.

A vector orthogonal to the stated words pairs to
zero with these point vectors in the open subset
by smooth approximation there, using Operators
Lemma 2(c). It thus pairs to zero throughout the
connected domain of strictly increasing positive
times. Permute the field order as needed and apply
the density in the same lemma. The identity covers
the empty word. No uniqueness of the vacuum is
used. $\square$

Let $E$ be a completed product with smooth joint test
supported strictly inside $0<x_4<\tau$ in every
position. Use $\mathbf O(E,\tau)[F]=[E T_{\tau e_4}F]$
of Positive energy (6), with $T$ denoting translation
and $e_4$ the time direction. Its formal adjoint on
the invariant domain $\mathcal D_0$ of completed
classes is $\mathbf O(E',\tau)$ with
$E'=\Theta(T_{-\tau e_4}E)$ and $\Theta$ time
reflection. The positive symmetric product $B$ of
this adjoint with $\mathbf O(E,\tau)$ preserves
$\mathcal D_0$. For $\psi\in\mathcal D_0$ and
$n=2^j$ use Operators (19),
$$
 \|\mathbf O(E,\tau)\psi\|^2
    \le \|\psi\|^{2-2/n}\langle\psi,B^n\psi\rangle^{1/n}.
                                                                    \tag{1}
$$
All powers here are algebraic on $\mathcal D_0$.
The expectation on the right has $2n$ intervals
of length $\tau$ alternating $E'$ and $E$, between
the reflected input and the input shifted by
$2n\tau$ in time. This follows by composing on
that domain, with no permutation inside a slab.

It suffices to bound (1) on the dense set of the
lemma in a small open box. Indeed if the bound there
gives a bounded extension $A$, then on all of
$\mathcal D_0$ the formal adjoint equals $A^*$ by
testing on that dense set. Pairing again identifies
$\mathbf O(E,\tau)$ on $\mathcal D_0$ with $A$.

Inequality (1) also holds for all integers $n\ge1$.
Indeed $a_l=\langle\psi,B^l\psi\rangle\ge0$
satisfies $a_l^2\le a_{l-1}a_{l+1}$. For odd $l$
use the scalar product, and for even $l\ge2$ use
the positive form of $B$ on successive powers of
$B$ applied to $\psi$. If any $a_l$ with $l\ge1$
vanishes then $a_1=0$. Otherwise multiply the
successive ratio inequalities to get (1).

## 2. Boundedness and smooth dependence on the test

**Proposition.** For a fixed list and compact set
of positions in the open slab there are a finite
order $r$ and a constant $C$ such that for its
joint test $\Phi$
$$
          \|\mathbf O(E,\tau)\|\le C\|\Phi\|_{C^r}.
                                                                    \tag{2}
$$
The operator is the closure on $\mathcal D_0$.
If the test support has distance greater than
$u>0$ from both time planes, then
$$
 \mathbf O(E,\tau)
     =e^{-uH}\mathbf O(T_{-u e_4}E,\tau-2u)e^{-uH}.
                                                                    \tag{3}
$$
In particular any prescribed nonnegative powers of
$1+H$ on both ends give a bounded operator, with the
same type of estimate.

*Proof.* First use tensor tests on fixed small
boxes and a product of the norms of their individual
profiles in (2). Choose an allowed cell side
$\ell=3^i/2$ so large that all spatial projections
fit strictly inside one spatial cell, and there is
an integer $m$ with
$$
       \sup x_4<\tau'=\ell/m\le\tau ,
$$
where the supremum is over all positions in the
fixed compact boxes. This is possible since the
length of the interval for $m$ grows linearly in
$\ell$. Work first at $\tau'$. At $\tau$ multiply
the resulting operator on the right by the
contraction $e^{-(\tau-\tau')H}$.

In (1) take $n$ a multiple of $m$. Use cells with
an initial face at time zero, after shifting the
entire geometry to the grid as in Norm §1. Each
successive time cell contains $m$ slabs, all with
the stated margin from the faces. Choose the small
box of §1 strictly inside the first cell, so after
the terminal translation and the initial reflection
the two endpoint words each have one separate cell.
The number of interior cells is $2n/m$.

Here is the cell estimate used in this argument.
At fixed $n$ and period large enough for the
configuration, the chessboard inequality of Limits
§4 bounds an assignment by the product, over its
occupied cells, of the respective filled values in
absolute value to the power $1/M_{\rm c}^4$, with
$M_{\rm c}=d/\ell$ for period $d$. For one cell
of fixed list and margin the rooted filled value
is bounded by the product of finitely many profile
norms times a fixed constant by Limits §§3–4.
One may use the whole list in the cell as a single
group, including all internal coincidences. Thus
the constant for an interior cell is independent
of the lists in either endpoint cell. To use the
translation-corrected products expand their scalar
change inside **each** cell. By Translations (5)–(7)
this is a finite sum with the same product bounds on
the deleted profiles, and no term crosses a face.
The constants for the corrected cells are uniform
in their lattice translates by (4) there. There
are just two possible interior patterns up to such
translations. Equivalently take the limits first for
each fixed assignment before summing its finitely
many terms. This also works for linear combinations
by the triangle inequality per cell. Only the
continuum functional is shifted to put the initial
plane on the grid. No arbitrary translation
invariance of the uncorrected cutoff is needed.

Consequently, with $f_l$ the individual profiles,
$$
  \langle\psi,B^n\psi\rangle
   \le C_\psi
    \left(C\prod_{\substack{l\\\mathrm{labels\ of}\ E}}
                          \|f_l\|_{C^{r_0}}\right)^{2n}
                                                                    \tag{4}
$$
for a finite order $r_0$ depending on the interior
list and $m$ alone. Constants per interior cell are
absorbed into $C$. The endpoint constant may depend
on the chosen expression for $\psi$ but is independent
of $n$. Indeed the endpoints are fixed words with
fixed margins, and a finite sum for $\psi$ gives
only finitely many pairs of such words. This estimate
takes the cutoff and period limits for each $n$
before $n$ tends to infinity. By (1) and the dense test
argument of §1, the required tensor
bound follows.

For $p$ positions use the Fourier argument in Local
§2, now in the Banach space of bounded operators.
Order $r=pr_0+4p+2$ suffices on each product box.
A finite partition gives (2) on the stated compact
set. Pairing on $\mathcal D_0$ identifies the limit
by distributional continuity with the original
operator. The formal adjoint reasoning again
applies. The empty list inserts $e^{-\tau H}$.
Finally (3) follows by composition on $\mathcal D_0$
and boundedness. $\square$

## 3. A small operator from the tuned cluster

Choose $\tau=\ell=3^i/2$ and a single spatial cell
such that the fixed regions for $X_o$ and $W$ of
Norm §1 fit with a positive margin inside this
four-dimensional cell. Make the common translation
to grid faces **before** choosing the coefficients
of $X_o$. In the notation of Norm (2),
$$
          \|\mathbf O(X_oW,\ell)\|
               \le C_W M^{-\varpi_{\mathbf n}-1/2}.
                                                                    \tag{5}
$$
Indeed apply (1) with just one slab per cell.
The cells at the ends have the fixed bounds of
§2. For a tensor exterior $W$ expand its translation
correction as in Norm §4. For each resulting sublist
the whole interior cell with $X_o$ and that sublist
uses Norm (6) before the chessboard root. It is
essential to keep $X_o$ together in this bound.
For the reflected pattern the same estimate holds.
The reflection of the cell in its midplane is a
common grid reflection since $\ell/a_0$ is even.
Full shifts by $\ell$ are grid translations, so
the required repeated copies at fixed cutoff are
exactly transports of that cell and its coefficients.
In the limiting hierarchy the inverse numerical
change of Norm §4 gives the same transports. No
tuning at fractional positions or choice depending
on $n$ in (1) is used. One may take a common
subsequence for all these fixed finite assignments
by the coefficient limits of Norm §4.

Replacing the interior factor on the right of
(4) by the right side of (5), (1) gives (5)
after taking the root. The joint exterior follows
by the summable Fourier estimate of Local §2,
now using (2) to identify its operator limit
at each fixed $q$. The conclusion is for the
indicated fixed cell width. There is no claim
of uniformity as the two bounding planes approach
the insertion.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
