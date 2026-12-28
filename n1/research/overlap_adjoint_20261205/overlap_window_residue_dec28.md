# Two flat readings for the fitted wave and an odd measured coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **a7e8af46723c0a1bdd1ba3c8e949cfea551c8836**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Isometry (1)–(5)](overlap_window_isometry_dec28.md)
  **e5e39506ee4c2425cce3bf2e9c3134696f238e59**.
* [Tangent §1](overlap_window_tangent_dec28.md)
  **50e9ee7f6f6be6e8ea8f33d042fa987b5dd20228**.
* [Pole §§1–3](overlap_window_pole_dec25.md)
  **4aeccfbd196154aa6a6885ee2e334b5fca5e0674**.
* [Mesh §§1 and 3](overlap_deletion_wave_dec28.md)
  **fd21d7e773e1489b33df07043e00ae9acc23fa50**.
* [Loop (1)–(4)](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [Running §§1–4](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Match §§1–4](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Step §§1–4](overlap_window_step_dec25.md)
  **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
* [Thread §§1–4](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Chain (2)–(4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Rectangular (2), (6)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Correction](overlap_occupied_words_erratum_dec28.md)
  **53e2e6e1f8998d8885494506148a3c045ac32ca4**.
* [Bands §§1–2](overlap_occupied_bands_dec24.md)
  **f7332454fb005e30cec2a97a8cb97eaced2631b5**.
* [Lifts §§1–2](overlap_occupied_lifts_dec24.md)
  **fe1f110e8e3131c4253062172201c54d73afc2d4**.
* [Local §1](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Linear §§2–3](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.

## 1. The original fitted wave

Write $n_j$ for the physical side in sites and
$x_j=x+j\ell$ for the running comparison parameter
of Running §1. At fixed period $n_j$ grows exponentially
in $j$, $x_j$ linearly. A scale polynomial $p_j$ as
there is $o(x_j^\epsilon)$ for every $\epsilon>0$.
Use the four-box stationary rows and the **first**
recurrence of Loop (3) in the four-sign version of
Running §3. Write $W_j$ for its flat cover repair of
positive degree, with two and four slots only,
$\zeta_j$ for its wave, and $z_j$ for the actual wave.
Then
$$
 \begin{aligned}
  \|W_j\|_{\rm exp}+|\zeta_j|&\le C_{L,h}/x_j,\\
  |z_j-\zeta_j|&\le p_j x_{j+1}^{-11/8}.
 \end{aligned}                                                       \tag{1}
$$
The norm is the summed one of Loop §4. This uses its
(4) and Running (3)–(4), including the two copies
used in restoring the finite diagonal kinetic condition.

There are bounded real numbers $w_j=O_{L,h}(1/x_j)$ with
$$
     z_j/2=-b_{X,j}/\beta_{j+1}+
                   (w_j-w_{j+1})/2+O(p_j x_{j+1}^{-11/8}).         \tag{2}
$$
Indeed apply the free two-source test of Mesh (2) to
$W_j$ in the cover limit, with $p=\tau(1,1,1,1)$,
$\tau\downarrow0$. Use the actual coefficients of
$W_j$ at this depth and fit. One can first periodize on
auxiliary signed tori tending to infinity. This test
uses the real trace of
$\mathrm i\slashed p(\delta K(p)-\delta K(-p))/2$
divided by 24. Its value on $K_0$ is one. Here $\delta K$
is the linear change of the quotient at the **free**
band. One subtracts the variation of its denominator.
This is a computation of a coefficient, independent of
all conditional physical denominators.

For clarity, the boundedness of this test and the three
terms in the recurrence have the following verification.

* The two legs of a surviving pairing attach to distinct
  slots. They are each a smooth end times one free pole
  plus a regular contraction, by Pole §3. There is at
  most one remaining internal pair, whose symbol costs
  $C_L(1+|k|^{-1})$, integrable with uniformly bounded
  normalized mesh sums. After the sign difference the
  double pole costs one power of $|p|^{-1}$ by oddness
  of $K_0$ and the first derivative of the other factors.
  Position phases use one moment. The external factor
  $p$ gives the bound by $C_L\|W_j\|_{\rm exp}$ and the
  limit exists by differentiability of the regular
  factors and the free slope. Equivalently these are
  Mesh (3) and the period argument of Mesh §3 at degrees
  two and four only.
* The flat transfer $\mathcal T$ of Loop preserves the
  test by the tangent of the exact source substitution.
  Its scalar drops out. On the principal alias the factor
  is $L^{-1} h_L(p/L)^8$ for the centered box symbol $h_L$,
  and $h_L(0)=1$. The factor $L^{-1}$ converts the test
  momentum to $p/L$. Other aliases stay off the pole.
  The wave derivative acts by $K_0$ because the two
  source legs receive $e^z$ in total.
* The reading of $Q_j$ in Loop (2) is $2 b_{X,j}$.
  At a finite auxiliary side the same quadratic
  conditional calculation can first use the source
  quotient. Its first scalar derivative is zero by
  color, and the scalar second derivative cancels.
  The resulting coefficient is the quadratic variation
  of $S K S^T$ with the two path ends, as in Mesh §3.
  The local Taylor coefficient is periodized up to
  exponential winding errors by Step and Match. Passing
  to the cover and then to the soft limit gives the
  claimed value by Tangent §1. The diagonal and
  an axis give the same trace, since with both
  poles amputated the linear derivative pairs with
  the momentum direction twice. Pair flips and axis
  permutations make that quadratic form scalar.

Thus $w_j=w_{j+1}+2 b_{X,j}/\beta_{j+1}+\zeta_j$.
This proves (2) from (1). The soft test has been used
on the already computed comparison. It does not
replace any finite wave condition.

## 2. A test that includes the internal pairings

At one level let $M$ be a translation family of single
odd marks with one Weyl spin and adjoint color index at
the root, as in Thread §1. In row coordinates we map
the two outgoing indices of the chosen Weyl block to
ordered letters, with the color index carried along.
Allow the direct sum of

1. a constant spin matrix $v$ multiplying the unmasked
   raw centered letters $X$ at that root **on the left**
   of the evaluated density,
2. a usual increment of the regular exponent and of
   the exceptional packing entries, as in Local §1.

This notation describes a sum of alternatives. A raw
letter is never silently replaced by a letter projected
on a reference band. Use the norm of Thread with cover
exponent two, divided by $h$ for one odd index, plus
$\|v\|$. Write $P$ for the short one-slot flat constant
reading of Thread, including $v$. It is bounded by a
constant fixed before $L,h$.

Here is a second linear test $P_j^\natural$. Put all
links at identity in the regular increment, include
**all** its supports, evaluate its excitation slots on
the flat reference and include the raw alternative.
An exceptional entry is absent. Write $M_x$ for this
odd operator at root $x$. Identify the two endomorphism
spaces by the paired spin frames of Words. Define
$$
 \begin{aligned}
   U_j(M;p)_{ib}&=-n_j^{-4}
      \sum_{x,z}e^{-\mathrm i p\cdot(x-z)}
          \langle X_{z,b} (M_x)_i\rangle_{\rm free},\\
   P_j^\natural M
       &=\tfrac12\sum_{\epsilon=\pm1}
       \left[U_j(M;\epsilon p) C K_{0,j}(\epsilon p)^{-1}
                            \right]_{\sigma\sigma},\qquad
           p=\pi(1,1,1,1)/n_j .                                   \tag{3}
 \end{aligned}
$$
The bracket in the first line uses the filled-plus
bra divided by its free empty coefficient. In the
second line suppress the identity on color, present
by global gauge covariance. The minus in the first
line orders the observed end first in the two-source
reading. In particular the test of the raw column
$X_\sigma$ is exactly one by Words and Pole (2).
The other letter is always applied on the **left**,
even when $M$ uses operators that could contract with it
by an anticommutator. This is essential to the transfer
identity below. The physical torus contains both signed
test frequencies, and $K_{0,j}$ is invertible there by
Pole (3) for large enough minimum side. The test
intertwines the action on conjugate partner arrays.
Under the antiunitary the frequencies are exchanged,
the paired wedges are fixed,
and both the full pair and the test in the denominator
use the same right-end action. Thus for a **paired**
mark, with a quaternionic raw coefficient and an
intertwining increment, the ratio
averaged over the two signs commutes with the
quaternionic structure on one Weyl block. There is
no such claim for arbitrary complex coefficients.
For example $M=\mathrm i X_\sigma$ gives $\mathrm i$ times
the identity. Matrices on the left pass through the
test on the left for all inputs.

The following bounds hold with $m_L=\lceil L^{1/3}\rceil$,
increasing $h$ after $L$ and then the minimum side,
$$
 \begin{aligned}
   \|P_j^\natural\|&\le C,\\
   \|P_j^\natural-P\|&\le
         C e^{-m_L/2}+C_L h^{-2}+ C_L n_j^{-1}.                    \tag{4}
 \end{aligned}
$$
Here the first $C$ and the one on the cover tail can
be fixed before $L,h$. To see this use the pairing
rule of Pole §3. There is one choice of an attached
slot and one Pfaffian on the remaining slots. The
external contraction in Fourier coordinates has
one pole at most. The multiplication by the inverse
on the right in (3) bounds it uniformly. On a single
slot it gives precisely the corresponding zero-band
component up to $C_L(1+d)/n_j$, $d$ its distance from
the root. Indeed at zero the reference fills minus,
so the surviving projected creations and removals
are just the two raw letters with the rotation of
Words. The regular anticommutator term costs $C_L|p|$,
and the symbol variation and lifted phase cost
$C_L(1+d)|p|$. The phase includes the same transition
sign as the short reading. One may use a shortest
lift with its sign on a long word and just its
absolute value there.

For $m\ge3$ slots the internal expectation is bounded
by $C_L^{m-1}$ by the Gram proof of Mesh §1. The
excitation slots anticommute and their pairing symbol
has norm at most $C_L(1+|k|^{-1})$. Factor it into
two square roots by polar decomposition, with the
phases on the two factors. The normalized mesh mean
of the last majorant is bounded, giving the Gram
bound on the determinant and hence on the Pfaffian.
The $m$ possible external hits and the exponential
in $m$ are absorbed by $h^{m-1}$, leaving $C_L h^{-2}$.
The one-slot long tail uses the cover weight and the
uniform norm of the flat band at zero. This proves
(4). At other allowed momenta, without taking an
inverse of $K_0$, the same argument gives
$\|U_j(M;k)\|\le C_{L,h}(1+|k|^{-1})\|M\|$.

## 3. Exact flat transfer

At the flat unmarked reference perform a zero-wave
rectangular step on $M$ including the multiplication
of its free output index by the flat $S$. Write
$\mathcal F_j M$ for the resulting odd coefficient.
For this calculation ignore perturbations of the
gauge field and use all supports of the flat calculation.
Use either the unmasked raw or the excited input
prescribed in §2. The scalar of the flat reference
cancels in its normalized evaluation. Odd parity
precludes any scalar derivative. Then
$$
       \| P_j^\natural \mathcal F_j M
                    -P_{j+1}^\natural M\|
                  \le C_{L,h}n_j^{-1}\|M\| .                       \tag{5}
$$
Indeed by Chain (4), the two-point matrix in the
first line of (3) on output is exactly $S U_{j+1} S^T$.
This uses the other measured letter on the left of
the resulting coefficient. The rule also follows
by inserting a single odd variable on the ket before
making the two readings. The transfer includes all
contractions in Rectangular (6)–(7). The flat reference
transfers to the next flat reference by Bands. By
signed translations only equal momentum aliases
are needed. For $p$ of (3) the principal alias has
weight $L^{-1} h_L(p/L)^8$, and $p/L$ is the exact
incoming mesh point. The relation
$$
 L^{-1} h_L(p/L)^8 K_{0,j+1}(p/L) K_{0,j}(p)^{-1}
           =1+O_L(|p|)
$$
follows by the common free slope. Every other alias
costs $C_{L,h}|p|\|M\|$ after the multiplication
by $K_{0,j}(p)^{-1}$, using the last bound of §2.
At fixed $L$ summing these estimates proves (5).
In this argument $C$ on the right of $U$ commutes
with the flat $S$.

The test (3) retains the three-slot term produced
by a fluctuation pairing. A short one-slot projection
alone has no identity (5) for that term. Both tests
will be used, (4) for contraction and (5) for the
asymptotic one-step coefficient.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
