# Real-time convergence and the separated odd test in physical units

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, B09, D07.2–D12, E07 and F01–F03.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [transfer (1)–(6)](wilson_zero_volume_transfer_dec24.md)
and [sectors (1)–(3)](wilson_zero_volume_sectors_dec24.md)
through **a1cb57dbb8a8383666ad302ad003e0214799ca9b**.
Return to the $N^4$ cubes with $0\le m\le1/2592$.
The first two sections take the joint thermal and spatial
limit at one fixed spacing.

## 1. Closed right half-planes

In the thermal units $\operatorname{Tr}V^N=1$ take any fixed
list of bounded physical slice elements $A_0,\ldots,A_k$
of slice §1. For complex gaps $z_i$ with nonnegative real
parts, in units of one time step, the common subsequence
satisfies
$$
 \boxed{\begin{aligned}
 &\operatorname{Tr}\left(A_0 V^{z_1} A_1\cdots V^{z_k} A_k
                    V^{N-\sum_{i\ {\rm gaps}}z_i}\right)\\
 &\hspace{12mm}\longrightarrow
   \langle\Omega,A_0 V_\infty^{z_1} A_1\cdots
                                 V_\infty^{z_k} A_k\Omega\rangle .
 \end{aligned}}                                                     \tag{1}
$$
Convergence is uniform on compact sets of all these variables
jointly. Use strictly positive spectral values for the
imaginary powers, legitimate also in the limit by transfer §2.
The finite-volume trace uses its **remaining complex power**
on the last leg. At $z_i=\mathrm i t_i/a_t$ this gives
the thermal real-time reading of the ordered Heisenberg
operators at successive time differences $t_i$. The ground
subtraction cancels around the thermal trace.

First take purely imaginary powers. The left side is the
Hilbert–Schmidt matrix element between copies of $V^{N/2}$
of the left multiplications by $A_i$ separated by
$\mathcal R^{z_i}$, with $\mathcal R$ from transfer (1).
All powers in this representation are unitary. For a finite
sum $w$ of word vectors the finite spectral measures of
$\mathcal R$ converge to that of $V_\infty$ by transfer §1.
Their moments of every fixed nonnegative integer order
converge as well. The limiting measure has no atom at zero.
For any fixed polynomial $p$ it follows that
$$
 \|(\mathcal R^{\mathrm i t}-p(\mathcal R))w\|_2^2
     \longrightarrow
      \|(V_\infty^{\mathrm i t}-p(V_\infty))w_\infty\|^2
$$
uniformly for $t$ in compact sets. Indeed cut off a small
neighborhood of zero using the vanishing atom and weak
convergence. Control infinity by a moment greater than twice
the degree, then use compactness of the remaining family
of continuous tests. The same statement holds for
polynomials with coefficients continuous in bounded parameters
on a compact set by finite expansion.

Now approximate one power on the rightmost vector, then
successively the powers to its left. On $[0,1]$ first
multiply $x^{\mathrm i t}$ by a continuous cutoff vanishing
near zero. The $L^2$ error is uniformly small for any given
finite set of limiting word measures by injectivity.
Uniform polynomial approximation in $x$ with coefficients
continuous in $t$ follows for example by Bernstein polynomials.
The preceding convergence transfers the norm error to large
finite volumes. Each substitute leaves a finite sum of word
vectors with uniformly bounded coefficients, since
$\mathcal R^l$ prepends $l$ steps. Thus at each next stage
only finitely many word measures are needed. All operations
to the left before substitution cost at most the product of
the remaining insertion norms. The final polynomials use
only transfer (1) at integer gaps. This proves (1) on the
imaginary axes, including the simultaneous compact uniformity.

For completeness write $z_i=x_i+\mathrm i y_i$, $x_i\ge0$.
Fix the other gaps on a compact set. In each variable the
two readings are bounded by $B=\prod_i\|A_i\|$ on every
fixed strip $0\le x_i\le R$ for sufficiently large $N$.
This follows on the finite side by Schatten Hölder with
the real parts as fractions of $N$ and on the limit side
by contractivity. The scalar functions are analytic inside
and continuous up to the boundary. For the finite trace
one can truncate all spectral sums first, using norm
continuity in Schatten classes for the positive real powers
and strong continuity on the imaginary axis, with positive
real power left on the last leg. For the limit use spectral
calculus. If the difference tends to zero uniformly on
compact sets at $x_i=0$, the same is true throughout the
closed right half-plane. Indeed multiply the difference by
$\exp(z_i^2/R^2)$. The left boundary supremum tends to zero
at fixed $R$ by the Gaussian tail. The right boundary has
bound $2e B$. Apply the three-lines inequality for
$0\le x_i\le R/2$, and undo the multiplier on compact
sets. Increase $R$ as necessary and repeat one variable
at a time. This proves (1). The original slice order,
including the contact prescription, has not been changed.

## 2. Relation to the selected vacua

For any fixed compact set of complex gaps, (1)'s right
side is the integral of the corresponding component
reading against $\nu$. First use polynomials, where this
is sectors §1. For imaginary powers repeat the preceding
word approximation in the direct integral norm. For a
fixed word the integrated spectral moments are the bulk
ones, hence the integrated measure on $[0,1]$ equals the
bulk measure. This proves the same approximation and
measurability, also directly by bounded pointwise limits
with continuous cutoffs. Apply the strip argument or
continuous approximation for positive real parts.
The assertion is about the specified vacuum decomposition,
with no selection of a unique vacuum.

## 3. What survives at separated physical times

In either time-first or joint thermodynamic reconstruction,
also on the components above, let $\psi_a$ be **any** odd
vector at spacing $a$, with spectral measure in (6) of
transfer. Set $a_t=a$ and for $s>0$ use
$F_a(s)=\langle\psi_a,e^{-sH}\psi_a\rangle$, with the
component Hamiltonian when appropriate. For $s>s_0>0$,
$$
     0\le F_a(s)
       \le \exp\left[-\frac{c(s-s_0)}a(m+1/\beta)\right]F_a(s_0).
                                                                        \tag{2}
$$
This follows pointwise on the spectral support. With
$\beta=4\log(1/a)$, any finite upper bound on $F_a(s_0)$
forces $F_a(s)\to0$. One needs no bound on $F_a(0)$.
The assertion persists for times rounded to lattice steps
since the difference of the rounded times tends to $s-s_0$.
Mixed matrix elements obey Cauchy–Schwarz after placing
half the propagation on each vector. In particular no
normalization of odd vectors giving finite reflected
norms at **each** positive separation can yield a nonzero
separated limit there along the nonnegative-mass trajectory.

On the simultaneous finite thermal cubes use instead two
odd ordered blocks with a blank time gap $n$ on one side
and $l$ on the other. If the product of the insertion
norms is $D_a$, projecting the blank gaps on the two possible
parity assignments and applying Schatten Hölder gives
$$
             |\text{normalized trace}|
                     \le D_a(p_-^{n/N}+p_-^{l/N}).
$$
One gap has odd propagation in each assignment. From odd
(1) and $\beta\le4\log N$ we have $p_-\le e^{-c N/\beta}$
eventually. If both gaps exceed $\delta/a$ for fixed
$\delta>0$, the right side vanishes whenever
$\log^+ D_a=o(1/(a\beta))$. Fixed powers of $1/a$ and
$\beta$ are allowed. This is a different estimate from
(2), which requires the thermodynamic representation.
For the signed mass interval of
[the negative-side bound (1)](wilson_zero_volume_negative_dec24.md)
use (2) in finite spatial **ground** states with the lower
lattice energy replaced by $\log(1+b)+d/16$. It is at least
$d/16=g^{13/6}/16$ there. These tests exclude a propagating
odd continuum sector on the specified sequences. They give
no exclusion beyond the proved mass ranges.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
