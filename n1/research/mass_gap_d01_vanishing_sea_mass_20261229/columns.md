# The difference of the two columns in the perturbed law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

Use [Start](start.md). Retain the **same** two products on a
common draw
$$
 B=B_{s,N},\qquad T=B_{s,u}M_u V_u\cdots V_{N-1},\qquad F=B-T
$$
as in [Interval (1)–(2)](../overlap_adjoint_20261205/overlap_window_interval_dec28.md).
In particular the comparison is used only to estimate errors.
Neither physical insertions nor incident contacts are defined by $T$.
For any fixed chiral coordinate row $l$ at $s$ put $f=lF$.
We prove
$$
 \|B\|^2\le aP_N,\qquad
 \|T\|^2\le C a(1+N)^{-\delta},\quad\delta>0,\qquad
 \boxed{\ [P_{m,s}(f)]_m\le P_N L^{-u/4}\ }.                       \tag{1}
$$
The first two are deterministic estimates from Interval. The last
holds throughout $0\le m\le a\rho$. Compared with the scalar bound
in [Analytic (5)](analytic.md), the gain in (1) is necessary. We
will pay fixed, arbitrarily large powers of $\rho^{-1}$ from it.

## 1. Only two free indices

Use [Joined §§1–2](../overlap_adjoint_20261205/overlap_window_joined_dec28.md),
[Product §§2–4](../overlap_adjoint_20261205/overlap_window_product_dec28.md)
and [Probe §3](../overlap_adjoint_20261205/overlap_window_probe_dec28.md).
There are two free measured indices of the same chirality and
the mass series of Analytic. The two free odd sources have their
fixed order. The mass is even. All assignments on the two
measured indices use the same gauge and packing choices.
Keep a scalar with free measured indices on its support.
Only the pure mass numerical scalars are extracted here.

In the norms of Joined §2, take $S_j(i)$ for the singleton
cost with **zero mass degree**, $U_j(i)$ for all strictly
positive mass degrees carrying just $i$, and $D_j$ for the
occurrences carrying both measured indices, at all mass
degrees. The sums in the latter two use the radius of Analytic.
For the two-index term fix the first root and sum the other.
For the zero-mass singleton use the full cost of the raw split.
Above $u$ take a maximum over the choices of product for
each index. Write $W_j=\max_i(S_j(i)+U_j(i))$.

On $j+1\to j$, away from the single change of basis at $u$,
we have, for $\eta=1/32$,
$$
 \begin{aligned}
 U_j(i)&\le L^\eta U_{j+1}(i)+p H_{j+1}W_{j+1},\\
 D_j&\le L^{-1+\eta}D_{j+1}
                 +p H_{j+1}D_{j+1}+p W_{j+1}^2 .                 \tag{2}
 \end{aligned}
$$
Here $H_j\le P_N\rho a_j$ bounds the pure mass increments and
$p\le P_N$ may increase by fixed powers. The exact moved raw
term with no mass degree acts on the whole remaining ket by
Product (2). Hence moving it does not create a new free
mass-dependent singleton. Joined §1 applies even in a product
with the unintegrated mass exponential.

For the linear terms, an occurrence carrying one free index
is odd even after every mass insertion. The open factor
$C_J L^{-3/2}$ compensates $L^{3/2}$ on that index. With two
indices use the first-root sum of Joined (4), leaving
$C_J L^{-1}$ including on a scalar with free color. These
linear estimates are on individual input occurrences without
counting their integrated mass positions again. For nonlinear
terms designate the occurrence containing the first free index,
then, if separate, the occurrence containing the second. At
arity $k$ there are at most $k^2$ choices. Each other input is
at a hit of the pure mass norm. The first occurrence takes the
root sum and the other free position is summed as in Joined.
Apply the absolute multilinear estimate of Analytic §1 with
these choices. The series with one designated occurrence and
at least one pure mass occurrence costs at most $p H_{j+1}$
times the designated cost. With two separate designated
occurrences it costs at most $p$ times their product, since
$\sum_{k\ge2} k^2(p_0 H_{j+1})^{k-2}$ is bounded for the
original polynomial $p_0$ after delay. This proves (2)
without induction on the number of mass insertions.
At $N$ both $U_N(i)$ and $D_N$ are zero. All starting
factors are separate on the raw list.

## 2. Summing the estimates

Set $r=\lfloor u/2\rfloor$. Increase $N$ so the multipliers
including $p H_{j+1}$ are at most $L^{2\eta}$ and $L^{-1+2\eta}$
respectively. This small loss is taken **after** fixing $L$.
Use the signed singleton estimate of Interval §3, with the
linear change and the joint terms as in
[Gain §1](../overlap_adjoint_20261205/overlap_window_gain_dec28.md).

For $u\le j\le N$ use $S_j(i)\le C$. Taking the maximum of
the $U$'s first in (2), and dividing by $a_j$, gives a ratio
$L^{-1+2\eta}$ and a forcing $P_N\rho$. Thus
$U_j(i)\le P_N\rho a_j$. The last line then gives
$D_j\le P_N$. At $u$ make the signed difference independently
in each free index, acting on both indices even when in
one occurrence. The matrix and the four choices in this
change have a bounded cost. Use the actual conjugate rule for
$M_u$. The zero-mass singletons now have the signed splitting
of Product (9).

For $r\le j\le u$ set $\omega_j=L^{-3(u-j)/4}$. Then
$$
 S_j(i)\le C\omega_j,\qquad
 U_j(i)\le P_N\rho a_j\omega_j,\qquad D_j\le P_N\omega_j.           \tag{3}
$$
Indeed the singleton bound is the signed one, with both split
terms included. Dividing the positive-degree recurrence by
$\rho a_j\omega_j$ gives ratio $L^{-1+2\eta+3/4}<1$ and
polynomial forcing. The recurrence for $D_j/\omega_j$ has
this same ratio, and its forcing is polynomial since
$\omega_{j+1}=L^{3/4}\omega_j\le1$.

For $s\le j\le r$ send the remaining raw singleton through
the ordinary step. Now $W_j\le L^{2\eta}W_{j+1}$ by the
one-index estimate, with an allowed bounded change at entry.
Thus $W_j\le P_N\omega_r L^{2\eta(r-j)}$. Divide the last
line of (2) by $\omega_r L^{2\eta(r-j)}$. This weight is
at most one throughout the interval. The homogeneous ratio
is at most $L^{-1}$ and the forcing is polynomial. Hence
both $D_s$ and $W_s$ are bounded by
$$
            P_N L^{-3(u-r)/4+2\eta(r-s)}\le P_N L^{-u/4}.
$$

## 3. One positive reading

Both products intertwine the paired antiunitaries. Select $l$
and $\bar l J_{\rm spin}$ at the output, restore the sign of
two odd sources, and multiply by the chirality sign. Finish
with the complete-line row at $s$. The result on integration
is precisely $[P_{m,s}(f)]_m$ in [Source (5)](source.md).
This follows by the same bra substitution as in Gain §2,
now on $U_m\Psi$. The choices are made before contraction
with the arbitrary remaining ket, so none of its occupied
subsets is removed.

At $s$ the fixed-lattice absolute bound of Analytic §3 applies
after extracting the same numerical exponent. The two free
indices require either a joined increment of cost $D_s$ or
two singletons costing at most $W_s^2$. The pure mass terms
have bounded total remaining evaluation and the normalized
divisor there is bounded below. This proves (1). Positivity
is used **after** the signed estimate, so an arbitrary bounded
function of the original draw is now allowed under the
integral of this nonnegative quantity.
