# Sharp Wilson intervals at fixed spacing

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, C14.2, C18, D01.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [target (1)](wilson_zero_volume_target_dec24.md)
and [infinite §1](wilson_zero_volume_infinite_dec24.md)
through **113a21ae453055bd3ba6b12dda621347f0e1ecff**.

## 1. A deterministic bound on every interval

Uniformly on **all** link fields, for real $s$, $0<\delta<1/2$,
all signs and the larger interval $|m|\le1/2592$,
$$
 \boxed{\displaystyle
  \frac1{12V}\operatorname{Tr}
     \mathbf1_{[s-\delta,s+\delta]}(|D|)
       \le C\left(\frac1{1+\log(1/\delta)}+\frac1N\right).}        \tag{1}
$$
This concerns the counting measure of the spectrum. It uses
neither positivity nor probability. It is useful away from
zero, where the low tail in spectrum (1) need not be small.

First cut the lattice across one coordinate, say time.
Use the two projectors $P_\pm=(1\pm\gamma_0)/2$. Write $u_l$
for the whole slice at time $l$, with counting norm.
Put $A=\gamma_5D$, take a real $t$ with $|t|\le20$, and set
$f=\gamma_5(A-t)u$. With $T_0$ transporting from the next
slice and $T_0^\dagger$ from the preceding slice, the equation is
$$
     f_l=B_l u_l-P_- (T_0u)_l-P_+(T_0^\dagger u)_l ,
$$
where $B_l$ is the on-slice part of $D-t\gamma_5$.
It has uniformly bounded norm. Its compression on the
negative spin projection equals
$$
     P_-B_lP_-=
     P_-\left(1+m+\sum_{\nu\ {\rm spatial\ axes}}
        (1-\tfrac12(T_\nu+T_\nu^\dagger))\right)P_-
                  \ge (1+m)P_- .
$$
Indeed $\gamma_5$ and every spatial gamma interchange the
two spin projections. Apply $P_+$ one slice above $l$ and
$P_-$ on $l$, using unitarity on the connecting bonds:
$$
 \begin{aligned}
     \|P_+u_l\|&\le\|f_{l+1}\|+C\|u_{l+1}\|,\\
     (1+m)\|P_-u_l\|&\le\|f_l\|+C\|P_+u_l\|+\|u_{l+1}\| .
 \end{aligned}                                                     \tag{2}
$$
In particular any vector supported on at most $L$ consecutive
time slices, leaving at least two empty ones, satisfies
$$
                 \|u\|\le e^{C_0 L}\|(A-t)u\| .                    \tag{3}
$$
Iterate (2) from the empty slice at the upper end. The factor
from summing over the slices is absorbed by increasing $C_0$.
The argument also excludes compact time support of an exact
eigenvector on an infinite cylinder. It allows the spatial
slice to be infinite whenever the vectors are square summable.

For $2\le L\le N/2$, take $\lceil N/L\rceil$ consecutive
intervals partitioning the time circle with lengths differing
by at most one. Impose zero on the last two slices of each
interval, or the whole interval if shorter. These constraints
remove dimension at most $24 N^3\lceil N/L\rceil$. On the
remaining space the separate time supports after applying
$A-t$ are disjoint. Sum the squares in (3). On the spectral
space of $A$ for $[t-\delta,t+\delta]$ the opposite bound
$\|(A-t)u\|\le\delta\|u\|$ holds. If
$\delta e^{C_0 L}<1$ its dimension cannot exceed the removed
dimension. Take
$$
      L=\left\lfloor
          \min\left(N/2,\frac{\log(1/\delta)}{2 C_0}\right)
        \right\rfloor .
$$
Use the trivial dimension bound if $L<2$. Since $|D|=|A|$,
two intervals centered at $s,-s$ suffice. All intersecting
centers are within the bound on $|t|$ by the stencil norm.
This proves (1). Only two cut slices per interval are needed.

## 2. No mass at a specified endpoint in the limiting local measure

For the actual probability at $m\ge0$, or for the pure
probability, translation and (1) give, for $P$ on $M$ sites,
$$
 \mathbb E\operatorname{Tr}P\mathbf1_{[s-\delta,s+\delta]}(|D|)P
   \le C M\left((1+\log(1/\delta))^{-1}+N^{-1}\right).             \tag{4}
$$
At a fixed spacing in any limit of infinite §1 remove $1/N$.
Use a continuous majorant supported on an interval of twice
the width, then adjust the constant for $\delta\ge1/4$.
In particular the limiting spectral projection vanishes
almost surely for **each prescribed** $s$ by taking all
coordinate vectors. The exceptional null set can depend on
$s$. This conclusion does not exclude point spectrum at
random energies.

The entries of $\mathbf1_I(|D|)G$ and their finite-volume
counterparts therefore obey the convergence in infinite §1
for every interval $I$, with either endpoint convention.
For clarity first cut off $G$ at $|A|=\epsilon$ as in that
proof. Smooth the interval indicator only within $\delta$
of its two endpoints. The squared error in each row of the
product is bounded by $\epsilon^{-2}$ times the corresponding
diagonal of the spectral projection on those neighborhoods.
Apply (4), then remove the cutoff by spectrum (1).
The same conclusion holds in expectation on products
including local bounded Borel multipliers, uniformly over
endpoints in a fixed number of intervals. Indeed the
continuously smoothed tests at fixed $\epsilon,\delta$ are
a precompact family in the uniform norm, so finite nets
suffice before taking the limits. For products use the
bounded higher moments of infinite §1. This includes
intervals reaching the origin.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
