# Low transfer energies of the dressed Wilson rows on the original cube

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D01, D02, D04 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the cube](wilson_slice_target_dec23.md) and
[the common run and frame prescriptions](wilson_slice_rows_dec23.md)
through **7687fce877efcb0eaa24ac7fddc5221d73b74c72**.
We also allow the smaller spatial cubes
$$
                        3^{\lfloor3j/4\rfloor}\le b\le3^j
$$
for any ternary power $b$ throughout the prescription. At the
lower end the physical radius is bounded by $C a^{1/4}$.

## 1. The middle of the thermal circle

Take one spatial ordinary row at one time with the physical
factor $a$ for **time integration** kept outside. In other words
the spatial weight per site is $a^{3/2}$. Write $A$ for its
single coherent multiplication on the enlarged space of
[path §2](wilson_thermal_path_dec20.md).
Its norm is at most $C$ by the spatial counting norm.
Write $T'=GG^\dagger$ there and $\rho_s=(T')^N/Z_1$.
Here $\|\cdot\|_2$ on operators denotes the Hilbert–Schmidt
norm. Then
$$
 \boxed{\displaystyle
  \|\rho_s^{1/4} A\rho_s^{1/4}\|_2^2
       =\operatorname{Tr}\rho_s^{1/2}A^\dagger\rho_s^{1/2}A
       \le C N^{-1/10}.}                                           \tag{1}
$$
Only one of the two occurrences of the spatial row needs to
be expanded. Keep the other as the bounded operator $A^\dagger$
on the enlarged space.

Indeed, split $A$ by [rows §2](wilson_slice_rows_dec23.md)
with $L=\lceil\beta^3\rceil$. The omitted row has norm at most
$C\sqrt{L/b}$. For a retained group, separate the nine adjoint
entries. Subtract a left translate in its segment and average
over the translate. The Haar average of each entry vanishes.
By [path §5](wilson_thermal_path_dec20.md) each difference is
$P H+(1-P)H P$ with $P$ the angular projection in that proof
and $H$ the difference itself. Its norm is at most a constant
times the group row bound. On either side the cost of $P$ is
$$
    \|P\rho_s^{1/2}\|_2^2
      =\|\rho_s^{1/2}P\|_2^2
      =\operatorname{Tr}\rho_s P
      \le C\left(\beta^{31/32}/N+e^{-cL/\beta}\right).
$$
This follows from path (6) with the actual thermal divisor.
Apply trace Cauchy–Schwarz with the other half of the density
and $A^\dagger$ bounded in operator norm. This argument needs
no representation of the adjoint as an independently inserted
Grassmann variable. As in rows (3), the group norm bounds
have bounded square sum. The result including the omitted set
is at most
$$
 C\sqrt{L/b}
   +C\sqrt{(1+\log b)(ab)^{-3}}\,
                    (\beta^{31/64}/\sqrt N+e^{-cL/(2\beta)}).
$$
Now $b\ge c a^{-3/4}$, so $(ab)^{-3/2}\le C N^{3/8}$
and $\beta\le C\log N$. This proves (1), uniformly on the
whole mass interval even for rows and frames varying with the
cutoff.

## 2. Absolute energy sums at physical separations

In an orthonormal eigenbasis on the support of $T'$ write
$\lambda_i$ for its eigenvalues, $w_i=\lambda_i^N/Z_1$,
$E_{ij}=-\log(\lambda_i/\lambda_j)$. Use the two-weight
measure of the row as in [current threshold §2](wilson_current_threshold_dec12.md).
Thus the mass on a set of energies is the sum of
$(w_i+w_j)|A_{ij}|^2$ over its pairs of states.
Zero eigenvalues do not contribute to separated readings.
The total mass is at most $2\|A\|^2$. Set
$$
                       u=\frac{\log N}{10N}.
$$
Then
$$
 \boxed{\displaystyle
 \sum_{\substack{i,j\ {\rm states}\\ |E_{ij}|\le u}}
               (w_i+w_j)|A_{ij}|^2\le C N^{-1/20}.}                 \tag{2}
$$
In fact $w_i+w_j=2\cosh(NE_{ij}/2)\sqrt{w_iw_j}$ and
the sum of $\sqrt{w_iw_j}|A_{ij}|^2$ is (1).
Thus the controlled interval contains every fixed bounded
physical energy range eventually, since $u/a=\log N/(10d)$
tends to infinity.

Let $A,B$ be the prescribed spatial rows at two distinct
times with forward separation $l$, $1\le l<N$. Up to the
ordering sign their trace is the sum of
$w_j e^{-l E_{ij}} B_{ji} A_{ij}$. With
$r=\min(l,N-l)$, term by term
$$
      w_j e^{-lE_{ij}}\le (w_i+w_j)e^{-r|E_{ij}|}.
$$
Cauchy–Schwarz in the two-weight measures on the reflected
sets gives
$$
 \boxed{\displaystyle
 \sum_{i,j\ {\rm states}}
       w_j e^{-l E_{ij}} |B_{ji} A_{ij}|
              \le C(N^{-1/20}+e^{-r u}).}                           \tag{3}
$$
This controls the total variation in energy, including arbitrary
bounded spectral multipliers of modulus at most one. At a fixed
positive physical cyclic separation the right side tends to
zero. At equal times keep the single coherent insertion with
the joint contacts. Its absolute reading is at most $C$.
After the two time integrations on a compact support, the
absolute sum over all separated pairs and the absolute diagonal
cost together are bounded by
$$
       C\left(N^{-1/20}+a+\frac{2a}{e^u-1}\right)
                 \le C'\left(N^{-1/20}+\frac d{\log N}\right).
$$
One time contributes bounded physical length. For the other
there are at most two sites per positive cyclic distance.
The estimate is for physical **transfer** energies and the
specified dressed rows. It makes no assertion about unsigned
inverse moments of the history matrix or the relative signal of
the local clover–gluino current.

## 3. All orders by interpolation

For any $0<r\le N/2$, the three-lines inequality for Schatten
norms gives
$$
 \left\|\rho_s^{r/(2N)} A\rho_s^{r/(2N)}\right\|_{N/r}
             \le C \exp[-r\log N/(10N)].                           \tag{4}
$$
For detail first work on a finite positive spectral truncation.
Interpolate $\rho_s^{z/4} A\rho_s^{z/4}$ between operator norm
at real part zero and (1) in Hilbert–Schmidt norm at real
part one. The imaginary powers are unitary. At
$\theta=2r/N$ the exponent is $2/\theta$. Equivalently pair
against a dual matrix of norm one at exponent $2/(2-\theta)$.
Retain its two singular frames and raise every nonzero singular
value to the power $(2-z)/(2-\theta)$. Its trace norm at the
left boundary and Hilbert–Schmidt norm at the right are one.
The scalar three-lines inequality yields (4). Extend by spectral
exhaustion, using Schatten Hölder with the two density powers.

For a time assignment in [rows (2)](wilson_slice_rows_dec23.md)
let $r$ be the distance of its first ordinary tag from the nearest
other tag time or prescribed multiplier time, capped at $N/2$.
If $r>0$ assign $r/2$ powers on either side to (4).
All normalized remaining powers of total length $N-r$ cost
one by Hölder. If $r=0$ use the joint coherent bound.
For fixed other times the decay factor is bounded by
$N^{-1/20}$ plus a sum of at most $p-1+q$ exponentials
in the corresponding individual cyclic distances. Summing as
for (3) proves
$$
 \boxed{\displaystyle
   |A_p|\le C^p\left[N^{-1/20}+(p+q)\frac d{\log N}\right],
   \qquad
   \|H-H_\emptyset\exp(\xi^T M\zeta)\|_r
       \le C_R\left[N^{-1/20}+(1+q)\frac d{\log N}\right].}         \tag{5}
$$
The exterior subscript again denotes the tag radii.
Here $p\ge1$ for the first inequality. The second follows
by the absolute exponential majorant of rows §3. Both
[terminal estimates](wilson_slice_terminal_dec23.md) continue
to hold with this new error in place of the bound from rows,
including on the smaller cubes. Indeed the proof of terminal
(3) used only the same bound on the single-time counting norm
and kept the source-free intervals about the grid times.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
