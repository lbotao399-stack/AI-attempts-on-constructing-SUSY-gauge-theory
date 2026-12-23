# Three columns for the two independent Wilson integrations

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 and B08.3.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the original Ward test](wilson_marked_paths_target_dec23.md)
through **b899f00f97b2705f58da7b3c0b0b55b219e2a690**.
Here $W$ denotes the physical Wronskian, not a lift.
Use [the Gram identity (2)](wilson_ward_gram_dec14.md),
blob **1075468f60b03889e0ea8332514c6aca279911af**, and
[Ward secants (2)–(4)](wilson_ward_secants_dec13.md),
blob **4d4076ae3516b42ea1f5d877a5e11deb2d3a573e**.

## 1. A common space and both signs

Let $T'=B^{1/2}KB^{1/2}$ be the original neutral
potential transfer and $\rho'=(T')^N/Z_N$. In its positive
eigenbasis write $\lambda_i$ for the eigenvalues of $T'$,
$w_i=\lambda_i^N/Z_N$. For the electric and full centered
marks $R_{\rm E},R$ take both outputs in the positive
$\gamma_0$ half with the prescribed $N^{-3/2}/g$ profile.
Thus $R=R_{\rm E}+R_{\rm B}$ with the magnetic mark $R_{\rm B}$.
In the entry $ij$ use $E=-\log(\lambda_i/\lambda_j)$ and
the two-weight columns
$$
            U_{ij}=\sqrt{w_i+w_j}\,R_{ij},\qquad
  (U_{\rm E})_{ij}=\sqrt{w_i+w_j}\,(R_{\rm E})_{ij}.
$$
Here and below the output component is a separate spectator.
These are the adjoint readings at $E$ by
[charged curvature §1](wilson_charged_curvature_dec13.md),
blob **d5e40b9498fc15633fd38715fa6cfcecc1bba5a8**.
On any set of energies, the squared norm of $U$ and the real
part of its pairing with $U_{\rm E}$ are the masses of $\mu$
and $\omega$ of Gram (2). The negative half is already included
by reflection in that identity.

Take two copies with independent state and output labels. The
second energy is $E'$. Use $t=N/3$, $x=\sinh E$, $y=\sinh E'$,
$f_t(E)=e^{-tE}/(1+e^{-NE})$ and
$$
  K(E,E')=f_t(E)f_t(-E')-f_t(-E)f_t(E'),\qquad
  h(E,E')=\sqrt{\frac{N K(E,E')}{x-y}} .
$$
Here $K$ with two scalar arguments denotes the spectral difference.
Use the continuous nonnegative square root, including at equal
energies. Indeed with $q=N/6$,
$$
  h^2= N f_{N/2}(E)f_{N/2}(E')
                     \frac{2\sinh(q(E-E'))}{\sinh E-\sinh E'},
  \qquad
  h(E,E)^2=\frac{2N q f_{N/2}(E)^2}{\cosh E}.
$$
Form the three Hilbert–Schmidt columns by entrywise multiplication
on the two copies,
$$
 \begin{aligned}
   \Phi_0&=(x-y)h\,U\otimes U,\\
   \Phi_1&=2x h\,U_{\rm E}\otimes U,\\
   \Phi_2&=2Nxy h\,U_{\rm E}\otimes U .
 \end{aligned}                                                       \tag{1}
$$
Use the left state of each copy as output, retaining both right
states and the two spin outputs as spectators. With the
Hilbert–Schmidt product conjugate linear on the left,
$$
 \boxed{\begin{aligned}
   \|\Phi_0\|_2^2&=NW/g^4,\\
   \operatorname{Re}\langle\Phi_0,\Phi_1\rangle_2
          &=N\widehat\delta/(Z_N^2 g^4),\\
   \operatorname{Re}\langle\Phi_0,\Phi_2\rangle_2
          &=N^2 P/(Z_N^2 g^4).
 \end{aligned}}                                                       \tag{2}
$$
Indeed the first integrand is $N(x-y)K$ in the product $\mu\otimes\mu$.
The others are $2Nx K$ and $2N^2xy K$ in $\omega\otimes\mu$.
These are exactly Gram (2), including both products and every
centered difference. Equal energies contribute zero to all
three Gram integrands. The diagonal convention for $h$ matters in the norms of
the last two columns, which are auxiliary and are used below.
No distinct-energy gap is assumed.

## 2. Lower bound for the whole span

For complex scalars $z_0,z_1,z_2$ put
$\Phi(z)=z_0\Phi_0+z_1\Phi_1+z_2\Phi_2$. Uniformly on the cap,
for all sufficiently large $N$,
$$
 \boxed{\displaystyle
   \|\Phi(z)\|_2\ge e^{-C N}
                    (|z_0|^2+|z_1|^2+N^2|z_2|^2)^{1/2}.}           \tag{3}
$$
Use [Wronskian (4) and §2](wilson_wronskian_rate_dec13.md),
blob **7de8f102acd04694f54dcfcd679f7b35ea09eb36**, and
[threshold (6)](wilson_current_threshold_dec12.md).
There are fixed $0<d<D<\infty$ such that on the positive
interval $I=[d,D]$ the squared norm of any electric and
magnetic combination dominates a fixed positive constant
times its coefficient length squared. This follows by using
(4) there with one fixed positive precision, taking the maximum
upper endpoint over the mass cap and the same positive lower
endpoint. The bound holds already for one chosen output,
by restricting the eight-component list and applying the
adjoint permutation. Thus the same estimate holds in the basis
$U,U_{\rm E}$ since the two coefficient bases differ by a
fixed invertible matrix. Both $\mu(I)$ and $\mu(-I)$ have
a uniform positive lower bound by the two opposite halves.

On $E\in I,\ E'\in I\cup(-I)$ one has $h^2\ge e^{-CN}$
by the displayed hyperbolic formula, since
$\sinh(qr)/r\ge q$ and
$(\sinh E-\sinh E')/(E-E')\le\cosh D$ by continuity.
The bracket on the first copy after removing $h$ is $A+yB_1$,
where
$$
   A=x(z_0 U+2z_1 U_{\rm E}),\qquad
   B_1=-z_0 U+2N z_2 x U_{\rm E}.
$$
Integration over the second copy bounds its squared norm
below by $c(\|A\|^2+\|B_1\|^2)$ at each first entry. Indeed
average one $y$ from each sign conditional on its interval.
The two scalar rows $(1,y)$ are bounded with determinant
of modulus at least $2\sinh d$. The two interval masses
are bounded below. On the first interval, $\|A\|_2^2$
controls $|z_0|^2+|z_1|^2$ by the preceding two-row bound.
Also
$$
  2N|z_2|\,\|x U_{\rm E}\|_{2,I}
       \le \|B_1\|_{2,I}+|z_0|\,\|U\|_{2,I}.
$$
The norm on the left before $2N|z_2|$ is bounded below by
a positive constant, the last norm on the right is bounded
by the original total two-weight estimate. Combining gives
(3). This uses no positivity of a mixed full–electric entry.

## 3. One inverse half step simultaneously on both copies

Write $\rho_2=\rho'\otimes\rho'$ on the two output states.
With $q_N=2N/(N-1)$,
$$
 \boxed{\displaystyle
 \|\rho_2^{-1/(2N)}\Phi(z)\|_{q_N}
                    \le C\|\Phi(z)\|_2 .}                            \tag{4}
$$
In particular the inverse is taken only on this column.
Here is the estimate on the far interpolation boundary.
At $s=1/24$ we first show
$$
       \|\rho_2^{-s}\Phi(z)\|_{1/(1/2-s)}
                   \le C(|z_0|+|z_1|+|z_2|).                         \tag{5}
$$
For either one-copy mark $R_*$ use the sum of two columns
$$
    (\rho')^{1/12} R_* (\rho')^{5/12}
           +(\rho')^{5/12} R_* (\rho')^{1/12} .
$$
It has entries $2\cosh(q E)\sqrt{f_{N/2}(E)}\,U_{*,ij}$
since $\sqrt{w_i+w_j}\sqrt{f_{N/2}(E)}=(w_iw_j)^{1/4}$.
After left multiplication by $(\rho')^{-s}$,
[the two-sided placement (6)](../joint65_20261211/wilson_sheet_rosters_dec12.md),
blob **d30581f9540a39c22c960c63ff601bb0b2b3c38a**, bounds
each norm in (5) uniformly once $1/24\ge2/N$.
Tensoring two such columns multiplies these norms.
The finite spin lists can be added with fixed cost.

To recover (1) multiply entries of these tensor products by
one of $x-y,2x,2Nxy$ times
$$
       \frac{\sqrt{2N\sinh(q(E-E'))/(\sinh E-\sinh E')}}
                        {4\cosh(q E)\cosh(q E')}.                   \tag{6}
$$
As functions of $u=qE,\ v=qE'$ the resulting three multipliers
have uniformly bounded Fourier $L^1$ norms. To verify it put
$S(r)=\sinh(r)/r$, $S(0)=1$. The square root in (6) is
$$
 \sqrt{2Nq}\,
 \left(\frac{S(u-v)}
 {S((u-v)/(2q))\cosh((u+v)/(2q))}\right)^{1/2}.
$$
The two denominator factors inside the root are at least one.
The logarithmic derivatives of $S$ through order two are bounded
by differentiating its integral as the uniform average of
$e^{rt}$ for $-1\le t\le1$, using the tilted mean and variance.
The same holds for $\cosh$. Thus up to two derivatives cost a
fixed factor on the positive expression (6), itself bounded by
$C N e^{-(|u|+|v|)/2}$. Each $N\sinh(u/q)$ and its first two
derivatives cost at most $C(1+|u|) e^{|u|/q}$, and likewise
for $v$. After cancellation of $N$, all three products and
derivatives through order two are therefore bounded in $L^2$
uniformly for $q\ge6$. Fourier Cauchy–Schwarz with
$(1+|\xi|^2)^{-1}\in L^2(\mathbb R^2)$ and Plancherel give
the asserted $L^1$ bounds. Each Fourier character acts by
unitaries on the left and right states of each copy since
$E=-\log(\lambda_i/\lambda_j)$. They commute with the
displayed density powers on their own side. Fourier integration
now proves (5), first on finite compressions and then by
Schatten duality. In particular the unweighted columns are
Hilbert–Schmidt by Hölder.

Interpolate between the actual Hilbert–Schmidt norm and (5)
at parameter $1/(2Ns)$ just as in
[charged tails §2](wilson_charged_tails_dec13.md),
blob **a21f8cd5944653f9018231b703d0e6493feaf300**.
The inverse cost from (3) is at most
$(C e^{C N})^{1/(2Ns)}\le C'$, proving (4), uniformly also
in any near-cancellation among the three columns.

## 4. The mass still tests an angle

For real pairings, the exact mass at regular points is
$$
    N P/\widehat\delta
       =\frac{\operatorname{Re}\langle\Phi_0,\Phi_2\rangle_2}
              {\operatorname{Re}\langle\Phi_0,\Phi_1\rangle_2}.
$$
In particular (3) leaves the sign and possible zeros of
the denominator unresolved. Three orthonormal vectors satisfy
a strict lower bound on every combination and have both real
mixed products zero. This test concerns the logical implication
from a span bound alone. The original physical problem retains
the specific columns (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
