# Uniform integrability at the adjoint threshold

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D01–D03. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Target](wilson_electric_time_target_dec22.md).
Keep [energy (1)–(7)](wilson_electric_energy_dec22.md),
including the spin comparison (1).

## 1. Columns from a bounded time interval

Take a fixed interval of $s$ transitions with two spatial end
slices, in spatial centering. On it allow a polynomial with
fixed support, degree and bounded coefficients in unscaled
link entries and scaled elementary differences
$(U_f-1)/\sqrt h$, including conjugates. Use one open adjoint
at site $o$ on the output end, no input charge. Require the
indicated covariance under all site rotations. Use the
ordinary transfers and the original time-link integrations.
Write $M\Lambda^s$ for the resulting interval, so that the
column for comparison is $M$. For $s=0$ use the elementary
multiplication with that free adjoint. The following two
properties will be used:
$$
 \boxed{\begin{aligned}
 \|M\|_w&\le C_M,\\
 \lim_{\delta\downarrow0}\limsup_{N\to\infty}
       \sum_{\substack{i,j:\ r\ge 1-\delta\\{\rm eigenstates}}}
                          w_j |M_{ij}|^2 &=0 .
 \end{aligned}}                                                       \tag{1}
$$
The first inequality is for large $N$. These properties apply
also to a fixed finite sum of such columns.

Indeed on the interval fix the temporal links to identity
by successive site rotations, leaving the exterior holonomy.
In this gauge expand the polynomial as products of spatial
multipliers on the slices. Each intermediate unprojected
$T'$ can be used with the open indices carried as constant
finite tensors. To see this directly, transform each spatial
array by the ordered product of preceding time links, and
conjugate the Fock indices by the corresponding site action.
The internal rotations cancel. The end rotations act trivially
on the input singlet and jointly on the output singlet with
its open adjoint. This also gives the representation for
reflected intervals. The crude multiplier cost is at most a
fixed power of $1/h$. Hence (3) of energy holds by (2) there
and Schatten Hölder, with $s$ increased to one for $s=0$.

For a nonnegative **fixed** integer $k$, the nonnegative moment
$$
 \sum_{\substack{i,j\\{\rm eigenstates}}}
           w_j r^k |M_{ij}|^2
   =\frac{\operatorname{Tr}\!\left[
       (M\Lambda^s)^\dagger T_o^k(M\Lambda^s)\Lambda^{N-2s-k}
                                  \right]}{Z_1}                      \tag{2}
$$
is a single signed gauge reading. The two intervals are joined
by an adjoint path of length $k$. At $k=0$ the two adjacent
multipliers act on the same spatial configuration. Taking the
adjoint reverses slices and conjugates polynomial coefficients
with all arguments interchanged according to the reversed
paths. This follows from the self-adjoint kinetic kernel and
the real scalar link coordinates, with $B^{1/2}$ on each end.
The resulting scalar fits [the patch limit (1)](../joint65_20261211/wilson_patch_limit_dec12.md),
blob **626607a1cbf3dc60934ca61aba658e8ec6a4ce16**, for each
fixed $k$ separately. In particular the moment at zero is
bounded. At fixed $k$ the limit is the Wick reading with
unscaled links set to identity and the infinite-lattice curl
projection as covariance. The finite Fourier sums converge
by boundedness and continuity away from zero.

That limiting moment tends to zero as $k\to\infty$. Each
separate endpoint has zero free mean because it transforms
as an adjoint under simultaneous rotation, while the Gaussian
law is invariant. Every other Wick term has a cross contraction,
which tends to zero by Fourier integrability of the projection.
There are finitely many endpoint contractions independently
of $k$ since the **unscaled** connecting path becomes identity.
This argument is uniform in bounded coefficients at fixed
patterns by finite dimensionality. Bound the second line of
(1) before the limits by $(1-\delta)^{-k}$ times (2), send
$N$ to infinity, then $\delta$ to zero and finally $k$ to
infinity. No rate uniform in the width of the patch theorem
has been used.

## 2. One electric transition

With the spatial multiplications $P,J$ of energy §2 put
$$
 X=h^{-1/2}J^\dagger T_{xy} P\Lambda^{-1}.
$$
This is exactly the scaled temporal imaginary quaternion
transported at the output end by (5) there. It obeys (1) and
(3) of energy. Fix a number $0<\kappa<\min(1/4,\gamma/4)$,
where $\gamma$ is from (2) of energy. We prove
$$
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\limsup_{N\to\infty}
       \sum_{\substack{i,j:\ 1-\delta\le r\le1-\kappa h\\
                              {\rm eigenstates}}}
                  \frac{w_j |X_{ij}|^2}{1-r}=0 .}                  \tag{3}
$$
In particular the denominator is inside the sum. The rest at
$r>1-\kappa h$ will be estimated in each time power without
ever dividing by $1-r$ there.

For the trial $A$ of energy (7) let $L=P-A$ and put
$S_o=t-\mathcal R_o$ with the same $t=1-(1/2-\epsilon)h$.
The identity $J^\dagger P=0$ gives
$$
 \begin{aligned}
 \sqrt h X
   &=-J^\dagger S_{xy} A-S_o(J^\dagger L)-hY,\\
 Y&=h^{-1}(T_o J^\dagger-J^\dagger T_{xy})L\Lambda^{-1}.
 \end{aligned}                                                       \tag{4}
$$
In fact $J^\dagger S_{xy}L-S_o(J^\dagger L)=hY$.
The column $Y$ satisfies (1) **with no power of $h$ lost**.
In temporal gauge the transfer kernel at output $U$ and
input $V$ includes the difference $J(V)^\dagger-J(U)^\dagger$
on the static indices. The kernels on the other factors
are identical, since both act by the same unrestricted $T'$
on their singlet inputs. The spatial matrices commute across
the respective $B^{1/2}$ factors. Expand this difference
by replacing each link of the fixed polynomial one at a time.
Each $V_f-U_f$ on an oriented spatial bond equals
$(V_f U_f^{-1}-1)U_f$ and therefore supplies one temporal
face difference. The other factor $L(V)$ supplies a spatial
one by energy §3. Thus $Y$ has two scaled differences in a
fixed patch. For a description without time gauge insert the
actual temporal parallel transports between corresponding
indices on the two slices. This changes each link difference
to the difference from its temporal transport, hence the
same telescoping gives the actual based face. The net output
is the single adjoint at $o$. Neither a bound on an inverse
fermion matrix nor independence of the two differences is
needed.

## 3. The low spectral interval

Take $0<\delta<1/8$ fixed and $N$ large. Choose a smooth
$0\le\chi\le1$ equal to one when $\kappa h\le1-r\le\delta$,
zero outside $\kappa h/2\le1-r\le2\delta$, by multiplying
two rescaled smooth cutoffs. Use the column and number
$$
 M=\frac{\chi(\mathcal R_o)}{1-\mathcal R_o} X,\qquad
 E=\langle M,X\rangle_w
   =\sum_{\substack{i,j\\{\rm eigenstates}}}
                  w_j\frac{\chi(r)}{1-r}|X_{ij}|^2 .
$$
The multiplier is extended by zero across $r=1$. Its first
two derivatives in $\log r$ cost at most $C_{\kappa,\delta}h^{-3}$
including the function itself. Thus (3) of energy holds for
$M$ by the Fourier estimate there. Its support gives
$$
 \begin{aligned}
 h\|M\|_w^2&\le2 E/\kappa,\qquad
       \langle M,(1-\mathcal R_o)M\rangle_w\le E,\\
 \|S_o M\|_w&\le C_\kappa\sqrt{\delta E}.
 \end{aligned}                                                       \tag{5}
$$
For the last inequality use $|t-r|\le(1+1/\kappa)(1-r)$
on the support. Energy (6) gives
$$
        \langle JM,(S_{xy})_+ JM\rangle_w
                              \le C_{J,\kappa} E+O(e^{-cNh}).
$$
Indeed the negative part costs an exponentially small error
by the last trace in energy (2), choosing the same threshold
as in its §3. The multiplicative constant here is independent
of the trial and of both $\epsilon,\delta$. The exponential
rate and start of the estimate can depend on those data.

Pair (4) with $M$. Apply Cauchy–Schwarz in the positive
and negative parts of $S_{xy}$ separately. Use (7) of
energy for $A$, again bounding its negative part by (4)
there. Move $S_o$ to the test in the second term. Finally use
the support of $M$ on the third. After division by $\sqrt h$,
$$
 E\le
  \left[
    C_{J,\kappa}\sqrt{2\epsilon+o(1)}
   +C_{A,\kappa}\sqrt\delta
   +\sqrt{2/\kappa}\,
      \|\mathbf1_{\{r\ge1-2\delta\}} Y\|_w
  \right]\sqrt E+o(1).                                               \tag{6}
$$
For fixed $\epsilon,\delta$ the right coefficient is bounded.
The positive root bound for this quadratic inequality first
bounds $\sqrt E$, including when $E=0$. Take the upper limit
in $N$, then send $\delta$ down to zero using (1) at the
fixed trial. Finally send $\epsilon$ down to zero. This proves
(3). In particular an $O(h)$ bound on the excess in energy
(7) with no arbitrarily small coefficient would have yielded
only boundedness in this argument.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
