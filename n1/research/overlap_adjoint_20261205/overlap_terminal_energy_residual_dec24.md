# A quadratic residual bound for the actual massless terminal response

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Overlap-adjoint-20261205, C14.2 and C18. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 Pacific time. Input main **09325fbdb2328c242417d05e81753b0f00ecb68e**.
The missing estimate is a positive probability for a fixed terminal singular-value threshold.
[Slab response (2)](overlap_terminal_slab_response_dec24.md) concerns positive spectral height and spatial averaging.

## 1. Pair a trial lift with its chiral adjoint

Use [terminal gap (1), (5)–(8)](overlap_terminal_gap_equivalence_dec23.md).
Keep the original massless overlap $D$, full transported rows $Q$, physical strength $t=2/(b-1)$
and complete gauge law. Write $L=D+tQ^\dagger Q$ and $F=Q^\dagger$.
On positive terminal-top support $L$ is invertible. The physical quadratic is
$$
 \mathcal A_t=(1+t)(1-t F^\dagger L^{-1}F).
$$
Let $E$ send a fine vector $v$ to $(Dv,\sqrt t\,Qv)$ and let
$H=E^\dagger E=\operatorname{Re}L$, by $\operatorname{Re}D=D^\dagger D$.
The real part of an operator is its Hermitian part. If $Hv=0$, then
$Dv=Qv=0$ and $Lv=0$, so $H$ is positive definite on this support.

For trial lifts $W_+,W_-$ from the terminal space to the fine space let
$R_+=F-LW_+$ and $R_-=F-L^\dagger W_-$. Compute
$$
 \mathcal A_t^{\rm trial}=(1+t)
   [1-t(F^\dagger W_++W_-^\dagger R_+)] .
$$
For any factorizations $R_\pm=E^\dagger S_\pm$,
$$
 \boxed{\quad
 \mathcal A_t^{\rm trial}-\mathcal A_t=t(1+t)R_-^\dagger L^{-1}R_+,
 \qquad
 \|\mathcal A_t^{\rm trial}-\mathcal A_t\|
 \le t(1+t)\|S_-\|\,\|S_+\|.\quad}                              \tag{1}
$$
Norms are operator norms unless specified. Indeed
$F^\dagger L^{-1}-W_-^\dagger=R_-^\dagger L^{-1}$.
For any $u$ in the pair space and $v=L^{-1}E^\dagger u$ we have
$\|Ev\|^2=\operatorname{Re}\langle Ev,u\rangle\le\|Ev\|\|u\|$.
Thus $\|EL^{-1}E^\dagger\|\le1$.
The minimal squared norm of a factor $S_\pm$ is $\|R_\pm^\dagger H^{-1}R_\pm\|$.
In fact $EH^{-1}R_\pm$ is a factor and the difference from any other factor
has columns in $\ker E^\dagger$, orthogonal to the columns of $EH^{-1}R_\pm$.

Let $\Gamma$ and $\Gamma_T$ be the fine and terminal chirality operators.
Use $Q\Gamma=\Gamma_TQ$ and $\Gamma L\Gamma=L^\dagger$.
Then $\Gamma H\Gamma=H$. With $W_-=\Gamma W_+\Gamma_T$,
$R_-=\Gamma R_+\Gamma_T$. Thus
$$
 \boxed{\quad
 \|\mathcal A_t^{\rm trial}-\mathcal A_t\|
 \le t(1+t)\|R_+^\dagger H^{-1}R_+\|.\quad}                       \tag{2}
$$
A factorization through $E^\dagger$ can certify this bound without computing $H^{-1}$.
No uniform lower fine spectral bound was used.

## 2. Use the overlap energy in the trial solve

Add $\eta D^\dagger D$ to $L$ in the trial equation ($\eta\ge0$), and take
the adjoint for the left equation. The addition commutes with $\Gamma$.
Both equations are invertible on positive top support by their real parts.
For a unit terminal vector $u$ and $v=W_+u$,
$$
 (1+\eta)\|Dv\|^2+t\|Qv\|^2
       =\operatorname{Re}\langle Qv,u\rangle\le\|Qv\|.
$$
The inequality $q-tq^2\le1/(4t)$ and the factorization
$R_+=\eta D^\dagger D W_+$ through the first slot of $E^\dagger$ give
$$
 \boxed{\quad
 \|\mathcal A_t^{\rm trial}-\mathcal A_t\|
       \le\frac{(1+t)\eta^2}{4(1+\eta)}.\quad}                    \tag{3}
$$
The estimate holds at arbitrarily small fine eigenvalues and the addition
vanishes on $\ker D$. The trial equation alone changes. The physical rows,
strength, contact factor and gauge law remain those of $L$.
An additive homogeneous mass has no such relative energy bound on low modes.

More generally take a Hermitian $\Gamma$-even addition $\eta B$, $0\le B\le H$.
For $0\le\eta\le1$ the corrected error is at most $(1+t)(\eta/(1+\eta))^2$.
Write $w=H^{1/2}v$, $J=H^{-1/2}BH^{-1/2}$ and $q=\|Jw\|/\|w\|$ when $w\ne0$.
Then $J^2\le J$ and the trial equation give
$$
 (1+\eta q^2)\|w\|\le\|H^{-1/2}Fu\|\le t^{-1/2}.
$$
The second inequality is dual to $\sqrt t\,\|Qv\|\le\|Ev\|$.
The minimal residual factor has norm on $u$ equal to $\eta\|Jw\|$.
The function $q/(1+\eta q^2)$ is increasing on $[0,1]$ for $0\le\eta\le1$.
Apply (2). At $B=H$ the bound holds for all $\eta\ge0$ by the same energy equality.
Chirality of $B$ suffices for the norm certificate. Charge or Kramers symmetry
of the trial requires the corresponding symmetry of $B$ and of the chosen lift.

Repeated reads also have uniform errors. In energy coordinates put
$U=H^{-1/2}LH^{-1/2}$, $C_\eta=U+\eta J$, $f=H^{-1/2}F$, and
$X=C_\eta^{-1}\eta J$. Here $\operatorname{Re}U=1$. The preceding $q$ bound
for the adjoint equation gives $\|X\|\le\eta/(1+\eta)$ for $0\le\eta\le1$,
since it gives $\|\eta J C_\eta^{-\dagger}\|\le\eta/(1+\eta)$.
The finite geometric identity
$$
 U^{-1}=\sum_{j=0}^{k-1}X^j C_\eta^{-1}+X^k U^{-1}
$$
follows from $U=C_\eta(1-X)$. Between $f^\dagger$ and $f$ the remainder,
multiplied by $t(1+t)$ as in the physical quadratic, has norm at most
$(1+t)(\eta/(1+\eta))^k$, since $\|U^{-1}\|\le1$ and $\|f\|^2\le1/t$.
For $k=2$ the sum is the corrected read in (1).
At $\eta=1$, taking $k=1+\lceil(3/50)\log_2\beta\rceil$ reaches the
$\beta^{-3/50}$ rate for this deterministic read error when $t\le1$.
The estimates do not control prediction or its cost as $k$ grows.

## 3. A lower bound in the original terminal law

If $g_*=\sigma_{\min}(\mathcal A_t)^2$ and $\varepsilon$ is the certified
matrix error, use the scalar
$g_{\rm trial}=[\sigma_{\min}(\mathcal A_t^{\rm trial})-\varepsilon]_+^2$,
where $[x]_+=\max(x,0)$. Then $0\le g_{\rm trial}\le g_*\le1$.
With $M$ the fixed number of Kramers representatives in terminal gap (5),
$$
 \boxed{\quad
 \mathbb E_t g_{\rm trial}\ge p>0\ \Longrightarrow\
      \mathcal Z(t)/Q(t)\le p^{-M}.\quad}                        \tag{4}
$$
Indeed $\mathbb E_t g_{\rm trial}^M\le\mathbb E_t\prod_jg_j=Q(t)/\mathcal Z(t)$
and Jensen gives the claim in original massless vacuum units.
On vacuum-null fields of positive top weight, $g_{\rm trial}=g_*=0$.
For example, on a terminal-visible zero quartet on which $Q$ is an isometry,
$B=H$ gives a corrected trial singular value of
$(1+t)(\eta/(1+\eta))^2$ on the quartet, exactly its allowed error.
An uncensored positive trial value cannot certify a physical gap on that
stratum. Thermal resonances, accidental kernels and charged saturation
all stay in the physical law.

Clip the trial least singular value to $[0,1]$ for prediction.
Its squared error relative to the actual least singular value is bounded
by its absolute error, which is at most the right side of (2). Hence a
single second moment of a residual factor suffices for an $L^2$ transfer.
Apply the [one-power identity (11)–(12)](overlap_two_list_forward_gate_dec22.md)
to the bounded trial reading and retain all discarded conditional means.
This also works on the [two-loop safe arc](overlap_two_loop_normalization_handoff_dec23.md)
when the arc is measurable for the coarser information. The trial displacement
and its source-preserving residual must still be estimated in the
actual law. A reference lift must use the actual row frame or include the
source mismatch in $R_\pm$. Neither pressure nor the slab average gives
this factorization or a bound on the coarse prediction bias.
The argument supplies no uniform positive lower bound in (4),
coupled trajectory or C14.2/C18 completion.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_terminal_energy_residual_dec24.py
