# An unrestricted vacuum ratio at exponential masses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 at C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [patches (1)–(6)](overlap_folded_patches_dec24.md)
and [the complete derivative (1)](overlap_folded_divergence_dec24.md)
at **215f132b325e4582dce2f85bf2427f523bdbdabe**.
The [physical comparison (1)](overlap_thermal_flow_comparison_dec24.md)
has blob **24c348dbb979c0f515eec12422522ff5ef82ed31**
on main **d703f1ed914352781f21ef6657534533da415794**.
Use its $N=32\cdot3^i$, $V=N^4$, $\beta=4/g^2$ with
$\beta/\log N$ in a compact positive interval and
$\ell=1+\log\beta$, periodic links and spatial spin,
antiperiodic temporal spin. With the [specified gauge density](gauge_weight.md)
$g_\beta$ relative to product probability Haar $dU$, the
Hermitian Wilson kernel $H$, chirality $\Gamma$ and charge $C$,
the [single adjoint Majorana law](measure_and_chiral.md) is
$$
 \begin{aligned}
 D&=(1+\Gamma\operatorname{sign}H)/2,\quad D_m=m+(1-m)D,\\
 p_m&=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\quad
 Z_m=\int p_m g_\beta\,dU,\quad
 d\mathbb P_m=p_m g_\beta\,dU/Z_m.
 \end{aligned}
$$
We prove, for fixed $b_0>0$, $v=e^{-b_0\beta/2}$,
$0\le m\le e^{-b_0\beta}$ and $0<y\le2e^{-b_0\beta}$,
$$
 \boxed{\begin{aligned}
 0\le V^{-1}\log (Z_v/Z_m)&\le C\ell^C\beta^{-3-3/10^8},\\
 V^{-1}\mathbb E_m\operatorname{Tr}\frac{y^2}{D^\dagger D+y^2}
                   &\le C\ell^C\beta^{-4-3/10^8}.
 \end{aligned}}                                                     \tag{1}
$$
The spectral height $y$ may be chosen independently of the mass.
At mass zero the second assertion is a vacuum expectation of
a bounded positive trace. It does not divide a saturated source
polynomial by a zero Pfaffian.

## 1. Both integrals of the tilted scalar

Let $\mathbb P_{\rm g}$ be normalized $g_\beta\,dU$.
Use $W_s$ of [local bands (1)](overlap_folded_bands_dec24.md)
at $s=1/h_*$ and $d\nu_s=e^{W_s}d\mathbb P_{\rm g}/
\mathbb E_{\rm g}e^{W_s}$. Let $F,\mathcal V_p,J$ be the
**new** smooth scalar, velocities and count of patches §1–3.
Solve $\dot U(p)=\beta^{-1}\mathcal V_p(U(p))$ from $U(0)=U$,
and write $\Psi U=U(1)$. On the compact product these smooth
vector fields have smooth invertible time maps. The support
is preserved in both directions by the stationary collar
property in patches §3. Writing $J_\Psi$ for the absolute
Haar Jacobian, the derivative of
$pF(U(p))+\log g_\beta(U(p))$ plus the logarithm of the
time-map Jacobian is $R_p(U(p))$ of the derivative proof,
by [transport §2](overlap_folded_transport_dec24.md).
With $c_\beta=\int_0^1 c(p)\,dp$ this gives
$$
 \begin{aligned}
 \left|F(\Psi U)+\log\frac{g_\beta(\Psi U)J_\Psi(U)}
                              {g_\beta(U)}-c_\beta\right|
 &\le C\ell^C V\beta^{-3-3/10^8}
             + C\ell^C\beta^{-1/50}J(1/2;U).
 \end{aligned}                                                       \tag{2}
$$
Indeed patches (6) gives the displacement bound
$\beta^{-1}\ell^{-3}$ through every intermediate time, so
$J(1;U(p))\le J(1/2;U)$.

Use the two pure events $\mathcal G_0,\mathcal G$ of
transport §1 with the same coarse length $r$ and constants
$K,2K$ respectively. Their parameters give
$$
        -V^{-1}\log\mathbb P_{\rm g}(\mathcal G_0)
                       \le C\ell^9\beta^{-4},
 \quad J(1/2;\mathcal G_0)=0,\quad
                 \Psi(\mathcal G_0)\subset\mathcal G .             \tag{3}
$$
Here the zero count is pointwise on the event.
The inclusion uses the displacement also on each coarse
edge, with the original unframed edge condition. The
rectangular comparison works since $9D_{h_*}<r$ eventually.

In changing from $F$ to $W_s$ retain on **both** sides the
additional $C\ell^C V q_0^2/T^3$ of patches (4).
Since $T>\beta^\alpha/2$ and $q_0=\ell^{32}/\sqrt\beta$,
this is at most $C\ell^C V\beta^{-3-3/10^8}$. Write
$\epsilon_\beta=C\ell^C\beta^{-3-3/10^8}$ with a common
sufficiently large constant. The area formula, (2) and
patches (2),(4) give
$$
 \begin{aligned}
 \mathbb E_{\rm g}e^{W_s}
 &\le e^{c_\beta+V\epsilon_\beta}
       \mathbb E_{\rm g}\exp\left[
       (C\ell^{24}+C\ell^C\beta^{-1/50})J(1/2)\right]
       \le e^{c_\beta+2V\epsilon_\beta},\\
 \mathbb E_{\rm g}\mathbf1_{\mathcal G}e^{W_s}
 &\ge e^{c_\beta-V\epsilon_\beta}
                              \mathbb P_{\rm g}(\mathcal G_0).
 \end{aligned}
$$
The first line uses $C\ell^{24}+C\ell^C\beta^{-1/50}=o(\ell^{63})$.
The second restricts to the image of the pure event where
both counts vanish. Division cancels the possibly extensive
$c_\beta$. Hence
$$
           -V^{-1}\log\nu_s(\mathcal G)
                     \le 3\epsilon_\beta+C\ell^9\beta^{-4}.        \tag{4}
$$
All changes of variables have been inside the proof of this
probability.

## 2. Original normalization and spectral count

The [physical comparison §1](overlap_thermal_flow_comparison_dec24.md)
uses the increase of the subtracted scalar with height on the
upper side. Its lower side uses [removal of the floor (1)](overlap_path_floor_dec20.md)
at $m=0$ on $\mathcal G$. Thus even with the **smaller**
denominator $Z_0$ it gives
$$
         V^{-1}\log(Z_v/Z_0)\le
                     -V^{-1}\log\nu_s(\mathcal G)
                                     +C\ell\beta^{-76/25}.
$$
In detail the upper comparison cost is $9v^2/s^2$ per site
and the lower cost $C\ell(s^4+r^{-4})$. Neither uses a
lower bound on $m$. The free thermal field has a nonzero
massless determinant and a positive-density neighborhood,
so $Z_0>0$. For the half overlap $0\le |D|\le1$ and
$|D_m|^2=m^2+(1-m^2)|D|^2$ by the donor polarity identities.
Consequently $Z_0\le Z_m\le Z_v$. This proves the first
line of (1).

Let $n_0$ count all singular slots of $D$ through
$e^{-3b_0\beta/4}$. On the set $p_m>0$,
$$
        \log(p_v/p_m)
          \ge \tfrac12 n_0\left(b_0\beta/4-\tfrac12\log2\right)
          \ge n_0 b_0\beta/16
$$
eventually, by the slotwise comparison just used.
Jensen gives
$$
  \frac{b_0\beta}{16}\mathbb E_m n_0
        \le \log\mathbb E_m(p_v/p_m)
        \le \log(Z_v/Z_m).
$$
For $m=0$ the expectation only integrates over $p_0>0$,
which explains the last inequality even if $p_0$ vanishes
on an open set. Outside these slots each spectral multiplier
costs at most $4e^{-b_0\beta/2}$. There are $12V$ complex
slots, including all kernel multiplicities. This proves
the second line of (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
