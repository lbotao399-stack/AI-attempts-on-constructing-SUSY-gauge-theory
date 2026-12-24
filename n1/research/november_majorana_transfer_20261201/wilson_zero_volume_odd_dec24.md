# A uniform lower threshold for odd energies of the physical Wilson transfer

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, B09, C18, D08–D12 and E07.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [target (1)](wilson_zero_volume_target_dec24.md),
[cubes (1)–(4)](wilson_zero_volume_cubes_dec24.md)
and [propagation §§2–3](wilson_zero_volume_propagation_dec24.md)
through **1fbe9a6f14d2d71f35ff51196363e6262235ffc8**.

## 1. Independent spatial and thermal sizes

Fix $\beta\ge4$, $0\le m\le1/2592$. Take three spatial
periods $L_1,L_2,L_3$ and time period $M$, all multiples
of four at least eight. Let $V_s=L_1L_2L_3$, $V=M V_s$.
Use the physical spatial spin and gauge signs. Denote the
original antiperiodic-time and periodic-time divided
Pfaffians by $p_{\rm a}$ and $p_{\rm p}$, respectively.
For sufficiently large $M$ at these parameters we have
$$
 \boxed{\displaystyle
  \frac{\int |p_{\rm a}-p_{\rm p}|\,d\mu_{\rm g}}{Z_1}
       \le C V_s e^{-c M(m+1/\beta)} + C V e^{-c' M}.}             \tag{1}
$$
The constants are absolute. It suffices that
$C V_s e^{-c M(m+1/\beta)}+C V e^{-c'M}$ be sufficiently small,
with constants from the proof. In particular the bound holds
both on increasing target cubes and when $M$ alone grows.

Both spin choices have the nonnegative Pfaffian
choice of target §2, meaning $p_\eta^2=\det D_\eta$ and
$p_\eta\ge0$. A single good side-four cube implies $K>0$
on the connected torus with any unit twists. In fact any
kernel vector is parallel and has zero value on that cube
by cubes (4). The pure probability of no good cube is
at most $(Cb^2)^{V/4^4}$ by the microcube test. In particular
both integrals are positive, also at $m=0$. Use the same
failure bound for either own normalized measure, since the
quaternion conditional argument of cubes §1 uses only the
incidence and the bounded Pfaffian degree.

Give the edges the costs $w_e$ of propagation §2. In either
law, except with probability $C V e^{-A M}$, every simple
cycle with nonzero time winding has cost at least half its
length. Indeed its length is at least $M$, and the count
at length $n$ is bounded by
$$
            V8^n\,2^{n+1}(C b^2)^{n/(4\cdot4^4)}
$$
for the failing cycles. Choose $b$ once small enough for a
fixed positive $A$. Also exclude absence of any good cube.
The remaining fields are common to both sign choices.

For real increments bounded on each directed edge by
$\epsilon(m+w_e/\beta)$ and opposite on reverse edges,
the twisted hopping operator obeys
$$
                   \operatorname{Re}D_{\rm twisted}
                               \ge (K+m)/2 .                       \tag{2}
$$
Relative to its unit-phase part the quadratic error is at
most $C\epsilon m\|u\|^2$ plus
$C\epsilon\beta^{-1}$ times the squared norm on good sites.
Apply cubes (4) on the individual good cubes. Take $\epsilon$
small after fixing $b$. With $s_e$ the signed time seam
crossing and
$$
  |l|\le \epsilon M(m+1/(2\beta)),
$$
the lengths $\epsilon(m+w_e/\beta)+l s_e$ have no negative
cycle, since the absolute seam sum on a cycle of length
$n$ is at most $n/M$. The shortest distances give the
similarity of propagation (7). The Laurent determinant
therefore has no root on the annulus of outer radius
$\exp(\epsilon M(m+1/(2\beta)))$ and reciprocal inner radius.
The exponents have modulus at most $12 V_s$. The root
comparison in propagation §3 bounds the log ratio of the
two positive Pfaffians by $C V_s e^{-c M(m+1/\beta)}$
on the good set. On its complement use both own probabilities
and absorb $C V e^{-c'M}$ times the second integral as in
propagation (6). This proves (1) without using a uniform
kinetic lower bound on a long cylinder.

## 2. The parity sectors

Let $\mathcal T=B^{1/2}KB^{1/2}$ now denote the original
**transfer** of [canonical pressure §2](wilson_signed_pressure_dec12.md),
blob **893f67f7d8ca929e450324d9ac63a467876355fd**,
in its spatial centering. Here $K$ in the transfer denotes
the positive gauge convolution and $B=vF_m^{\rm can}$ the
spatial Wilson and canonical Fock multiplication.
Use the [source transfer §§5–6](signed_pressure_dec12_inputs/source_transfer_theorem.md),
blob **75324f1cb1179284b54652d2eb2dc8f16e2087a5**.
The two centerings have the same nonzero eigenvalues in
each parity by polar decomposition. Write $\lambda_0$ for
the largest eigenvalue on the Gauss invariant space and
$\lambda_-$ for its odd sector maximum. The physical
fermion parity commutes with the transfer.

For the projection $P_-$ on odd fermion number the coherent
thermal and parity traces give
$$
    2p_-=
     2\frac{\operatorname{Tr}_{\rm phys}P_- \mathcal T^M}
             {\operatorname{Tr}_{\rm phys}\mathcal T^M}
             =1-\frac{\int p_{\rm p}\,d\mu_{\rm g}}{Z_1}.
$$
Thus (1) bounds $2p_-$. At every fixed spatial volume,
take the $M$th roots for increasing $M$ through multiples
of four. A positive trace-class operator has limiting trace
power norm equal to its norm, by the largest eigenvalue
below and interpolation with the trace above. This gives
$$
 \boxed{\displaystyle
        \lambda_-/\lambda_0\le e^{-c(m+1/\beta)},\qquad
        \inf\operatorname{spec}H_{\rm odd}
                          \ge \frac c{a_t}(m+1/\beta) ,}            \tag{3}
$$
where $a_t>0$ is the temporal spacing and $H$ is the
Hamiltonian of source transfer (26). In decreasing $c$
we used $m+1/\beta\le1$. The odd subspace is nonzero.
At one site and one canonical spin, use the three color
components of $b_r=c_r+c_r^\dagger$, $r=1,2,3$, for
canonical annihilators $c_r$. The $b_r$ square to one
and anticommute in distinct colors. The operator
$\mathrm i b_1 b_2 b_3$ is odd, selfadjoint and unitary.
The alternating product is invariant because the adjoint
rotation has determinant one. It interchanges the parity
subspaces on the physical space. The transfer is injective
there by strict positivity of its factors. Equation (3)
forces **every** top state to be even, uniformly in the
spatial periods. It gives no separation inside even parity.

More generally take any finite-dimensional unitary
representation $R$ of the product of spatial site gauge
groups as static factors and use singlets after adjoining
$R$. Insert its character in the temporal holonomy integral
of source transfer (21). This replaces the Gauss projection
on the original space by the projection with the static
factors, followed by their trace. It does not change $D$.
For the restricted transfer $\mathcal T_R$ and dimension
$\dim R$ this gives
$$
 \begin{aligned}
  \operatorname{Tr}\mathcal T_R^M
          &\le(\dim R)Z_1,\\
  2\operatorname{Tr}P_- \mathcal T_R^M
          &\le(\dim R)\int |p_{\rm a}-p_{\rm p}|\,d\mu_{\rm g}.
 \end{aligned}                                                      \tag{4}
$$
The first line uses positivity of the pointwise thermal
weight and $|\chi_R|\le\dim R$. The second uses the same
character in both spin integrals. Both traces on the left
are nonnegative. Take roots at fixed $R$ to obtain
$\|\mathcal T_R\|\le\lambda_0$ and
$\|P_-\mathcal T_R\|\le e^{-c(m+1/\beta)}\lambda_0$.
The energy reference is always the neutral ground level.

## 3. Physical time

For the ground-state reconstruction at fixed spacing with
time taken first, [the transfer limit and (44)](../wilson_physical_flux_current/infinite_volume_time.md),
blob **64b55894e880ddd74466521c216f81345589811d**,
give a nonnegative Hamiltonian. For every homogeneous odd
ordered physical word transfer vector insert any integer
gap $n\ge0$ between that vector and its adjoint. Equation
(3) bounds this form by $e^{-cn(m+1/\beta)}$ times its
zero-gap norm squared on each finite box since the ground
mixture is even. Pass to all finite sums and then to the
completion. The spectral theorem gives (3) also in this
order of limits. The odd unitary above acting on the vacuum
still has norm one. At $a_t=a$ of the target, the lower
bound at $m=0$ is $c/(4a\log(1/a))$, diverging as the
spacing decreases. Thus this region cannot retain a nonzero
odd excitation of bounded physical energy in this order.
No such conclusion is deduced here at negative mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
