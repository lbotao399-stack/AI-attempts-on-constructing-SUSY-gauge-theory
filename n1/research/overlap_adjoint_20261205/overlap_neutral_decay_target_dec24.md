# Separated pairs in the massless conditional action

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C15, C17 at C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Output [adjoint overlap](./). Input main **09325fbdb2328c242417d05e81753b0f00ecb68e**.
Map 1.11.0 [ledger](../../milestones/ledger.json)
**07af087eb41a8178346ff6de3d4ce44caab6a7a1**,
[assessment](../../milestones/assessment.json)
**834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.
All preceding repository inputs in this packet use this main.

## 1. The missing estimate

[Output (4)](overlap_growing_pins_output_dec24.md),
blob **690f41acb0640909a2f16b96fa66fdf5a90247bf**,
bounds the retained logarithm by a cost involving the minimum
**pairing** distance. For four slots making two close pairs,
that cost can stay bounded as the two pairs separate.
[Action (4)](overlap_hard_correlations_action_dec24.md),
blob **2381a3e04f6e9b85db944ca08522195826e53ea0**,
pays for this separation at width three using a deterministic
inverse. At growing widths the body can vanish.
The [obstructions](../../milestones/obstructions.md) exclude
closing inside quadratic actions, reinstating the fine collar
on the coarse lattice and extrapolating from static histories.

Test conditional connected decay across the split in the
**original** body at unbounded ternary widths, with no upper
bound on the enclosing periods. Require summability over the
free centers at fixed degree. Include the full hard gauge
integral, not just the mean of each retained pair. Test the
zero-mass endpoint without using high powers of a raw inverse.
Seek distinct technical and scope review.

## 2. Fields and weights

Use [the original body (1)–(2)](overlap_growing_pins_target_dec24.md),
blob **9fae61ca0987331399b9afbe77442ba99db1032f**,
with its allowed coupling perturbation and its positive
single-Majorana exponent. For $i\ge j\ge1$ the spacing,
fine side, coupling and width in fine sites satisfy
$$
 a=(32\cdot3^j)^{-1},\qquad N=32\cdot3^i,\qquad
 \beta=4/g^2=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8},
 \qquad b=3^k,\quad 1\le k\le j .
$$
Use the $\kappa$ of [lift (1)](overlap_growing_pins_lift_dec24.md),
blob **de7358bf49b6d3663482e6417ce93d81742703b1**.
For the integrated hard estimates restrict
$$
                   3\le b\le\beta^{\kappa/1000}.
                                                                    \tag{1}
$$
This still permits any prescribed fixed number of successive
steps for sufficiently large $j$, and a growing number of steps.
Use periodic gauge and spatial spin and antiperiodic temporal
spin throughout. The fine spinor has all twelve slots, charge
$C$ as in the original body, chirality $\Gamma$ and
$\lambda=a^{3/2}\lambda_{\rm physical}$. For the Hermitian
Wilson matrix $H$, the
[November kernel and gap, lines 37–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L215),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**,
and [half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**,
give on the original collar
$$
 \begin{aligned}
 \tfrac12 1\le H^2\le49\,1,\qquad&
 D=(1+\Gamma\operatorname{sign}H)/2,\qquad
 D_m=m+(1-m)D,\qquad 0\le m\le1,\\
 c_b=(1-b^{-1})/2,\qquad &t_b=(bc_b)^{-1},\qquad
 L_b=D_m+t_bQ_b^T Q_b,\qquad p=\operatorname{Pf}(CL_b).
 \end{aligned}                                                       \tag{2}
$$
Here the temporal-only extension and sharper norm are as in
[lift §§1–2](overlap_growing_pins_lift_dec24.md).
The gauge product $d\mu_\beta$ includes probability Haar.
Write $Z=\int p\,d\mu_\beta$, $E$ for expectation in
$p\,d\mu_\beta/Z$, and $E_c$ for conditional expectation
given the straight coarse links of length $b$.
$Q_b$ is the actual descending coisometry with coefficient
$b^{-2}$, the field mean is $b^{-1/2}Q_b\lambda$ and the
independent field covariance is $-c_b(C')^{-1}$ for coarse
charge $C'$. The factor $c_b^{6(N/b)^4}$ cancels from this
conditional calculation. For the retained odd variables
$\chi_b$ the logarithm in question is
$$
    \log E_c\exp\!\left[
      \chi_b^T C'(1-t_b Q_bL_b^{-1}Q_b^T)\chi_b/(2c_b)\right] .
                                                                    \tag{3}
$$
Each normalized retained coefficient is bounded by a constant
per slot by accretivity. As in output §2, the **undivided**
retained polynomial vanishes at $p=0$. Independent fine
insertions need not vanish there. After integrating $\chi_b$
the vacuum density changes to $\operatorname{Pf}(CD_m)$.

Use graph distance $d_b$ on the coarse torus. A link uses its
starting cell. The proposed test of locality is to construct
inverse columns from restrictions to balls in $d_b$ and price
simultaneous failures by undivided minors. A uniform positive
mass floor $\rho$ alone would allow a comparison price of
order $\exp(C N^4\rho)$ from
[site tests (1)](overlap_growing_pins_integral_dec24.md),
blob **c917d1e3c8e5a18c1efe6e7f3c0f52922498cac1**.
Any such use must survive unbounded $i$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
