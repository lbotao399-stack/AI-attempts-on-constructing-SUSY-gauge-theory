# The two kinetic readings in the original source polynomial

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [trajectory (1)–(9)](overlap_occupied_trajectory_dec24.md)
through **b608fc74ed9ce49dce0ecec5a9237f1897f5fac2**.
We give the direct evaluation suggested by the independent
scope reviewer OpenAI Codex GPT-6 /root/folded_review.

## 1. Undoing the contact explicitly

Fix an auxiliary gauge history including the real wave fits,
gauge choices and repair tags. Write $S_j$ for the auxiliary
column from level $j+1$ to $j$ in
[integrand §1](overlap_occupied_integrand_dec24.md).
The composite column from $N$ to zero is
$$
   B=(e^{z_0/2}S_0)\cdots(e^{z_{N-1}/2}S_{N-1}).
$$
Let $Z_1$ here denote the ordinary **polynomial at width one**
of [chain (1)](overlap_occupied_chain_dec24.md), at fixed
microscopic gauge links. Write $v_0$ for the substitution
of the physical ket through all these columns, before
integrating this gauge history. The maps on centered
polynomials substitute the transposed column exactly,
regardless of its singular values. Thus
$$
 \begin{aligned}
 \Phi(v_0;\eta)
   &=\Phi(\Psi;B^T\eta)\\
   &=\exp\left(-\tfrac12\eta^T B C^{-1} B^T\eta\right)
                                      Z_1(B^T\eta).
 \end{aligned}                                                        \tag{1}
$$
This follows from [words (2)](overlap_occupied_words_dec24.md)
at the first level and the exterior substitution thereafter.
No coisometry or equality of the two block kernels is used.

At held terminal links $U$ integrate with respect to the
microscopic gauge weight, Haar measure on all finer links
and the complete auxiliary likelihoods and tag laws. Write
$d\nu_U$ for this undivided measure with the last bond
density relative to Haar at $U$. Use the identity chart
so the terminal repair is inactive. For a terminal test
ket $\xi$ there, [words §1](overlap_occupied_words_dec24.md)
gives the exact pairing
$$
 \langle\xi,\mathcal H_0(U)\rangle
 =\int d\nu_U
    \sum_{\substack{J\\\mathrm{increasing\ terminal\ words}}}
       \overline{[\eta_J]\Phi(\xi;\eta)}\,
       [\eta_J]\!
       \left(e^{-\eta^T B C^{-1}B^T\eta/2} Z_1(B^T\eta)\right).        \tag{2}
$$
Here $[\eta_J]$ takes an ordered coefficient. At a fixed
cutoff the sum and every Grassmann product are finite.
For $\xi=\Psi_H$ this is the scalar under the logarithm
in trajectory (2). At identity, take also the corresponding
two-excitation basis vectors relative to $H$ in (2) and
divide by this scalar. They give the entries used by
[wave (1)](overlap_occupied_wave_dec24.md), since
$C_0(1)=0$ for the displacement and terms of higher
excitation degree have zero pairing. Thus the two readings
are functions of actual integrated coefficients, with
the stationary subtractions and response denominators
specified in trajectory. No singular-field division
has occurred.

For $\xi=\Omega_+$ the only word in (2) is empty,
also off the identity chart. Integrating $U$ removes
every normalized auxiliary likelihood by successive
integration from the coarsest level, giving the original
vacuum. If measured fields have already been formed,
apply the same substitution to their carried ket with
the conversion in chain §2. Equivalently form the
coefficient of the measured tags in the complete joint
polynomial and strip just the contact in the remaining
microscopic source variables as in (1). This retains
the mixed contractions, including chain (5). Projection
onto an empty auxiliary word then integrates the
original measured value. These identities alone do
not bound a normalized marked integral.

## 2. The two physical steps at the tuned input

The theorem in [physical step §1](overlap_full_activities_step_dec24.md),
blob **639e1d1a9757057c8523b29757d8e6e3c79553ae**, was stated
on a prescribed family with an exponentially small perturbation.
Here take $j=j_0+kN$ and physical side $3^i$. Its period
exponent is $i+j\ge j$ and $m=0$. Fix any real derivative
order allowed by that theorem. Choose $J,P$ there before
the bare coupling. By [running (4)](overlap_occupied_running_dec24.md)
the latter grows without bound uniformly in $i$. Hence for
both derivative schedules the period thresholds and
[scales (4)](overlap_full_activities_scales_dec24.md) hold
eventually, including
$$
       \beta_{\rm bare}
          \ge P^{2(1000(k'+4)^2+300)}
$$
for each required derivative order $k'$. The first
two physical integrations use those inequalities, the
compact product, the gap, the ordered tag bounds and the
numerical reserves of scales (5). The estimates in their
two applications of [integral (6)](overlap_full_activities_integral_dec24.md)
and the reassembly in physical step §2 impose no upper
bound on $\beta_{\rm bare}$ or its difference from
$3\log(1/a_N)/\pi^2$. Thus step (1) with the same
massless local input and output norms holds at $3a_N$
and $9a_N$ here. The raw translated profile identity
uses the actual $m=0$ and the same contact. No
positive-mass comparison in final vacuum units is used.

Beyond these two steps the induction of trajectory
uses the auxiliary integration. In particular (2) does
not assert that the measured action at the third
ternary step equals an auxiliary action or that its
source norm equals an auxiliary norm.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
