# A local exponential bound by keeping the clipped action

This is the other half of the index argument. It gives a
way to obtain the local estimates of [Probability](probability.md)
**under the original integrated expansion and its ordinary
mass-source bounds**. We give a written proof and isolate the
conditions used. The new observation is a single real
exponential on a deterministic box, inserted at a single
level. Other source coefficients inside the expansion are
allowed to be signed.

### Claim

At fixed physical period take the ordinary positive probe
and the actual history in [Application](application.md).
At a sufficiently fine level $j$ write $x=x_j$, $S=S_j$,
$\beta=\beta_j$. For a deterministic box $B$ whose side in
native units is $R$, use

$$
 R^4=O(\beta/S^{5/4}),\qquad
 R\ge x^{1/5},\qquad n_j/R\longrightarrow\infty .
$$

Any fixed enlargement is allowed. This includes the boxes
there. In each channel use the **whole** clipped action
of November (7.4) on the indicated anchors, with unit
inverse coupling,

$$
 \begin{aligned}
 Q_{j,B}(U)&=\sum_{p\in B}
 \left[d_j(r_p)+\tfrac12 m_p|(\ell_U k)_p|^2\right],\\
 d_j(r)&=\begin{cases}
       c_d r^2/2 & r\le t,\\
       b_f t r & r>t .
       \end{cases}
 \end{aligned}                                            \tag{27}
$$

Take the original channel average. Use the primed data
when this level occurs as the output of a step. In
particular the large-chord direct row is **linear**.
No canonical cubic or higher term is included in (27).

With the inputs below, uniformly in the choice of center
and the later bare cutoff $N$, at $\theta=9/10$ we have

$$
 \begin{aligned}
 \log\mathbb E_N e^{\theta \beta_j Q_{j,B}}&=o(\beta_j)
              &&(s\le j<N),\\
 \log\mathbb E_N e^{\theta z_W \sum_{p\in B}r_p^2/2}
                  &=o(\beta_N) &&(j=N).
 \end{aligned}                                             \tag{28}
$$

Here the expectation is on the true normalized positive
history. The two lines apply separately. Since
$|k(U_p)|\le r_p$, the first line controls **both**
the physical weak doubled metric and the linear strong
sum in (15). One can use a single failure event
$Q_{j,B}>16$ and $K_j=16/b_f$ in a common channel
convention, using the least strong coefficient and an
enlarged box to include orientation offsets otherwise.
[Strong plaquettes](strong.md) is also a separate
derivation of the linear estimate that uses no square
transfer.

### Input conditions

1. Use the original real trajectory and gauge kernel,
   including its actual ratio and selector choices.
   Use the [archived November construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
   §§7.3, 10–12, 16 and its support, energy, chart and
   marginal estimates at the selected steps. The parts
   used below are (7.4), (10.8)–(10.27), (11.1)–(11.9),
   (12.5)–(12.12), (16.1)–(16.5). The coefficient in the
   real local square comparison is the one actually
   extracted at that step.
2. Use [Startup](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_startup_dec24.md),
   [Integrand](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md),
   [Regions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_regions_dec24.md),
   [Components](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_components_dec24.md)
   and [Local](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_division_local_dec24.md) on
   the generated ordinary arrays, including the bounds
   for the occupied factors at real coupling. In
   particular we need the true pointwise seed and
   protection rules, the positive sums on the **ordinary**
   ordered labels with a fixed spare support exponent,
   and the contractive prescribed-name estimate after
   the short interval. Use the simultaneous named
   [ordinary mass estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md)
   and their fixed terminal evaluation. The
   [increasing-schedule argument](disk.md) spells out
   sufficient hypotheses for the two-sign disk. The label at
   the moving box is additional. The proof below does
   not assume the conclusion (12.9) for the exponentially
   large insertion.
3. Use the actual [schedule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
   with the quantitative margins in [Iteration](iteration.md)
   and the [schedule calculation](schedule.md).
   They concern windows of at most $O(\log x)$ steps
   beginning at the observation. They apply across a
   change of ratio as well as inside a plateau. Every
   choice is made before sampling. The construction
   requires the large ratios and delay in the original
   estimates. It makes no assertion for arbitrary
   values of those parameters.

### How the sharp coefficient is kept

Use a nonnegative taper equal to one on $B$, supported
on a slightly larger box of the **same physical size**
at all the steps used. Its radius in sites shrinks.
The carried quantity is the full local (27) at the
next lattice. It is only a bound on an actual coefficient.
It does not replace the coefficient being integrated.

* [Weighted action](weighted.md) multiplies the six
  families of (10.9) by the taper. The error of moving
  the taper through the short kernels is small on weak
  inputs. On strong inputs it is proportional to the
  original linear cost with a vanishing coefficient.
* [Selected squares](squares.md) retains, on the box,
  the negative mean-square term of (11.2) together
  with the affine subtractions. The cross term is a
  commutator and the actual mean residual. Only the
  **centered** quadratic fluctuation needs a Gaussian
  moment. Its norm uses the original active columns,
  even along frozen boundaries.
* [The marked component](component.md) specifies
  the products to leave intact in the one component
  with the extra label. It uses a single marginal
  at each integration, with all the original held
  and overlapping arguments.
* [Iteration](iteration.md) gives the bare insertion,
  sums the component and support costs, stops on a
  still large box where even the **supremum** of its
  clipped action is small and normalizes at the fixed
  terminal scale.

The local energy demanded for topology is of order
one. The action of a box of this size can be much
larger than one. A uniform supremum bound at the
initial box would lose the desired exponent. The
small parameter in the proof is its surface-to-volume
ratio in sites, in addition to the original weak
coupling margins.

The claim is conditional on the inputs just listed.
In particular it is not an independent construction
of the all-level occupied expansion, a finite-precision
claim for a specific sampled field, or a proof of the
remaining XuGap premises.
