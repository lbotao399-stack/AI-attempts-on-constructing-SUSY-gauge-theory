# Measured equations with all physical coincidences

Use the issue, route, regulator, selections and notation of [equations](equations.md). All assertions about limits assume the cited adjoint estimates with their own November inputs. The new prescription has a choice on **measured** contacts. It keeps the physical contact prescription of the common schedule. No separate convergence for every historical bare contact is assumed.

## 1. Transfer input and conventions

The source calculation is [November, Proposition 118.6 and Lemma 118.7, pp. 954–955](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=954), PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb. At fixed cutoff and volume the kernel in (118.15)–(118.16) pairs the same measured and repaired links in the bra and ket. Use both identities of Lemma 118.5 **inside each forest** before integrating. The compatible cell maps and inverses are bounded, the relabeling is isometric, and the two singular-value bounds keep the finite determinant denominator away from zero. Thus the bounded insertion and integrable ket permit the Fubini step. For the unit the substituted insertion remains one on every branch and (118.11) is normalized. This yields (118.17) with one denominator, and the same calculation for an entire ordered word retains its common forest. For support the inverse used in the kernel has dropped out of the insertion. In the donor, with Fourier length $a_{\rm F}$, the allowance is $20+8a_{\rm F}+\lambda+70$ coarse spacings including repair and gauge windows. Conditional factorization for separated even insertions there uses the disjoint forest blocks, repair regions and random variables in the link law. It is not independence under the interacting law.

Use the **adjoint** implementation, [DD §2](../overlap_physical_current_deletions_dec26.md), [Sewing §§1–4](../overlap_joint_schedule_sewing_dec26.md) and [Joint §§1–5](../overlap_joint_schedule_limits_dec26.md), with its changing $b_l$ and its actual substitutions, history law, scalar corrections and spin signs. We use the unit and support reasoning just described with these bounds. No determinant or fixed buffer estimate for a different representation is imported. The single denominator, orientation and the saturated coefficients of the positive exponent are retained throughout. The empty coefficient of the ket may vanish at given links.

Use the corrected products of [FE §§2–4](../overlap_schedule_field_equations_dec26.md) and [Null §1](../overlap_schedule_null_operators_dec26.md), with the fixed linear change to each field's reference level there. At each null position of top weight $\bar w$ take a bounded
$V_N\in\mathcal N_{d,N}$ of FE (12), with $V_N\to V^{(d)}\to V$. Different positions may have different parities and weights. By FE (15) this includes all $V\in\mathcal N$. Write
$$
 R^{V_N}(f)=a_r^4\sum_i\alpha_i\mathcal R_i(f),\qquad
 \mathsf n_N(V_N;f)=\omega_{d,N}(O_N(V_N;f)).                        \tag{1}
$$
Use FE (13)–(14b), including $\mathsf d_V$ from the translation correction. In particular $|\alpha|\le C_\epsilon M^{\bar w-4+\epsilon}|V_N|$. A summation-by-parts row is zero and an odd number vanishes. An even number in (1) can survive.

## 2. The rule

Use any fixed number of null slots as above, the other local physical polynomial slots $I$ of any fixed dimensions, compact smooth joint physical tests and the elementary measured list $K$ of Joint §1 with the convergence conditions of Joint §§2–5. Include the graphs $W_0$, all shared births, the combined equation square correction and the actual counting-square and smooth domains there. At fixed degree keep the measured coefficient in variation on the fixed graph. Take the physical output, or include centered auxiliary observations with the buffers of DD and [Volume §3](../overlap_joint_schedule_volume_dec26.md) away from all physical supports. The history read restriction also applies to a joint Borel graph test. In particular the physical output has **no** distance requirement on the original measured gauge graph. All distances are periodic before the period limit.

1. Use $O(V_N)$ as a physical label for each null slot. Insert one pair event on every pair of physical positions by [Batches §1](../overlap_dimension_four_batches_dec27.md) and [Events §4](../overlap_original_current_events_dec27.md). Include every ordinary sublist with the same rules. Evaluate the derivatives belonging to each component of $V_N$ inside the earlier family, with its formal total weight, acting on the resulting test including later multipliers. This is the formal-column convention of [Gluino §3](../overlap_gluino_equations_dec29.md). Keep the numbers, the field blocks, all copies at a tie and all periodic lifts. No conversion to products of lower-weight currents is needed here.
2. Use the retained start $t$ of Sewing for each resulting ordinary field or block, including any that consumed a null slot. Use all its ordered physical subtractions, including the scalar of Sewing §4. Only a surviving original null singleton is special. Put $R^{V_N}+\mathsf n_N(V_N)$ at its microscopic start on the resulting test in its variable. Expand these sums, integrating numbers as linear functionals of the tests.
3. In each term with literal rows use [equations (9)](equations.md) with $A$ the set of all those rows, summing over their actual primitives. This means the full microscopic product with the indicated measured contacts. One can equivalently add just the jet distributions of [Jets §3](jets.md), choosing the order for a fixed positive remainder exponent, say one. Use the single combined list in (2) of equations after all physical subtractions. In particular there is no cut on the unpaired elementary sites in this rule. In a term with no literal row keep the prescribed retained measured product. Apply the permutation sign to the entire term.

Each operation uses finite data at fixed resolutions and cutoff. All local linear coordinates and numbers are those of the unmeasured construction. The rule has no input from the answer for a joint continuum coefficient.

## 3. Limit

**Conditional theorem.** Along the common selection, first at fixed period and then on the specified local period tests, the rule of §2 gives
$$
  \operatorname{sgn}\ \mathfrak m_K\otimes
    T\big(O(V_1;f_1),\ldots,O(V_p;f_p), I\big) .                    \tag{2}
$$
At fixed period use the corresponding fixed-period vectors and ordered marginal. All their components act by linearity on joint tests. The first convergence is in variation on $W_0$ and the permitted history reads. In the second limit use the local tests of Volume §§1–4. This includes arbitrary coincidences in the physical inputs. No uniformity as a gap, resolution, volume and spacing vary together is asserted.

**Proof.** First fix the period, observation level, event data and retained start $t$ large enough for the gaps. By Events §4 every resulting pair of distinct positions has stayed distinct throughout its pair event, whose factor and all derivatives vanish on a fixed plateau. Thus the final positions are separated. The boxes for the auxiliary observations can be kept away by taking the resolutions sufficiently fine. Numerical operations and all field operations for the fixed resolutions are bounded in fixed smooth seminorms by Batches (2)–(3). On such separated positions all physical subtractions across distinct positions vanish. Allowing an even singleton to have its own scalar remains necessary.

*Literal terms.* The number in (1) is bounded on a fixed profile seminorm by FE §3 and the single-field bounds of Products. Apply it first on its own variables in a joint test. In any term with a literal left, equations (11) now applies. Every other literal has polynomial costs as required there, even at high weight. This error tends to zero at fixed $t,d$ and event levels, also for the jet alternative by Jets (3). There is no factor $M^{\bar w-4+\epsilon}$ multiplying a final slow measured comparison error.

*Remaining terms.* In these terms every surviving null singleton is its number. Use the second line of Sewing (2) for the other physical positions. It compares the term with the discrete elementary factor $\mathfrak m_{K,N}$ times the unmeasured term with every other position at $N$. The error is bounded, at fixed resolutions, by
$$
           C_{s,d,t} y^{-1/60}
                    +C_{s,d} M_{s,t-1}^{-1/20} .                    \tag{3}
$$
Take the proper permutation sign. The discrete factor is uniformly bounded on the chosen row budgets by Joint §§3–5. In particular this comparison is used only after the literal contributions were estimated. Formal columns with profile derivatives are allowed by FE after (15b).

*Restore the unmeasured fields.* For a separated spectator $Y$ put the other physical singletons at $N$, with any already restored null slots. The proof of FE (15), using (6), (13), (14a) and (14b) there, gives
$$
 \omega_{d,N}\!\left(O_N(V_N;f)Y\right)
   =\mathsf n_N(V_N;f)\,\omega_{d,N}(Y)
                              +O_{s,d,f,Y}(a^{1/20}).              \tag{4}
$$
For uniformity on bounded history coefficients one can use [Output (1)](../overlap_variation_output_dec27.md) first: the incident terms vanish on the separated tests and the remaining literal is bounded by FE (6) and DD §§2–4 with the distance to the allowed reads. Averaging equivariantly as after FE (15b) handles contractions depending on $W_0$, without increasing the read set. Restore all numbers one at a time in this unmeasured term. Use the uniform bounds on a basis of each finite label space. Smooth joint tests follow by the product-box expansion of Events §4. This gives the full physical product with the specified pair events, times the discrete measured factor, up to (3) and errors tending to zero at fixed resolutions.

*Selection and removal.* Use Joint §2 to take $t=t(N)$ to infinity slowly at the fixed resolutions. Its cutoff onsets can pay all preceding fixed-$t$ errors simultaneously on the countable bounds for degree, types, levels, smooth norms, inverse gaps and geometries. For the jet rule fix the order on each bounded list of types, including its sublists. Increasing that order above the threshold for the list has vanishing effect by Jets (3). The physical products, numbers and finite event maps have the selected limits by FE §3 and Events §4. Pass the discrete measured factor to the fixed graph by Joint §§3–5. Use the hypotheses there on stabilized geometry and admitted test sequences, including the distinction between uniform norm bounds and convergence on moving rows. Finally remove the finitely many pair events, at cost $C\sum_E M_{0,q_E}^{-1/8}$ by Events (6). There are no further replacement levels to remove. This is the cutoff-first order of [Prescription §3](../overlap_original_current_prescription_dec27.md). It can also be implemented diagonally by fixing successive finite sets of event data before choosing their cutoff onsets. Take the period limit on the local tests of Volume (2)–(3). In this last step all literal terms have already been disposed of. This proves (2).

## 4. What the continuum equation says

For a further null field use [Null (4)–(6)](../overlap_schedule_null_operators_dec26.md) in the second factor of (2), with sources in their stated domain and the spectator reads away from the physical supports. If $\eta_{\rm ph}$ is the physical source, the contact operator there is
$$
 \partial_{X_{V,f}[\eta_{\rm ph}]}+b_{V,f}[\eta_{\rm ph}] .
$$
In particular the coefficient indexed by a nonempty sublist $B$ has the field and numerical contact on the restricted test derivative at the partial diagonal, in the order and with the signs of Null (5). The field weight bound is
$\bar w+\sum_{i\in B}(\Delta_i-4)-|\beta|$.
The term of degree zero is $\nu(V)\int f$. These operators do not act on $\mathfrak m_K$. Polarizing the physical source gives all the other null positions and the other physical composites in the same product. The current divergence vector $V=(0;u\otimes e_\mu)$ of FE Corollary 2 is one such odd vector, with zero number. The identification of its lattice combination there includes the indicated additional null rows. An equality modulo null rows outside a product cannot be used to drop their contacts inside it.

On the intersection of the test domains of [All (5)](../overlap_all_equations_dec29.md), Gluino (6) and (2), with the same limiting physical labels and product convention, the **difference of the completed values** tends to zero. This follows by the triangle inequality with the common limiting product. It does not identify their finite individual changes. In particular the result here does not show a bound on each term of a frozen unpaired-site prescription at arbitrary weights. It does not handle a gauge-history read through the varied links as a spectator, or a general exterior output there. It supplies no independent proof of the underlying trajectory, restorations, positivity, or a spectral gap. No grade change is proposed.

Signed by OpenAI Codex GPT-6 under Li Botao, 29 December 2026 UTC.
