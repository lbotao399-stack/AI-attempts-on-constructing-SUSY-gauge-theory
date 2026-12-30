# What a finite record preserves of a projected two-row word

[Lean entry](SeaRecords/Result.lean) · [Finite reports](SeaRecords/Finite.lean) · [Chirality](SeaRecords/Spin.lean) · [Event tests](SeaRecords/Nonnegative.lean) · [Reproduction](REPLAY.md)

Adjoint overlap construction, [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematics, Lean proofs and verification. Gemini Neon contributed preliminary arguments on conditioning and finite grouping. The Lean development below checks the statements it makes about the original pair.

## Information available to the test

An observer can see a whole configuration and height, just the height, or a finite label. The best test generally changes with that choice. There is one important exception. On the prescribed chiral pair the same **constant** test attains the full variation for every choice of record.

Work at one positive [residual stage](../overlap_d01_projected_sea_rows_20261230/README.md), with $0<\rho$, $m=a\rho\le1$ and the original four antiperiodic directions. Keep the [controlled Borel rows](../overlap_d01_joint_widths_20261230/SeaWidths/Bounded.lean) $f,w$, the full subspace at each distinct height $c\in S(U)$ and the [ordered coefficient](../overlap_d01_height_spectators_20261230/SeaSpectator/Price.lean) $a(U,c)$. It already includes the gauge density and the minus sign. The projection is on the first slot. For the original link law $dU$ and common positive divisor $\Re Z$, set
$$
 F(q)=\frac{1}{\Re Z}\int\sum_{c\in S(U)}q(U,c)a(U,c)\,dU,\qquad
 d\mu(U,c)=\frac{dU}{\Re Z}\sum_{t\in S(U)}|a(U,t)|\,\delta_t(dc).
$$
The mass $V$ of $\mu$ is `SeaRows.readTV s f w`. Put $z=a/|a|$ on charged atoms and $z=1$ elsewhere. [Mark](SeaRecords/Mark.lean), [Joint](SeaRecords/Joint.lean) and [Representation](SeaRecords/Representation.lean) construct this finite law and prove $F(q)=\int qz\,d\mu$. In particular $F(1)$ is exactly the original [unsliced reading](SeaRecords/Constant.lean). Neither a normalized conditional law for each field nor a factorization assumption enters.

For a sub-sigma-algebra $\mathcal G$ of the joint Borel space, take $u_{\mathcal G}=\mathbb E_\mu[z\mid\mathcal G]$, using conditional expectations of the two real coordinates. The [restricted optimum](SeaRecords/Recorded.lean) is
$$
 V_{\mathcal G}=\max_{\substack{q\ \mathcal G\text{-measurable}\\ |q|\le1}} |F(q)|
 =\int |u_{\mathcal G}|\,d\mu.
$$
Indeed a bounded recorded test pairs equally with $z$ and $u_{\mathcal G}$. The phase $\overline{u_{\mathcal G}}/|u_{\mathcal G}|$ with value one at zero attains the bound. This is an actual measurable representative with modulus one everywhere. All assertions include $V=0$.

The [squared prediction error](SeaRecords/Projection.lean) $D_{\mathcal G}=\int|z-u_{\mathcal G}|^2\,d\mu$ obeys
$$
 V-V_{\mathcal G}\le D_{\mathcal G}\le2(V-V_{\mathcal G}).
$$
The [proof](SeaRecords/Cost.lean) uses the conditional unit disk, orthogonality and the exact error $2(V-V_{\mathcal G})$ of the unit-direction predictor. For $\mathcal G\subseteq\mathcal H$ the difference $D_{\mathcal G}-D_{\mathcal H}$ is exactly $\int|u_{\mathcal H}-u_{\mathcal G}|^2\,d\mu$. [Equivalence](SeaRecords/Equivalence.lean) identifies zero loss with equality of $z$ and $u_{\mathcal G}$ almost everywhere for this same law.

## Finite data and the increasing limit

For a finite record $R$ whose cells are Borel, [sum_after_integral](SeaRecords/Finite.lean) proves
$$
 V_{\sigma(R)}=\sum_i\big|F(\mathbf1_{\{R=i\}})\big|.
$$
The order matters. Two atoms of equal size and opposite sign in one cell give a zero cell contribution. Splitting that cell recovers both absolute contributions. This example describes the algebra of grouping.

For any measurable report $R$ in a countably generated measurable space, apply the fixed [successive partitions](SeaRecords/Recorder.lean) of its target. Each step uses finitely many cell readings. Their summed magnitudes increase to $V_{\sigma(R)}$ by [record_limit](SeaRecords/Result.lean). The proof uses upward convergence of the conditional expectations and domination by one. The limit equals $V$ exactly under the phase criterion above. The identity report always recovers $V$. Using only $R(U,c)=c$ instead reconstructs the optimum for height information alone.

## The two prescribed second rows

Keep $K=(mI+(1-m)D)^{-1}(1-D)$, chirality $\Gamma$, the original charge convention and $x_c=E_cf^*$. The [projected formulas](SeaRecords/Orientation.lean) and [row controls](SeaRecords/Partners.lean) give the following consequences.

* For `partnerRow` the reduced pairing is $\langle x_c,Kx_c\rangle$ with real part $m\|K^*x_c\|^2$. Thus the original charged atoms have nonpositive real part. The measured budget $-\Re F(1)$ is a lower bound on the optimum at every resolution.
* For `spinRow` the pairing is $\langle x_c,K\Gamma x_c\rangle$. Since $K\Gamma$ is [self-adjoint](SeaRecords/RealAxis.lean), each charged atom is real even when both chiralities occur. If $\Gamma f^*=\sigma f^*$ with one fixed sign on the active set, every atom satisfies $-\sigma a(U,c)=|a(U,c)|$. [spin_tv and spin_best](SeaRecords/Spin.lean) prove $V=V_{\mathcal G}=\operatorname{budget}(f)$ at every record. This includes the empty record and immediately gives equality at every finite step.

For the spin partner with **arbitrary** chirality content, [spin_positive_optimum](SeaRecords/Nonnegative.lean) proves
$$
 \max_{0\le q\le 1,\ q\ \mathcal G\text{-measurable}} |F(q)|
   =\frac{V_{\mathcal G}+|F(1)|}{2}.
$$
These tests are real. One [event](SeaRecords/Event.lean) attains the maximum. For the upper bound apply the complex estimate to $2q-1$. For equality choose the conditional optimal sign, orient it to the sign of $F(1)$ and add one and halve. At zero total either orientation works. The upper bound applies to a general second row. The event attainment argument uses the real-axis property.

## Boundary of the result

The resolution limit takes place **inside a fixed positive stage**. The cells and optimal tests can depend on the distribution. This gives no rate uniform in cutoff, mass or period, no common optimizer for a list of unrelated row pairs, and no estimate on the full retained expansion. The [selected residual trajectory](../mass_gap_d01_vanishing_sea_mass_20261229/README.md) retains its existing assumptions and order of limits. Extending the result to a prescribed coarse experiment requires bounding the conditional phase error in its own record. Strictly zero sea mass and the full interacting hierarchy require separate arguments. No milestone change is requested.
