# The October construction: normalization, running and the actual limit

Task [#112][task]. Human operator: Li Botao. Source reconstruction: ChatGPT,
GPT-6 Astra Pro, root. This is a mathematical reading and derivation from the
pinned source. Compiler verification is recorded separately in `replay/`.
Source identifiers are retained. The conventional coupling introduced in
Section 2 is an explicitly stated conversion of the same Wilson action.

## 1. The exact finite probability law

In `PublicWilson.lean`, `l` is the positive integer number of sites per side,
`g.image` is the compact matrix gauge group, and `g.n + 1` is its representation
dimension. A configuration assigns one group element to every directed
positive link. The source's `plaquette` is the ordered four-link product
around the oriented elementary face. Its ordering, inverses and periodic
shifts are checked by `YMLGTBridge.plaquette_eq`.

The source's `wilsonEnergy` is exactly

\[
 \operatorname{wilsonEnergy}(U)
 =\sum_{p\in\mathrm{Site}(l)\times\mathrm{Directions}}
 \left(1-\frac{\operatorname{ReTr}(\operatorname{plaquette}(U,p))}
 {g.n+1}\right).
\]

`prior` is product probability Haar measure, and the source's `density` is
\(\exp[-\beta\operatorname{wilsonEnergy}(U)]\). Its normalized law is

\[
 d\operatorname{wilsonLaw}(U)
 =\frac{\exp[-\beta\operatorname{wilsonEnergy}(U)]}
 {\displaystyle\int \exp[-\beta\operatorname{wilsonEnergy}(V)]\,
 d\operatorname{prior}(V)}\,d\operatorname{prior}(U).
\]

For the defining representation of \(SU(2)\), the trace of a group element
lies in \([-2,2]\). There are exactly \(\binom42 l^4=6l^4\) faces. Therefore,
for every configuration and every \(\beta\geq0\),

\[
\begin{aligned}
0&\leq\operatorname{wilsonEnergy}(U)\leq12l^4,\\
e^{-12\beta l^4}
&\leq\int e^{-\beta\operatorname{wilsonEnergy}(V)}\,
 d\operatorname{prior}(V)\leq1,\\
\int d\operatorname{wilsonLaw}&=1.
\end{aligned}
\]

This calculation proves existence of the finite-cutoff normalized integral.
Its exponential lower bound deteriorates with volume. It is not the uniform
estimate needed to construct the continuum limit. The subsequent construction
retains this full compact integral and proves its multiscale estimates.

**Source:** [PublicWilson.lean][public]; [LGTWilsonBridge.lean][lgt].

## 2. Three coupling conventions, with every factor retained

The source's dimensionless Wilson coefficient multiplies the normalized
trace energy. In the defining \(SU(2)\) representation,

\[
\begin{aligned}
\beta\operatorname{wilsonEnergy}(U)
 &=\beta\sum_p\left(1-\frac{\operatorname{ReTr}U_p}{2}\right)\\
 &=\frac{\beta}{2}\sum_p(2-\operatorname{ReTr}U_p).
\end{aligned}
\]

The independent `lgt` comparison uses the unnormalized trace action
\(\beta_{\mathrm{lgt}}\sum_p(2-\operatorname{ReTr}U_p)\), so its exact
conversion is

\[
 \boxed{\beta_{\mathrm{lgt}}=\beta/2.}
\]

For \(\beta>0\), in the conventional \(SU(2)\) Wilson normalization the
action coefficient is four times the inverse squared gauge coupling. At
each cutoff and volume, therefore,

\[
 \boxed{\text{inverse squared coupling}=\frac\beta4,\qquad
 \text{squared coupling}=\frac4\beta,\qquad
 \beta_{\mathrm{lgt}}=\frac\beta2.}
\]

The first conversion compares two different trace conventions. Two actions
that both multiply \(\sum_p(1-\operatorname{ReTr}U_p/2)\) have the same
coefficient; there is no additional factor two between them. This distinction
reconciles the correct committee `lgt` conversion with PR #111's correction
of the project's earlier comparison of two already normalized actions.

**Source:** `YMLGTBridge.action_eq`, `Acceptance.finite_law_on_family`,
and the [prior normalization audit][prior-audit]. The equality of probability
laws additionally uses product Haar measure and the partition denominator;
it is stronger than matching the exponents alone.

## 3. What the running-coupling theorem actually says

`Gauge.slopeConstant` is defined in the physical color convention
\(-\operatorname{ReTr}(XY)/\mathrm{repDim}\). To evaluate its Casimir, use
the three generators named `A`, `B`, and `C` in `YM/Examples/SU2.lean`;
these names apply only to the following finite Lie-algebra calculation.
They span the three-dimensional Lie algebra and are orthonormal for
\(-\operatorname{ReTr}(XY)/2\). The source proves
\([A,B]=2C\) and \([C,A]=2B\). Therefore

\[
\begin{aligned}
-\operatorname{Tr}(\operatorname{ad}_A^2)
 &=\|[A,A]\|^2+\|[A,B]\|^2+\|[A,C]\|^2\\
 &=0+4+4=8,\\
\operatorname{casimir}\,\|A\|^2&=8,\qquad
\operatorname{casimir}=8.
\end{aligned}
\]

The first equality is `Gauge.minusKilling_sq`; the second line of the
conclusion uses `Gauge.trace_adjoint` and \(\|A\|=1\). This is a finite
calculation from the source conventions, not a new Lean compilation receipt.
Thus

\[
 \operatorname{slopeConstant}
 =\frac{11\operatorname{casimir}}{24\pi^2}
 =\frac{11\cdot8}{24\pi^2}
 =\frac{11}{3\pi^2}.
\]

The convention is essential: inserting the usual adjoint Casimir \(2\)
into this particular definition would change the answer by a factor four.

The source's `Calendar.hatBeta` is the prescribed comparison trajectory,

\[
 \mathrm{A.levels.clock.hatBeta}(m)
 =\mathrm{A.levels.clock.bar}
 +\operatorname{slopeConstant}\,\mathrm{A.S.scale}(m),
 \qquad
 \mathrm{A.S.scale}(m)=\log\!\frac1{\mathrm{A.S.a}(m)}.
\]

This definition does not identify the actual trajectory. The proved history
must supply `History.Selected.running`, whose complete uniform statement is

\[
\begin{gathered}
\forall\varepsilon>0,\quad\text{eventually in }m,\quad
\forall N,p,\quad m\leq N\Longrightarrow\\
\left|\mathrm{A.\beta}(N,p,m)
-\mathrm{A.levels.clock.hatBeta}(m)\right|
\leq\varepsilon\,\mathrm{A.S.scale}(m).
\end{gathered}
\]

For positive `A.S.scale(m)`, division gives the exact estimate

\[
\left|\frac{\mathrm{A.\beta}(N,p,m)}{\mathrm{A.S.scale}(m)}
-\operatorname{slopeConstant}\right|
\leq\varepsilon+
\frac{|\mathrm{A.levels.clock.bar}|}{\mathrm{A.S.scale}(m)}.
\]

`Schedule.divergent` makes the final term tend to zero. The source's
`Pert.Asymptotics.zeroUp_bound` packages the resulting uniform bound. Since
`Family.beta N p = C.path.β N p N`, taking \(m=N\) yields, uniformly in
the volume index,

\[
 \lim_{N\to\infty}
 \frac{\mathrm{C.beta}(N,p)}{\log[1/\mathrm{C.S.a}(N)]}
 =\frac{11}{3\pi^2}.
\]

Using the inverse squared conventional coupling \(\mathrm{C.beta}(N,p)/4\)
and squared coupling \(4/\mathrm{C.beta}(N,p)\), this is

\[
 \lim_{N\to\infty}
 \frac{\mathrm{C.beta}(N,p)/4}
 {\log[1/\mathrm{C.S.a}(N)]}
 =\frac{11}{12\pi^2},
 \qquad
 \lim_{N\to\infty}\frac4{\mathrm{C.beta}(N,p)}=0.
\]

Both limits are uniform in \(p\). Positivity and divergence of the Wilson
coefficient follow from the positive limiting slope and
`Schedule.divergent`; taking its reciprocal then gives the second limit.

For \(m<N\), the same history retains the **exact density recursion** and
the quantified coupling drift:

\[
\begin{aligned}
 (\mathrm{A.rep}(N,p,m)).\mathrm{eval}
 &= (\mathrm{C.op}(m,p)).\mathrm{push}
     (\mathrm{A.\beta}(N,p,m+1))
     (\mathrm{A.rep}(N,p,m+1)).\mathrm{eval},\\
\big|\mathrm{A.\beta}(N,p,m+1)-\mathrm{A.\beta}(N,p,m)
 &-\operatorname{slopeConstant}\log(\mathrm{A.S.block}(m))\big|
 \leq (\mathrm{C.params}(m+1)).\mathrm{drift}.
\end{aligned}
\]

Here `C` in the displayed recursion is the source's local binding
`C := A.levels.clock`. The recursion, complete activity bounds and
renormalized insertion estimates are additional theorems. The coefficient
\(11/(3\pi^2)\) alone does not supply them.

**Sources:** [Gauge/Colors.lean][colors], [Gauge/Casimir.lean][casimir],
[Examples/SU2.lean][su2], [RG/History.lean][history],
[Pert/Asymptotics/RawAxis.lean][raw-axis],
[Source/Construction.lean][family], [Lattice/Scale.lean][scale].
The actual hypothesis suppliers are traced in
[pure_supplier_chain.md](understanding/pure_supplier_chain.md).

## 4. The lattice observables are part of the construction

The source's `C.O` is the renormalized local insertion. For a source label
`v` of engineering degree `d`, it is exactly

\[
 \mathrm{C.O}(N,p,v,x)
 =\big(\mathrm{C.S.a}(N)^d\big)^{-1}
   (\mathrm{C.localSection}(d)).\mathrm{places}
   (\operatorname{bareCoefficients}(C,d,N,p,v),x).
\]

`bareCoefficients` is the composition of the inverse terminal
renormalization and the inverse nonzero threshold scaling. Both maps are
linear equivalences at each finite cutoff. Therefore, for every original
raw coefficient vector `c`, choosing its inverse image gives

\[
 \mathrm{C.O}(N,p,v,x)
 =\big(\mathrm{C.S.a}(N)^d\big)^{-1}
 (\mathrm{C.localSection}(d)).\mathrm{places}(c,x)
 \quad\text{for every site }x.
\]

The finite-cutoff equivalence retains every raw coefficient direction. It
does not imply a cutoff-independent bound for its inverse. The limiting
field-content and nontriviality results must still be proved. In particular,
an unrenormalized face trace and the registered trace of the stress tensor
cannot be substituted for one another.

**Source:** [OctoberChain.lean][chain],
`actual_insertion_formula`, `every_primary_is_represented`,
`nonconstant_primary_survives`; matching obligations remain in `C.Makes`.

## 5. The two limits, in their actual order

`N` is the ultraviolet refinement index, `p` the physical volume index.
The exact physical-length identity is

\[
 \mathrm{C.S.a}(N)\,\mathrm{C.side}(N,p)
 =\mathrm{C.S.period}(p).
\]

For fixed labels and a fixed smooth test supported away from collisions,
the source's `WilsonFamily.Converges` provides one `row` with

\[
\begin{aligned}
\lim_{N\to\infty}(\mathrm{YangMills.wilsonFamily}\ C).\mathrm{smear}(N,p,v,t)
 &=\operatorname{row}(p)
 &&\text{for every suitable fixed }p,\\
\lim_{k\to\infty}\operatorname{row}(\mathrm{o.per}(k))
 &=\int t(x)\,\mathrm{S.read}(x,v)\,dx.
\end{aligned}
\]

The ultraviolet limit uses the full sequence. The infrared limit uses the
selected increasing volume subsequence. The right side is the unselected
continuum table `S`. The next stage constructs its character phases and
relates their average to `S`; a selected phase is not silently identified
with this mixed table. The final reconstruction uses the same final witness.

No interchange of these limits, rate uniform in growing arity, uniqueness
across infrared subsequences, or selected-phase periodic-lattice limit is
asserted by this displayed limit theorem.

**Sources:** [PublicWilson.lean][public],
`WilsonFamily.Converges`; [AcceptanceSpec.lean][acceptance],
`LatticeAndScale`; [OctoberChain.lean][chain],
`every_field_word_has_lattice_origin`.

## 6. A precise nonzero ultraviolet statement

The selected centered stress-trace field is the source's
`TraceExtension.center F`, identified with `Trace.traceField F`.
`YMAFBridge.K₂ F` is its real Euclidean two-point function with the second
insertion at the origin. The source theorem's leading law is the full punctured-space
limit

\[
\boxed{
 \lim_{\substack{x\to0\\x\ne0}}
 (\mathrm{YMAFBridge.K}_2\,F)(x)\,
 \|x\|^8\left[\log\frac1{\|x\|}\right]^2
 =\frac{3\dim\mathfrak{su}(2)}{\pi^4}
 =\frac9{\pi^4}>0.
}
\]

The coefficient is fixed. It is not chosen by fitting an existential constant.
This theorem does not give a mass gap, a complete two-loop matching law, or
uniqueness of the infinite-volume theory. The existence and reconstruction
statements and this leading-law statement all require their actual source
proofs; evaluating \(3\cdot3\) alone proves none of them.

**Sources:** [AFSourceBridge.lean][af], `canonical_award`,
`leading_all_directions`; [AcceptanceSpec.lean][acceptance], `LeadingTrace`.
The independent scalar OS bridge and the separate OPE endpoint have the
precise scopes in [source_identity_and_acceptance.md](source_identity_and_acceptance.md).

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[public]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/PublicWilson.lean
[lgt]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/LGTWilsonBridge.lean
[prior-audit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0d6283ea26755b4393ee75194c68b03fc33a6427/n1/research/october_rg_inheritance_audit_20261125/README.md
[colors]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean
[casimir]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Casimir.lean
[su2]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Examples/SU2.lean
[history]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean
[raw-axis]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pert/Asymptotics/RawAxis.lean
[family]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Source/Construction.lean
[scale]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean
[chain]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/docs/examples/OctoberChain.lean
[acceptance]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/AcceptanceSpec.lean
[af]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/AFSourceBridge.lean
