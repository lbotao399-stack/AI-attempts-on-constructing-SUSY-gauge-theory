# The scalar Osterwalder–Schrader acceptance: exact estimates and scope

Task: [#112, october-pure-reproduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/`.

This note reconstructs the scalar acceptance bridge on the **same final witness**, including the arity dependence, the diagonal-flat test domain, reflection positivity and the dominated-convergence step in clustering. Its elementary inequalities are worked out below. The construction of the selected phase, its complete field hierarchy and its radial clustering theorem remain explicitly identified source inputs. Reading this note or checking its source registry does not run Lean.

## 1. The observable and the test domain are fixed

`F : Spec.Final C o S` is the source's final witness: `C` is its Wilson family, `o` its extraction order and `S` its limiting table. `Trace.state F` is its already selected state. `Trace.traceField F` is its centered stress trace, a field of degree four. The scalar correlation is the literal source definition

\[
\mathrm{scalarKernel}(F,n,x)
=S.\mathrm{useAt}\bigl(\mathrm{Trace.state}(F),x,
  i\mapsto\langle4,\mathrm{Trace.traceField}(F)\rangle\bigr).
\]

There is one such observable and one state throughout the bridge. The source proves

\[
\mathrm{scalarKernel}(F,0,x)=1,
\qquad
\mathrm{scalarKernel}(F,1,x)=0.
\]

It also proves reality, smoothness away from coincidences, translation invariance, permutation symmetry and the appropriate rotation law. These assertions come from the selected table recorded in `F`. [Scalar definition and identities][scalar]

The target's `SpacetimeDim 3` is four-dimensional real spacetime with the maximum norm, and `NPointDomain 3 n` is its space of `n` ordered insertion positions, again with the maximum norm. `configEquiv n` is the source's fixed linear coordinate identification with `Points n`; it preserves Lebesgue measure and the time-reflection convention. [Coordinates][coordinates] · [Measure preservation][reflection-transport]

`ZeroDiagonalSchwartz 3 n` consists of Schwartz functions whose **every iterated Fréchet derivative vanishes whenever two insertion positions coincide**. Writing the source's derivative operator out rather than introducing a new derivative symbol, the condition is

\[
\forall j\in\mathbb N\ \forall x,\qquad
\bigl(\exists i\ne k,\ x(i)=x(k)\bigr)
\Longrightarrow
\mathrm{iteratedFDeriv}(\mathbb R,j,f,x)=0.
\]

The source uses the real-valued total function

\[
\mathrm{targetKernel}(F,n,x)=
\begin{cases}
\operatorname{Re}\mathrm{scalarKernel}(F,n,\mathrm{configEquiv}(n,x)),
   &x\text{ has distinct insertion positions},\\
0,&x\text{ has coincident insertion positions}.
\end{cases}
\]

Reality of the selected scalar kernel identifies the first branch with that complex kernel itself. On the second branch the test function is zero. Consequently the exact target functional is

\[
\begin{aligned}
\mathrm{schwinger}(F,n,f)
&=\int_{\mathrm{NPointDomain}(3,n)}
 \mathrm{targetKernel}(F,n,x)f(x)\,dx\\
&=\int_{\mathrm{NPointDomain}(3,n)}
 \mathrm{scalarKernel}(F,n,\mathrm{configEquiv}(n,x))f(x)\,dx.
\end{aligned}
\]

The proof below supplies absolute integrability. No extension to arbitrary tests on the coincidence loci is determined by assigning the kernel the value zero there. The independently compared scalar interface has this diagonal-flat test domain. [Exact target][target] · [Test definition][zero-diagonal] · [Pairing identity][tempered]

## 2. The input estimate must retain one pair of constants for every arity

`scalarKernel_all_arity_bound` obtains one positive real `K` and one natural number `A`, both independent of `n`, such that

\[
\forall n\in\mathbb N\ \forall r\in(0,1]\ \forall x,\qquad
\mathrm{spaced}(r,x)
\Longrightarrow
\left|\mathrm{scalarKernel}(F,n,x)\right|
\le K^n\left(\frac nr\right)^{An}.
\]

Here `spaced(r,x)` means every pair of distinct insertion positions has source cube distance at least `r`. The input is `Work.B11.phase_cap`, applied with the **fixed** degree four and the norm of `S.representative 4 (Trace.traceField F)`. Its source contract controls complete words with bounded label degree and norm, uniformly over their length and receiving phase. `phase_cap` puts the whole word into a padded slab and applies the source's `Spread.AllCopy` bound and character norm bound. The construction of `AllCopy` is a deeper imported analytic input in this note. [Arity proof][arity] · [Actual phase bound][phase-cap]

For the target variables the source's `separation x` is the minimum of `1` and all pair distances with distinct insertion indices; zero distances at coincidences are included. For an empty set of pairs it is `1`. If `x` has distinct insertion positions,

\[
0<\mathrm{separation}(x)\le1.
\]

The complete conversion is

\[
\begin{aligned}
|\mathrm{targetKernel}(F,n,x)|
&\le K^n\left(\frac{n}{\mathrm{separation}(x)}\right)^{An}\\
&=K^n n^{An}\,\mathrm{separation}(x)^{-An}\\
&\le K^n n^{An}\,\mathrm{separation}(x)^{-(A+1)n}.
\end{aligned}
\]

The last inequality uses the stated upper bound `separation x ≤ 1`. Increasing the exponent by `n` gives strictly positive singular order whenever `n > 0`. The zero-arity case will be treated directly. A bound with separately chosen constants for each `n` would not supply the growth condition derived in Section 4.

## 3. Flatness cancels the singularity with an explicit constant

The names `N,k,L,a,x` in this section are the source arguments of `weighted_norm_le_pow_mul_sup_seminorm_of_flat`. The positive integer `N` is a singular order, `k` a polynomial decay weight and `L` an integer with `k ≤ L` and `N ≤ L`. The point `a` is on a coincidence locus where every derivative of order less than `N` vanishes. The point `x` satisfies `‖x-a‖ ≤ 1`.

For any `y` on the segment from `a` to `x`,

\[
\|x-y\|\le1,
\qquad
1+\|x\|\le2(1+\|y\|).
\]

`SchwartzMap.seminorm ℝ u v f` is the supremum of `‖x‖^u` times the norm of the `v`th Fréchet derivative. In the following formulas the maximum is over both integers `u,v ≤ L`; it is exactly the finite seminorm supremum used in the source. The source's weighted derivative estimate gives

\[
\begin{aligned}
(1+\|x\|)^k
\|\mathrm{iteratedFDeriv}(\mathbb R,N,f,y)\|
&\le 2^k(1+\|y\|)^k
\|\mathrm{iteratedFDeriv}(\mathbb R,N,f,y)\|\\
&\le 2^{k+L}
\max_{0\le u,v\le L}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f).
\end{aligned}
\]

The Taylor inequality in the source is proved by induction on `N`, using the mean-value inequality at every step. Its deliberately coarse constant is `1`:

\[
\|f(x)\|
\le \|x-a\|^N
 \sup_{y\in[a,x]}
 \|\mathrm{iteratedFDeriv}(\mathbb R,N,f,y)\|.
\]

Indeed the zero-order case is immediate. In the successor step `f(a)=0`, the derivative has its first `N` derivatives zero at `a`, and the segment to any intermediate point is contained in `[a,x]`. Applying the induction hypothesis to the derivative and then the mean-value inequality multiplies the bound by one additional factor `‖x-a‖`. Thus

\[
(1+\|x\|)^k\|f(x)\|
\le \|x-a\|^N\,2^{k+L}
\max_{0\le u,v\le L}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f).
\]

When `separation x < 1`, the finite set of pair distances has a minimizing pair. There is a point on that pair's coincidence locus at exactly this distance in the joint maximum norm. Substitution in the preceding estimate cancels the entire inverse separation factor. When `separation x = 1`, the zeroth-derivative Schwartz estimate gives the same conclusion directly. Hence

\[
\mathrm{separation}(x)^{-N}\|f(x)\|
\le
2^{k+L}
\max_{0\le u,v\le L}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f)
(1+\|x\|)^{-k}.
\]

The proof works unchanged for the source's affine coincidence loci. Its constants do not depend on the translations defining those loci. That uniformity is used again for clustering. [Complete Taylor and flatness inequalities][flat]

Set the decay weight to the source's value `k = 5n`. The joint maximum norm gives

\[
\prod_{i=1}^{n}(1+\|x(i)\|)^5
\le(1+\|x\|)^{5n},
\qquad
(1+\|x\|)^{-5n}
\le\prod_{i=1}^{n}(1+\|x(i)\|)^{-5}.
\]

For a kernel bounded by `B separation(x)^{-N}`, and `L ≥ max(5n,N)`, the resulting complete majorant is

\[
\boxed{
|\mathrm{targetKernel}(F,n,x)f(x)|
\le
B\,2^{5n+L}
\max_{0\le u,v\le L}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f)
\prod_{i=1}^{n}(1+\|x(i)\|)^{-5}.
}
\]

At a coincidence the left side is zero because the test is zero, so the bound covers all configurations. The fifth power is integrable in four real dimensions. Finite-product integration therefore gives

\[
|\mathrm{schwinger}(F,n,f)|
\le B\,2^{5n+L}
\left(\int_{\mathrm{SpacetimeDim}(3)}(1+\|x\|)^{-5}\,dx\right)^n
\max_{0\le u,v\le L}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f).
\]

### Exact value of the elementary integration constant

The source calls this one-point integral `W` and only needs its finiteness and nonnegativity. In its actual maximum-norm coordinates with product Lebesgue measure, the ball of radius `r` has volume `(2r)^4`. Consequently its exact value is

\[
\begin{aligned}
W
&=\int_{\mathbb R^4}(1+\|x\|_{\infty})^{-5}\,dx\\
&=64\int_0^{\infty}\frac{r^3}{(1+r)^5}\,dr\\
&=64\int_0^1 t^3\,dt
\qquad\left(t=\frac{r}{1+r},\ dr=\frac{dt}{(1-t)^2}\right)\\
&=64\left[\frac{t^4}{4}\right]_0^1
=16.
\end{aligned}
\]

Here `r,t` are the integration variables in this explicit change of variable. This evaluation is an additional handwritten calculation; the submitted Lean proof leaves `W` as the integral. The finite-product integral in the preceding estimate is therefore exactly `16^n`. [Weight definition][weights] · [Target norm and measure][spacetime]

## 4. The corrected arity growth bound, including arity zero

Return to the source's constants `K,A` from Section 2. The source chooses

\[
s=\max(5,A+1),\qquad L=ns,
\qquad N=(A+1)n.
\]

For `n>0` these choices meet every hypothesis of Section 3. Before absorbing the arity cost, the estimate is

\[
|\mathrm{schwinger}(F,n,f)|
\le K^n n^{An}\,2^{(5+s)n}\,16^n
\max_{0\le u,v\le ns}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f).
\]

The positive-term exponential series gives the exact inequality

\[
\frac{n^n}{n!}\le e^n,
\qquad
n^{An}=(n^n)^A\le e^{An}(n!)^A.
\]

The source uses `W+1` in order to obtain strict positivity of its growth constant from `W ≥ 0` alone. With the evaluated `W`, its own choice of the positive real constant `β` is

\[
\beta=K e^A 2^{5+s}(W+1)
=17K e^A2^{5+s}>0.
\]

This `β` is the growth constant in `ArityGrowth.lean`. For every positive arity,

\[
\begin{aligned}
|\mathrm{schwinger}(F,n,f)|
&\le K^n e^{An}(n!)^A2^{(5+s)n}16^n
\max_{0\le u,v\le ns}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f)\\
&\le \beta^n(n!)^A
\max_{0\le u,v\le ns}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f).
\end{aligned}
\]

For `n=0`, the configuration space has one point, of measure `1`. The scalar kernel is `1`, so

\[
\begin{aligned}
\mathrm{schwinger}(F,0,f)&=f(0),\\
|\mathrm{schwinger}(F,0,f)|
&\le\mathrm{SchwartzMap.seminorm}(\mathbb R,0,0,f)\\
&=\beta^0(0!)^A
\max_{0\le u,v\le0}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,f).
\end{aligned}
\]

Thus the accepted `OSArityLinearGrowthCondition` has

\[
\mathrm{sobolev\_index}=\max(5,A+1),\qquad
\alpha=1,\qquad
\beta=17K e^A2^{5+\max(5,A+1)},\qquad
\gamma=A.
\]

The original source leaves `β` expressed with the integral `W`; the numerical substitution above uses only its norm and measure conventions. No universal numerical value of `K` or `A` is asserted: the supplied slab bound existentially provides them for this fixed observable. The seminorm order grows linearly with the number of insertions. [Exact growth proof][arity] · [Corrected acceptance definition][growth] · [Record assembly][remaining]

## 5. Reflection positivity retains every mixed-arity entry

The source's `osConjTensorProduct` forms the tensor product after complex conjugation and time reflection of the first test. `OrderedPositiveTimeRegion` requires strictly ordered positive insertion times. For tests supported in that region, the reflected product is flat at all coincidences, including coincidences between the two groups of positions. Therefore the target's diagonal-flat wrapper has the same underlying function.

For compact tests `h(i)` of respective degrees `degree(i)`, the source proves an equality of **each** reflected pairing:

\[
\begin{aligned}
&\mathrm{schwinger}\Bigl(F,\mathrm{degree}(i)+\mathrm{degree}(j),
  \mathrm{ZeroDiagonalSchwartz.ofClassical}
  (h(i).\mathrm{osConjTensorProduct}(h(j)))\Bigr)\\
&\quad=\int z,
 (\mathrm{Trace.state}(F)).\mathrm{smeared}\Bigl(
 \mathrm{timeAxis},
 \mathrm{tracePastTest}(F,h(i),h_c(i),h_h(i)),
 \mathrm{tracePastTest}(F,h(j),h_c(j),h_h(j)),z\Bigr)\,dz.
\end{aligned}
\]

Here `h_c` and `h_h` denote the source's compact-support and ordered-support hypotheses; they are proof arguments, not numerical factors. This equality uses the unit-Jacobian coordinate identification, the actual reflected field identity and the same selected state. Source reflection positivity then gives, for every finite number `N` of tests and every complex coefficient family `c`,

\[
\operatorname{Re}
\sum_{i=1}^{N}\sum_{j=1}^{N}
\overline{c(i)}c(j)
\mathrm{schwinger}\Bigl(F,\mathrm{degree}(i)+\mathrm{degree}(j),
 \mathrm{ZeroDiagonalSchwartz.ofClassical}
 (h(i).\mathrm{osConjTensorProduct}(h(j)))\Bigr)
\ge0.
\]

Every cross term is present, including arity-zero terms. [Pairing transport][reflection-transport] · [Positive form][reflection]

To remove compactness, the source chooses a smooth compactly supported function `χ` equal to `1` on the closed unit ball. Its approximants are the original test multiplied by

\[
\chi\bigl((j+1)^{-1}x\bigr).
\]

Their topological supports stay inside the original ordered region. The
convergence controls every weighted derivative. In the source lemma
`seminorm_dilateCutoff_sub_le`, `f` is one fixed Schwartz test, `k` is the
weight order, `n` is the derivative order in this lemma, and `R ≥ 1` is
the dilation size. Thus `n` in this calculation does not denote a changing
number of insertions. Its exact estimate is

\[
\begin{aligned}
&\mathrm{SchwartzMap.seminorm}\!\left(
 \mathbb R,k,n,
 x\mapsto\chi(R^{-1}x)f(x)-f(x)\right)\\
&\quad\le\frac1R\sum_{i=0}^{n}\binom ni
 \bigl(\mathrm{SchwartzMap.seminorm}(\mathbb R,0,i,\chi)+1\bigr)
 \mathrm{SchwartzMap.seminorm}(\mathbb R,k+1,n-i,f).
\end{aligned}
\]

For `‖x‖ < R`, the cutoff error is zero in a neighborhood of `x`, so all
of its derivatives vanish. For `R ≤ ‖x‖`, the complete product-rule sum
uses the two bounds

\[
\begin{aligned}
\left\|\mathrm{iteratedFDeriv}\!\left(
 \mathbb R,i,y\mapsto\chi(R^{-1}y)-1,x\right)\right\|
&\le\mathrm{SchwartzMap.seminorm}(\mathbb R,0,i,\chi)+1,\\
\|x\|^k\left\|\mathrm{iteratedFDeriv}(\mathbb R,n-i,f,x)\right\|
&\le\frac1R\,
 \mathrm{SchwartzMap.seminorm}(\mathbb R,k+1,n-i,f).
\end{aligned}
\]

The finite sum is independent of `R`. Taking `R = j+1` therefore gives
convergence in every Schwartz seminorm, hence in the full Schwartz
topology. [Exact cutoff estimate][cutoff-estimate]

Reflection and tensor product are continuous in that topology, and the integral functional is continuous by Section 3. Every entry of the finite sum converges, so the real limit remains nonnegative. Finally `source_OSInnerProduct_nonneg_of_family` takes all arities from `0` through the given Borchers sequence's finite bound and uses coefficients `1`. This is the literal target reflection-positivity statement. [Support-preserving approximation and complete finite-sum proof][reflection-approximation]

## 6. Clustering needs a majorant independent of the displacement

`blockShift n m a` leaves the first `n` positions fixed and translates the last `m` positions by `a`. `splitFirst` and `splitLast` recover those two groups. The source's selected-phase radial clustering gives, for separated positions in each group and any sequence with `‖a(k)‖ → +∞`,

\[
\begin{aligned}
&\mathrm{targetKernel}\bigl(F,n+m,
 \mathrm{joinConfig}(x,y,a(k))\bigr)\\
&\qquad\longrightarrow
\mathrm{targetKernel}(F,n,x)\,
\mathrm{targetKernel}(F,m,y).
\end{aligned}
\]

The two groups are jointly separated once `‖a(k)‖ > ‖x‖+‖y‖`: an equality between a position from each group would imply the reverse weak inequality by the triangle inequality. The radial clustering theorem for the selected state is a deeper source input here. [Target conversion][cluster-target] · [Radial source supplier][cluster-kernel]

The target axiom quantifies over translated tests `g_a` and **joint diagonal-flat tests** `fg_a` satisfying

\[
g_a(y)=g(y-a),
\qquad
fg_a(x)=f(\mathrm{splitFirst}(n,m,x))
             g_a(\mathrm{splitLast}(n,m,x)).
\]

The existence of such a joint flat test is part of this conditional formulation. It is not silently assumed for every arbitrary product of Schwartz functions.

In `schwinger_cluster_sequence`, the source names the fixed unshifted product `q = f.tensorProduct g`. The preceding identities imply

\[
q(x)=fg_{a(k)}\bigl(x+\mathrm{blockShift}(n,m,a(k))\bigr).
\]

All derivatives of `q` therefore vanish on the translated coincidence loci. For an arbitrary translated configuration `x+b`, its separation is exactly the source's affine separation with shifts `b(j)-b(i)`. Apply Section 3 with those shifts. For the fixed total arity, let `N,B` be the source's kernel order and bound, and let `L = max(5(n+m),N)`. The majorant constant is the source's

\[
D=B\,2^{5(n+m)+L}
\max_{0\le u,v\le L}\mathrm{SchwartzMap.seminorm}(\mathbb R,u,v,q).
\]

For **every** admissible displacement,

\[
\left|\mathrm{targetKernel}
 (F,n+m,x+\mathrm{blockShift}(n,m,a(k)))q(x)\right|
\le D\prod_{i=1}^{n+m}(1+\|x(i)\|)^{-5}.
\]

The right side has integral `D16^{n+m}` and is independent of `k`. This is the exact domination required for passing the cluster limit through the integral. If one group already has coincident positions, its flat test is zero, and the weighted pointwise limit holds there too. [Uniform translated majorant][cluster-domination]

Dominated convergence and product-measure integration now give

\[
\begin{aligned}
\lim_{k\to\infty}\mathrm{schwinger}(F,n+m,fg_{a(k)})
&=\int
 \mathrm{targetKernel}(F,n,x)
 \mathrm{targetKernel}(F,m,y)f(x)g(y)\,dx\,dy\\
&=\left(\int\mathrm{targetKernel}(F,n,x)f(x)\,dx\right)
  \left(\int\mathrm{targetKernel}(F,m,y)g(y)\,dy\right)\\
&=\mathrm{schwinger}(F,n,f)\,
  \mathrm{schwinger}(F,m,g).
\end{aligned}
\]

`E4_cluster_norm` converts this statement for every escaping sequence into the uniform radius statement by contradiction. If no radius worked for some fixed positive error, choose a displacement of norm greater than each integer with error at least that amount. The resulting escaping sequence contradicts the displayed limit. `E4_cluster` then converts the maximum-norm radius to the spatial-radius convention of the target. Its choice is twice `max(R,0)+1`, which suffices because the square of the spatial Euclidean norm is at most three times the squared spacetime maximum norm. [Full integral proof][cluster-schwartz] · [Final quantifier conversion][complete]

## 7. What has and has not been reconstructed here

The argument retains one `F`, one selected state and one centered trace throughout normalization, integrability, arity growth, reflection positivity and clustering. The scalar acceptance record consists of these proofs, not independent existential choices for each axiom.

The source provides all-field reconstruction, phase-average identities, operator-content statements and further OPE/contact conclusions elsewhere. They are distinct from this scalar comparison. In particular the periodic lattice-limit table is related to the phase ensemble by averaging whole-word expectations; it is not identified with the selected state's expectations. The accepted combined statement retains that distinction. [Acceptance specification][acceptance]

The handwritten reconstruction here closes the elementary growth, normalization, support-approximation and dominated-convergence calculations. The deep source inputs still requiring their own analytic reconstruction are the complete slab bounds, the construction and properties of the selected phase, and the radial clustering supplier. The official build and kernel-comparison receipts are recorded separately in the packet's replay directory.

[scalar]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/SourceScalar.lean
[coordinates]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/Coordinates.lean
[reflection-transport]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ReflectionTransport.lean
[target]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/TargetKernel.lean
[zero-diagonal]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/YangMills/OSRecon/Vendored/ZeroDiagonal.lean
[tempered]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/Temperedness.lean
[arity]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ArityGrowth.lean
[phase-cap]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B11.lean
[flat]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ImportedDiagonalFlatBounds.lean
[weights]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ImportedCenterWeights.lean
[spacetime]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/YangMills/OSRecon/Vendored/Spacetime.lean
[growth]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/YangMills/OSRecon/Growth.lean
[remaining]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/RemainingObligations.lean
[reflection]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ReflectionPositivity.lean
[reflection-approximation]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ImportedReflectionApproximation.lean
[cutoff-estimate]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ImportedSchwartzCutoffs.lean
[cluster-target]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ClusterTarget.lean
[cluster-kernel]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ClusterKernel.lean
[cluster-domination]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ClusterDomination.lean
[cluster-schwartz]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/ClusterSchwartz.lean
[complete]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/CompleteOS.lean
[acceptance]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/AcceptanceSpec.lean
