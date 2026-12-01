# Stationary quadratic cancellation in the October construction

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `identify_october_source`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

Source: committee `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, package `submissions/openai-20261028/`, original submission `3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

**Derived here:** the exact matrix cancellation behind `SliceRows.linear_energy`, its signed-orientation extension, and the complete norm calculation proving `SliceRows.accords`. All letters and named maps below are the source's own local identifiers. The calculation retains the Lie-algebra-valued fields and their inner products. The source theorem compiler and the uniform analytic estimates supplying the matrix data have separate verification status.

## 1. The objects and physical normalization

The source takes `S : StepData c f`, a fine-to-coarse step, and `T : Tube G S`. The tube contains the actual high and low paths `T.up`, `T.down`, their clips `T.high`, `T.low`, and the five rows in `T.R : Towers S.patch.L`. The exact side relation is

\[
f.\mathrm{val}=c.\mathrm{val}\,S.\mathrm{patch.L.val}.
\]

`F : Forest S.ratio` is the chosen rooted lattice forest. `x : LogField G c` is a complete coarse Lie-algebra-valued one-form. `B` and `Z` are the high and low `Bed` values used by `linear_energy`. Each bed contains its metric, its inverse, the row giving its square-root factorization, and the separate diagonal rows. [Step and tube][tube] · [Beds and towers][stacks]

The color inner product is the physical one. For source color vectors `x,y`,

\[
\langle x,y\rangle_{\mathbb R}
=-\frac{\operatorname{Re}\operatorname{Tr}
 (G.\mathrm{colorMat}(x)G.\mathrm{colorMat}(y))}{G.\mathrm{repDim}},
\qquad
\|G.\mathrm{colorMat}(x)\|_{\mathrm{Frobenius}}^2
=G.\mathrm{repDim}\,\|x\|^2.
\]

These are `trace_color` and `colorMat_norm`. There is no extra representation-dimension factor in the later color inner products. All sums over row addresses use counting measure; no division by the number of sites occurs. The real matrices act on these color-valued arrays by scalar multiplication, exactly as `flatF`, `flatI` and `flatN` do. [Color convention][colors]

The source writes `d 0 n` and `d 1 n` for the lattice coboundary matrices on the torus of side `n`. Their exact chain identity is

\[
(\mathrm d\,1\,n)(\mathrm d\,0\,n)=0.
\]

For a real two-form metric `H`, the source defines

\[
\mathrm K(H)=(\mathrm d\,1\,n)^{\mathsf T}H(\mathrm d\,1\,n).
\]

The transposes are adjoints for the counting inner products. `installed S.ratio` periodizes and reindexes the cover row on the actual torus; its definition contains no volume normalization. [Exact cochain and rooted identities][tree] · [Installed rows][installed]

## 2. The hypotheses actually used

`SliceRows.linear_energy` assumes `Towers.Diagonal S B Z T.R`. Its calculation uses that certificate's `trial` field, containing the two `Inputs` identities displayed in Section 3. The extra `transport` and `stays` fields remain in the source certificate but are not needed in this particular equality.

`SliceRows.accords` assumes both `P.Funds S T` and `SliceRows.Stamp T`. The stamp contains two beds, their `Diagonal` and `Roll` certificates, signed symmetry `Sworn`, attachment to the actual high/low paths, and two `Floor` certificates. `P.Funds` supplies the branch properties and the actual path bounds needed for the infinite path-row sums. [Exact statement and proof][voyage] · [Funds][funds]

For clarity, `Floor B p n η A` has the following literal content:

| Field | Exact content |
|---|---|
| `diagonalInv` | `B.diagonal.acts n * B.dual_diag.acts n = 1` |
| `inverse` | `B.metric.acts n * B.inverse.acts n = 1` |
| `roots` | `(B.full p n).transpose * B.full p n = B.metric.acts n` |
| `starts` | `B.metric.read 0 = 1` |
| `same` | `B.metric.acts n * d 1 n = B.diagonal.acts n * d 1 n` |
| `symmetric` | Both metric and diagonal matrices equal their transposes |
| `uniform` | Both matrices satisfy `Numeric` with the stated lower and upper constants |

`Numeric H η A` means, for every real array `v` of the appropriate matrix size,

\[
\eta\,\operatorname{dotProduct}(v,v)
\le \operatorname{dotProduct}(v,Hv)
\le A\,\operatorname{dotProduct}(v,v).
\]

The type `Floor` does not separately require `η > 0`; the actual construction supplies positive lower constants through `MapPrices.eta_pos` and `Horizon.Suffices.all`. This distinction matters when reading an arbitrary existential `Stamp`.

`B.full p n` has two entire layers: the direct curvature layer multiplied by `sqrt p.direct`, and the layer obtained by applying `B.roots.acts n`. Its `roots` identity therefore gives the metric factorization of precisely those two physical contributions. `Attached B W` identifies the root row with the sum of the actual coefficients in `W.row`, first on the cover. Absolute summability from `W.Bounds` then permits regrouping those coefficients by physical faces on the torus. This regrouping is proved in `layout_physical` and `ellLine_root`; it is needed before replacing the path expression by its matrix expression. [Metric identification][metric]

## 3. Rooted stationarity: derive both equations

Use the exact local identifiers from `linear_energy`:

\[
\begin{aligned}
W&=\operatorname{installed}(S.\mathrm{ratio},T.R.A0),\\
U&=\operatorname{extracted}(S,F,W),\\
M&=B.\mathrm{metric.acts}(f),
\qquad N=Z.\mathrm{metric.acts}(c),\\
D&=1-\operatorname{probe}(S)U.
\end{aligned}
\]

`W` is the supplied unrooted stationary response. `U` is its actual rooted response; `D` is its residual coarse response. These are matrices on full torus cochains. The `trial` field is exactly

\[
\begin{aligned}
\mathrm K(M)W&=\operatorname{mean}(S)^{\mathsf T}\mathrm K(N),\\
\operatorname{mean}(S)W
&=1-(S.\mathrm{kernel.penalty})^{-1}\mathrm K(N).
\end{aligned}
\]

The source's actual predictor derivative is rooted:

\[
\begin{aligned}
\operatorname{probe}(S)
&=\operatorname{mean}(S)
 +(\mathrm d\,0\,c)\operatorname{fixRoot}(S),\\
U&=W+(\mathrm d\,0\,f)\operatorname{straighten}(S,F,W).
\end{aligned}
\]

`straighten` uses the actual backwards hike to the forest root and subtracts the root-fixing value. Telescoping along that hike gives the source identities `root_gradient` and `centers`. In the first identity below, the source argument `a` is a fine scalar zero-form; in the second it is a coarse scalar one-form.

\[
\begin{aligned}
\operatorname{probe}(S)(\mathrm d\,0\,f)a
&=(\mathrm d\,0\,c)\operatorname{centered}(S,a),\\
\operatorname{centered}\!\left(S,
 \operatorname{straighten}(S,F,W)a\right)
&=-\operatorname{fixRoot}(S)Wa.
\end{aligned}
\]

Here `centered` is evaluation at the embedded coarse roots. The first identity follows from telescoping all path differences; the second uses the empty hike at a root. Consequently, as a full operator equality,

\[
\begin{aligned}
\operatorname{probe}(S)U
&=\operatorname{probe}(S)W
 +\operatorname{probe}(S)(\mathrm d\,0\,f)
       \operatorname{straighten}(S,F,W)\\
&=\operatorname{mean}(S)W
 +(\mathrm d\,0\,c)\operatorname{fixRoot}(S)W
 -(\mathrm d\,0\,c)\operatorname{fixRoot}(S)W\\
&=\operatorname{mean}(S)W\\
&=1-(S.\mathrm{kernel.penalty})^{-1}\mathrm K(N).
\end{aligned}
\]

The coboundary chain identity separately gives

\[
\begin{aligned}
\mathrm K(M)(\mathrm d\,0\,f)
&=(\mathrm d\,1\,f)^{\mathsf T}M
  (\mathrm d\,1\,f)(\mathrm d\,0\,f)=0,\\
(\mathrm d\,0\,c)^{\mathsf T}\mathrm K(N)
&=\big((\mathrm d\,1\,c)(\mathrm d\,0\,c)\big)^{\mathsf T}
 N(\mathrm d\,1\,c)=0.
\end{aligned}
\]

Thus the second stationarity equation is

\[
\begin{aligned}
\mathrm K(M)U
&=\mathrm K(M)W
 +\mathrm K(M)(\mathrm d\,0\,f)\operatorname{straighten}(S,F,W)\\
&=\operatorname{mean}(S)^{\mathsf T}\mathrm K(N)\\
&=\left(\operatorname{mean}(S)
 +(\mathrm d\,0\,c)\operatorname{fixRoot}(S)\right)^{\mathsf T}
 \mathrm K(N)\\
&=\operatorname{probe}(S)^{\mathsf T}\mathrm K(N).
\end{aligned}
\]

These are precisely `Precision.stationed`. No inverse of `K(M)` or `K(N)` has been used. Gradient and harmonic directions remain in their original domains. [Root definitions and telescoping][frame] · [Stationed proof][tree]

## 4. Calculate the entire stationary quadratic value

The first stationarity equation gives

\[
D=(S.\mathrm{kernel.penalty})^{-1}\mathrm K(N),
\qquad S.\mathrm{kernel.penalty}\,D=\mathrm K(N),
\]

where division is justified by `S.kernel.penalty_pos`. Substitution into the full quadratic form gives every cancellation explicitly:

\[
\begin{aligned}
U^{\mathsf T}\mathrm K(M)U
 +S.\mathrm{kernel.penalty}\,D^{\mathsf T}D
&=U^{\mathsf T}\operatorname{probe}(S)^{\mathsf T}\mathrm K(N)
 +D^{\mathsf T}\bigl(S.\mathrm{kernel.penalty}\,D\bigr)\\
&=\bigl(U^{\mathsf T}\operatorname{probe}(S)^{\mathsf T}
 +D^{\mathsf T}\bigr)\mathrm K(N)\\
&=\bigl(\operatorname{probe}(S)U+D\bigr)^{\mathsf T}\mathrm K(N)\\
&=\bigl(\operatorname{probe}(S)U+1-\operatorname{probe}(S)U\bigr)^{\mathsf T}
 \mathrm K(N)\\
&=\mathrm K(N).
\end{aligned}
\]

This is the complete matrix calculation of `Precision.action`. Symmetry or a positive spectral gap of `K(N)` is not required by this algebraic step.

The source's `shifted T F x` is `stretch F (x, relative F W x)`. The definitions of `relative` and `stretch`, together with `Precision.stays` on the forest trunks, identify this complete fine field with the rooted response `U` applied to `x`. The coarse residual is the action of `D` on `x`. Therefore the matrix equality is, in the source's physical color notation,

\[
\begin{aligned}
&\operatorname{gaugeFiscal}
 \bigl(B,\operatorname{shifted}(T,F,x),\operatorname{shifted}(T,F,x)\bigr)\\
&\quad+S.\mathrm{kernel.penalty}
 \sum_{i:\mathrm{Body}(1,c)}
 \left\|\operatorname{residual}
  \bigl(S,(x,\operatorname{shifted}(T,F,x))\bigr)(i)\right\|^2\\
&=\operatorname{gaugeFiscal}(Z,x,x).
\end{aligned}
\]

Equivalently,

\[
\boxed{
\operatorname{flatHess}\!\left(S,B,
 (x,\operatorname{shifted}(T,F,x)),
 (x,\operatorname{shifted}(T,F,x))\right)
=\operatorname{gaugeFiscal}(Z,x,x).
}
\]

This is `SliceRows.linear_energy`, with the full color inner products retained. [Physical tangent identification][pairing] · [Linear energy][voyage]

## 5. Check the factors of two and the noise coefficient

`flatHess` is the quadratic Hessian form, while the quadratic term in the action has one half of that value. The source's exact group normalization is

\[
G.\mathrm{price}(v)=\frac{G.\mathrm{chord}(v)^2}{2},
\qquad
G.\mathrm{chord}(v)
=\frac{\|G.\mathrm{mat}(v)-1\|_{\mathrm{Frobenius}}}
 {\sqrt{G.\mathrm{repDim}}}.
\]

For a differentiable group path `V` with `V 0 = 1` and matrix derivative `G.colorMat c`, this gives the actual punctured limit

\[
\lim_{t\to0,\;t\ne0}
 \frac{G.\mathrm{price}(V(t))}{t^2}
=\frac{\|c\|^2}{2}.
\]

`price_limit` proves it from the derivative, the Frobenius-to-color identity and continuity of the norm. The source's `noiseTaylor` consequently satisfies, for every branch tag `k`,

\[
\lim_{t\to0,\;t\ne0}
\frac{\operatorname{noiseTaylor}
 (S,\operatorname{represent}(t x),
 \operatorname{represent}(t y),k)}{t^2}
=\frac{S.\mathrm{kernel.penalty}}2
 \sum_{i:\mathrm{Body}(1,c)}
 \|\operatorname{residual}(S,(x,y))(i)\|^2.
\]

Here `x` is coarse and `y` fine, as in `flatHess`. The derivative of the actual prediction is `bills S y`, whose matrix is `probe S`. Replacing it by `mean S` would omit the root correction derived in Section 3. [Actual prediction and noise limit][flat]

For the path contribution, the exact periodized identity is

\[
\operatorname{gaugeFiscal}(B,a,b)
=\sum_{i:\mathrm{Face}(\mathrm{Per}\,n)}
\left[
 p.\mathrm{direct}\,
 \langle\operatorname{faceCurl}(i,a),\operatorname{faceCurl}(i,b)\rangle_{\mathbb R}
 +\langle\operatorname{ellLine}(W,i,a),\operatorname{ellLine}(W,i,b)\rangle_{\mathbb R}
\right].
\]

It follows from the two-layer square-root identity and the summable attachment of `W` to `B`, as detailed in Section 2. Thus `quadratic_limit` gives one half of this form. Signed symmetry and the proved vanishing second-order contribution of the cubic and quartic terms give `main_limit`. Adding `noise_limit` yields

\[
\lim_{t\to0,\;t\ne0}
 \frac{\operatorname{flat}(S,k,p,W,tz)}{t^2}
=\frac12\operatorname{flatHess}(S,B,z,z).
\]

These are limits of the actual source functions. They do not assert equality between the nonlinear action and its quadratic form at nonzero fields. [Path normalization][metric] · [Flat normalization][flat]

## 6. Signed orientations preserve the same quadratic value

For `s : Signed`, the source's local variables are

\[
a=\operatorname{pulled}(\operatorname{shifted}(T,F,x),s),
\qquad b=\operatorname{pulled}(x,s).
\]

`Sworn B f G` and `Sworn Z c G` identify the high and low `gaugeFiscal` values after this pullback. The noise equality is established from the physical kernel: `noisecash` transports the actual branch choice as well as both configurations. Combining it with `represent_pulled` gives equality of the two noise functions along the scaled fields for every real `t`. Their `noise_limit` limits therefore agree. Multiplying that equality by two, and adding the high-metric equality, yields

\[
\operatorname{gaugeFiscal}(B,a,a)
 +S.\mathrm{kernel.penalty}
  \sum_i\|\operatorname{residual}(S,(b,a))(i)\|^2
=\operatorname{gaugeFiscal}(Z,b,b).
\]

This is `oriented_energy`. It is derived for the pulled pair above; the proof does not silently replace the pulled fine field by a newly chosen stationary field. [Exact oriented proof][voyage]

## 7. Derive the full linear-cost equality

Use the local identifiers of `SliceRows.accords`, with the high bed now `B` and low bed `D` as in that proof:

\[
\begin{aligned}
w&=\operatorname{xLin}(T.\mathrm{low},T.\mathrm{down},b),\\
u&=\operatorname{xLin}(T.\mathrm{high},T.\mathrm{up},a),\\
v&=\operatorname{zLin}(S,a,b),\\
U&=\operatorname{zip}(\operatorname{flatF}(T),w),\\
V&=\operatorname{zip}(\operatorname{flatI}(T),w),\\
N&=\operatorname{zip}(\operatorname{flatN}(T),w),\\
r&=\sum_i\|w(i)\|^2.
\end{aligned}
\]

The letters in this section are local to `accords`; in particular `D` is its low bed and `N` is its third complete row reading. Every `xLin` value retains its color vector. Its two layers are `sqrt clip.direct` times `faceCurl`, and the full `ellLine`. Every `zLin` value is `sqrt S.kernel.penalty` times the actual coarse residual. Hence `momentSquares`, `noiseSquares`, and Section 6 give

\[
\boxed{\sum_i\|u(i)\|^2+\sum_i\|v(i)\|^2=r.}
\]

### 7.1 The two exact reconstruction identities

`Roll.m` is the matrix identity

\[
\begin{aligned}
&\operatorname{installed}(S.\mathrm{ratio},T.R.\mathrm{mf})^{\mathsf T}
 \operatorname{installed}(S.\mathrm{ratio},T.R.\mathrm{mf})\\
&\quad+(T.R.\mathrm{mn.acts}(c))^{\mathsf T}T.R.\mathrm{mn.acts}(c)
 +(T.R.\mathrm{o.acts}(c))^{\mathsf T}T.R.\mathrm{o.acts}(c)=1.
\end{aligned}
\]

It holds on arbitrary two-layer arrays. `Roll.oPart` and the path-to-root-row identification give `N = 0` for this particular `w`. Applying the full identity to `w` therefore gives `roll_d` in the form

\[
w=\operatorname{unzip}(\operatorname{flatF}(T),U)
 +\operatorname{unzip}(\operatorname{flatI}(T),V).
\]

The zero third reading is proved by its exact `oPart` equation; no field direction is removed to obtain this identity.

The other identity, `roll_l`, follows from `Roll.n` and `Roll.orthogonal`. Their literal matrix content is

\[
\sqrt{S.\mathrm{kernel.penalty}}
 (T.R.\mathrm{mn.acts}(c))^{\mathsf T}
=D.\mathrm{full}(T.\mathrm{low},c)(\mathrm d\,1\,c)
\]

and

\[
\begin{aligned}
&\operatorname{installed}(S.\mathrm{ratio},T.R.\mathrm{mf})^{\mathsf T}
 B.\mathrm{full}(T.\mathrm{high},f)(\mathrm d\,1\,f)\\
&\quad-\sqrt{S.\mathrm{kernel.penalty}}
 (T.R.\mathrm{mn.acts}(c))^{\mathsf T}\operatorname{mean}(S)=0.
\end{aligned}
\]

The required replacement of `mean` by the actual `probe` has zero difference, calculated exactly as

\[
\begin{aligned}
&\sqrt{S.\mathrm{kernel.penalty}}
 (T.R.\mathrm{mn.acts}(c))^{\mathsf T}
 (\operatorname{probe}(S)-\operatorname{mean}(S))\\
&=D.\mathrm{full}(T.\mathrm{low},c)(\mathrm d\,1\,c)
 (\mathrm d\,0\,c)\operatorname{fixRoot}(S)=0.
\end{aligned}
\]

Applying this equality to the full fine field `a`, and using `Roll.n` on the coarse field `b`, proves

\[
w=\operatorname{unzip}(\operatorname{flatF}(T),u)
 +\operatorname{unzip}(\operatorname{flatI}(T),v).
\]

This identity holds for arbitrary fine/coarse fields under its path and roll hypotheses. Their stationary relation is needed for the energy equality, not for `roll_l`. [Full cancellation maps][linear] · [Zero third reading][guide]

### 7.2 Compare norms and the mixed inner product

`unzip` is exactly the row adjoint of `zip`. The source's `arity` identity gives

\[
\sum_i\langle\operatorname{zip}(g,q)(i),p(i)\rangle_{\mathbb R}
=\sum_j\langle q(j),\operatorname{unzip}(g,p)(j)\rangle_{\mathbb R}.
\]

Apply it first to `U,V`, then use the first reconstruction identity:

\[
\begin{aligned}
\sum_i\|U(i)\|^2+\sum_i\|V(i)\|^2
&=\sum_j\left\langle w(j),
 \operatorname{unzip}(\operatorname{flatF}(T),U)(j)
 +\operatorname{unzip}(\operatorname{flatI}(T),V)(j)\right\rangle_{\mathbb R}\\
&=\sum_j\langle w(j),w(j)\rangle_{\mathbb R}=r.
\end{aligned}
\]

Apply it to the mixed pair `U,u` and `V,v`, then use the second reconstruction identity:

\[
\begin{aligned}
\sum_i\langle U(i),u(i)\rangle_{\mathbb R}
 +\sum_i\langle V(i),v(i)\rangle_{\mathbb R}
&=\sum_j\left\langle w(j),
 \operatorname{unzip}(\operatorname{flatF}(T),u)(j)
 +\operatorname{unzip}(\operatorname{flatI}(T),v)(j)\right\rangle_{\mathbb R}\\
&=\sum_j\langle w(j),w(j)\rangle_{\mathbb R}=r.
\end{aligned}
\]

All terms required for the squared distance are now fixed. Therefore

\[
\begin{aligned}
&\sum_i\|U(i)-u(i)\|^2+\sum_i\|V(i)-v(i)\|^2\\
&=\left(\sum_i\|U(i)\|^2+\sum_i\|V(i)\|^2\right)
 -2\left(\sum_i\langle U(i),u(i)\rangle_{\mathbb R}
       +\sum_i\langle V(i),v(i)\rangle_{\mathbb R}\right)
 +\left(\sum_i\|u(i)\|^2+\sum_i\|v(i)\|^2\right)\\
&=r-2r+r=0.
\end{aligned}
\]

Each summand is nonnegative. Hence every corresponding row agrees: `U = u` and `V = v`. The source defines `linearGuide` as the complete pair `U,V` and `linearCost` as the complete pair `u,v`, with row type `Rod c f = Twin f ⊕ Bond c`. We have obtained

\[
\boxed{\operatorname{linearCost}(T,a,b)
       =\operatorname{linearGuide}(T,b).}
\]

This is the full content of `SliceRows.accords`. The source proof implements the same final step by summing `E(i) = ||linearGuide T b i - linearCost T a b i||²` over all of `Rod c f`. [Adjoint pairing][tube] · [Final norm proof][voyage]

## 8. Relation to the actual stationary branch

The calculation above uses the specified linear tangent. It is not by itself an existence proof for a nonlinear stationary map. The source's `Critical F p W ρ` supplies a real-analytic map `ρ`, zero at the origin, for which the derivative in every free forest direction of `tested F k p W x` vanishes at `ρ x`, for every tag `k` near the origin. `Guessed` identifies its derivative with the original `relative F W` tangent. [Actual constraints][chart]

The exact inverse used to construct that branch is the derivative of the vertical gradient on the finite-dimensional space `AxisChart G F`. Its supplier is the separate positive `PriceGap` inequality

\[
\eta\sum_{i:F.\mathrm{Free}}\|v(i)\|^2
\le
\operatorname{iteratedFDeriv}_{\mathbb R}^{2}
  (\operatorname{tested}(F,k,p,W,0))(0)[v,v],
\qquad \eta>0.
\]

If the vertical derivative sends `v` to zero, the right side is zero. The positive lower bound forces every `v(i)=0`; finite dimension then gives invertibility. `exists_branch` applies the real-analytic implicit-function theorem to this operator. The same branch works for all tags because the actual tagged predictor functions agree on a neighborhood of the flat configuration, as proved in `tested_germ`. [Inverse and branch construction][f04] · [Tagged germs][choices]

`test_pair` additionally evaluates the complete Hessian with the candidate tangent in one argument. Its value is `gaugeFiscal` of the coarse arguments. Setting the other coarse argument to zero shows that the candidate tangent obeys the linearized stationary equation. The actual derivative of `ρ` obeys that equation by differentiation of `Critical`. Subtraction puts their difference in the kernel of the same invertible vertical derivative, so

\[
\operatorname{fderiv}_{\mathbb R}\rho(0)(x)
=\operatorname{relative}(F,W,x).
\]

`stationary_value` then uses the second-derivative chain rule. The term involving the second derivative of the branch is multiplied by the zero first derivative of the original action, leaving exactly the coarse Hessian. This yields `HeatG`, equality of the second jet with `gaugeFiscal/2`. This is a local fixed-period result; its proof does not establish a common neighborhood size over all periods. [Mixed Hessian calculation][pairing] · [Stationary value][f04]

## 9. Uniformity and remaining producer work

The exact identities in Sections 3–7 are valid for every finite torus and every full log field satisfying the displayed data contracts. They need no small-field cutoff or limiting argument to compare the linear expressions. Their physical interpretation and repeated use depend on the construction supplying those contracts.

The actual application `Opera.protocol` uses `B.M.H N (m+1)` and `B.M.H N m`, `B.plan.crossings`, `B.plan.stack`, `B.support.links`, the supplied signed symmetries, and `B.plan.all`. Its input has `m < N`. `B.support.cap` supplies the corresponding bounds on the actual paths. [Actual assembly][opera]

The powers retained by `Deep` are explicit. For its own source parameters `K : Towers L`, `α,C : ℝ`, and finite derivative order `X`, its clauses are

\[
\begin{gathered}
K.\mathrm{mn.strip}(\alpha,C),\qquad
K.\mathrm{o.strip}(\alpha,C),\qquad
K.\mathrm{mf.strip}\!\left(\alpha,\frac{C}{L.\mathrm{val}^{2}}\right),\\
\forall l:\mathrm{List}\,\mathrm{Axis},\quad |l|\le X
\ \Longrightarrow\ 
\begin{cases}
(\operatorname{advanceC}(L,K.A0,l)).\mathrm{strip}
 \!\left(\alpha,\dfrac{C}{L.\mathrm{val}^{1+|l|}}\right),\\[4pt]
(\operatorname{advanceC}(L,K.T,l)).\mathrm{strip}
 \!\left(\alpha,\dfrac{C}{L.\mathrm{val}^{2+|l|}}\right).
\end{cases}
\end{gathered}
\]

Here `|l|` denotes the source list length. For a row `R`, the source predicate `R.strip η A` requires, for each fixed pair of row labels `i,j`, summability and the exact bound

\[
\sum_{z:\mathrm{Cover}}
 e^{\eta\,\operatorname{size}(z)}|R(i,j,z)|\le A,
\]

where `size` is the unscaled integer one-norm. This predicate is per label pair; it is not a bound on the sum over both label sets. That distinction matters for cross rows whose index sets grow with the block length. These are additional supplied row estimates; the equalities of Sections 3–7 do not prove them. [Rows and widths][row-width]

| Quantity | Actual scope of uniformity |
|---|---|
| `Horizon.Suffices.all` | For each `m <= N`, every torus side `n` has metric and diagonal bounds with `MapPrices.η (clock.J m)` and `MapPrices.Ω (clock.J m)`. These depend on the stage, not on `N` or torus size. The lower constant is positive. |
| `Horizon.Suffices.rows` | Cover-row strip bounds have stage-dependent width and price, independent of `N` at fixed stage. |
| `Horizon.Suffices.costs` | The five tower rows and prescribed finite differences have `Deep` bounds at stage `clock.J (m+1)`. The definition retains the stated powers of the actual block length. |
| `Kin.Planned.gap` | The positive free-direction Hessian bound uses `PostCost.η (clock.J (m+1))` for every actual step, period and rooted forest. |
| `Kin.Planned.critical` | Supplies the actual critical map and its exact tangent at each step and period; it does not in this field assert a uniform radius for the analytic germ. |
| `Stamp` alone | Supplies the finite algebraic, metric and attachment witnesses; its existential constants alone are not a new stage-uniform bound. |
| `linear_energy` and `accords` | Exact equalities, with no error constant to be made uniform. They do not provide bounds on nonlinear remainders. |

No lower bound on the complete one-form kinetic matrix is inferred: its exact annihilation of gradients was used above. The construction's inverses and lower bounds concern the specified two-form metric or the finite free-direction Hessian, with their exact original domains.

This note reproduces the stationary matrix and norm calculations. It has not independently reconstructed the universal producer of all beds and tower rows, the nonlinear implicit-function radii, or the higher-jet, connected-activity and large-field estimates. Those remain separate work even after the two equalities here are understood. [Uniform contracts][stacks] · [Actual path and stationary contracts][planned]

## Source record and checking

The companion `stationary_source_registry.json` records source hashes and exact declaration tokens for this derivation. The shared checker verifies source identity and lexical declarations only; it does not compile the prose or prove the displayed calculations. Its result is stored separately from the official Lean replay.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[voyage]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Voyage.lean
[stacks]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/Stacks.lean
[tree]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/TreeMatch.lean
[frame]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/FrameResponse.lean
[installed]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/CellFourier/Shuttle.lean
[colors]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean
[funds]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Seeds.lean
[tube]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Rows.lean
[metric]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F03/Metric.lean
[flat]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F03/Flat.lean
[pairing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F04/Pairing.lean
[linear]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FLUCTUATIONS/Linear.lean
[guide]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Guide.lean
[chart]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PCalc/Chart.lean
[f04]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F04.lean
[choices]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F04/Choices.lean
[opera]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Opera.lean
[planned]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PCalc/Loop.lean
[row-width]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/CellFourier/Circulant.lean
