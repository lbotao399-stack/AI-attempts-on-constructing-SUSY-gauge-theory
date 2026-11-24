# SU(2) dimension and the selected centered trace

The [pinned October group](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/ConcreteSU2.lean) uses the defining two-dimensional complex representation. The source's three generators are
$$
 A=\begin{pmatrix}i&0\\0&-i\end{pmatrix},
 \qquad B=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
 \qquad C=\begin{pmatrix}0&i\\i&0\end{pmatrix}.
$$
Their real-linear coordinate map takes $(u_0,u_1,u_2)$ to $u_0 A+u_1 B+u_2 C$. The entries $\operatorname{Im}X_{00},\operatorname{Re}X_{01},\operatorname{Im}X_{01}$ recover the three real coordinates. Tracelessness and skew-Hermiticity prove surjectivity on the full one-parameter Lie submodule. The proof uses the private membership and spanning calculations from the [submission's displayed matrix basis](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Examples/SU2.lean), with attribution inside the new file. It then proves the linear bijection, its finrank consequence, and the specialization
$$
 \dim_{\mathbb R}\mathfrak{su}(2)=3,\qquad
 \frac{3\dim_{\mathbb R}\mathfrak{su}(2)}{\pi^4}=\frac9{\pi^4}.
$$

**Compiled.** The independent [dimension and target calculation](SU2Dimension.lean) compiled on the original public foundational objects with Lean 4.32.0, exit zero. All five public theorems report exactly the standard axiom set
`[propext, Classical.choice, Quot.sound]`. The third theorem specializes any matching limit while preserving its function and filter.

For traceless $2\times2$ matrices $X,Y$, direct entry multiplication gives
$$
 [X,[X,Y]]=2\operatorname{tr}(X^2)Y-2\operatorname{tr}(XY)X.
$$
With October's color metric this is the rank-one map $y\mapsto4\langle x,y\rangle x$ minus $4\langle x,x\rangle I$ on the three-dimensional real color space. Taking the real trace gives $-8\langle x,x\rangle$. Averaging the negative trace over the three normalized colors as in the [actual Casimir definition](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L178-L185) and substituting into the running coefficient gives
$$
 C_A=8,\qquad \frac{11 C_A}{24\pi^2}=\frac{11}{3\pi^2}.
$$
The final two compiled theorems prove these equalities for the submission's actual `SUtwo.casimir` and `SUtwo.slopeConstant`, including its choice of orthonormal frame.

The [selected-history calculation](selected_history_comparison.md) also compiles the normalized inverse-coupling limit for the finest-depth coupling of every submitted final witness, together with the Banach-valued signed-density inequality for every original gauge step.

**Same accepted witness.** [SU2TraceWitness.lean](SU2TraceWitness.lean) instantiates that compiled reduction with the original `accepted.trace_uv.leading`. The function is the selected-phase centered trace kernel `YMAFBridge.K₂ F` of that exact final witness `F`, at nonzero displacements tending to zero in the source's units. Its original table, extraction order, OPE reader, and contact prescription appear together in the existence statement. The seeded [CommonWitness.lean](CommonWitness.lean) matches the public source types under inspection: `Accepted.source` first supplies `L,Q,M,X`, then properties and contacts; `OPE.from_source properties.ope` is about the same `hierarchy F Q`; `Sequence.after` uses functional composition, so the refined period is definitionally `p ∘ q.per`. The first accepted table supplies the lattice regularity of the same previously fixed Wilson family. At this checkpoint the local build had not emitted the public review objects, so the two witness modules had only been source-checked. The public acceptance theorem supplies the analytic trace estimate. These calculations specialize its pure Yang–Mills statement.

From this directory, with the pinned Lean toolchain in the path, the [checker](check_su2_trace) uses completed public objects and creates only temporary review outputs:
```sh
python3 check_su2_trace /path/to/submissions/openai-20261028 --dimension-only
python3 check_su2_trace /path/to/submissions/openai-20261028 --review-objects /path/to/official/run/review-objects
```
