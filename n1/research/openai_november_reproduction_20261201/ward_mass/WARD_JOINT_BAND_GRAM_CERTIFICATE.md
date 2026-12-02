# Band-projected joint-source Gram certificate at the original Ward clock

Keep the coherent folded sign bands and weights of [the indefinite identity](WARD_INDEFINITE_FOLDED_WEIGHT.md). In a single positive-weight band \(s\in\{+,-\}\), let \(d=M_sD\), \(e=M_sR\) for \(s=+\) and \(e=M_-\tfrac34\gamma_0(\chi^E-\chi^B)\) for \(s=-\). For any set of original projected auxiliary readers \(X=(x_1,\ldots,x_r)\), read the joint Gram \(K=X^*X\) and vectors \(u=X^*d,\ v=X^*e\) under the same weight \(|c|\). Use the Moore--Penrose inverse so the identity applies also when the projected readings are linearly dependent. Set
\[
  a=\|d\|^2-u^*K^+u,\qquad b=\|e\|^2-v^*K^+v .
\]
They are nonnegative squared complement norms, and
\[
\operatorname{Re}\langle d,e\rangle\in
\big[\operatorname{Re}(u^*K^+v)-\sqrt{ab},
     \operatorname{Re}(u^*K^+v)+\sqrt{ab}\big].
\]
The subtraction is exact projection onto the span of native readers, not independent alteration of band marks. The interval is sharp over positive-semidefinite completions of the measured block: take the two orthogonal-complement vectors collinear with either relative sign. If their norms are zero, their mixed product is zero.

In the adverse band evaluate the full residual intensity jointly:
\[
 \|M_-\gamma_0(\chi^E-\chi^B)\|^2_{|c|}
 =\|M_-\chi^E\|^2_{|c|}
  +\|M_-\chi^B\|^2_{|c|}
  -2\operatorname{Re}\langle M_-\chi^E,M_-\chi^B\rangle_{|c|}.
\]
The spin factor is unitary and commutes with the band mask; an observed mixed electric--magnetic term can reduce the radius. Two separate norm upper bounds do not preserve that cancellation. The complement difference can equivalently be computed using the projected intensities and mixed readout.

Writing \(z_s=\operatorname{Re}(u_s^*K_s^+v_s)\), negativity follows if
\[
 -\|M_+D\|_c^2+z_+-z_-+\sqrt{a_+b_+}+\sqrt{a_-b_-}<0.
\]
This is an exact sufficient test from blocks of the original marked Gram, including original normalization and both arcs. The scalar interval for each band is sharp given its listed data alone; the joint physical law can impose additional constraints. This criterion has not been checked on the interacting measure.
