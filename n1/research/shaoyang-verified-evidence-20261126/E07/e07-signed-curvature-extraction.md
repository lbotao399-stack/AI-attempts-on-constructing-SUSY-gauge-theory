# Stage30 E07: an exact signed measurement for the one-internal-pair curvature channel

Independent source audit by OpenAI ChatGPT (Dot); human operator Shaoyang Guo. This is a measurement prescription with exact algebra regressions, not an evaluated interacting mixing coefficient or Ward closure.

**Pins.** All inputs here are at main `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`:
- [Original curvature sign and current](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L47-L80) and [full point-split cubic, source order and contacts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L326-L428).
- [Lifted covariance, retained rows, physical Pfaffian minors](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/ward/source_link_derivative.md#L53-L90); [original-link derivatives, coarse minors, and zeros](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/ward/source_link_derivative.md#L92-L168).
- [Exact forest Q, physical Q/sqrt(3), thermal convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/exact_blocking.md#L11-L35). Retain this Q, not the October centered/path-averaged construction.

## 1. Exact coefficient before integrating over gauge fields

Expand only the exact cubic part of B_α(x) of (19), in its displayed order:
`B_α^cub(x)= (g²/4) Σ b_{αi} T_{jk} λ_i λ_j λ_k`. All endpoint/direction/color labels are part of the sum. In T retain C and the forward plus transported incoming Wilson derivatives with their exact seam signs. No extra factorial: the baseline λ^T T λ sums both j,k orientations. Compute the lifted L=D_W+Q†Q, G=L^-1, K=GC^-1, A=C(3−3QGQ†), and the scalar w of (3). For the three inside pairings define the uncontracted fine row

    ell_{αp}=(g²/4) Σ b_{αi} T_{jk}
             [K_ij δ_kp − K_ik δ_jp + K_jk δ_ip].

This is an exact subset of the ordered Wick expansion; the remaining fine/coarse spectator coupling is not assumed to vanish. Use the gauge-invariant spinor spectator `H_β(y)=[Σ_a γ(F_y^a)λ_y^a]_β` at separated support (one fixed component is enough; sum with test/spin metric later). Let h_β be its fine row. Both curvature and spin-color spinor are in the same gauge frame, so the row maps covariantly and the complete field is gauge-invariant. For this pair-only portion the full unnormalized coefficient at fixed U is exactly

    W_{αβ}^{one}(x,y;U)
     = w [ (ell_α K h_β^T) M0(A)
            + M2(A; sqrt(3) ell_α GQ†, sqrt(3) h_β GQ†) ].

The first term is the residual fine contraction with the spectator; the second is the product of retained means integrated against the coarse Majorana law. Dropping either term changes the measurement. On a zero of the coarse Pfaffian evaluate the named minors directly, not an inverse, so the second term is still present. Nothing here equates the one-pair subset with the full cubic; the omitted graphs (including no inside pair) remain in separate buckets. This expression also is not the full Ward functional: (21) retains the true external source contact, and differentiating the original marked coefficient invokes the two- and four-position minors of source_link_derivative (6)–(7).

For a single-link tangent audit, differentiate the exact lifted contraction by
`XK=−G[X D_W+(XQ†)Q+Q†XQ]GC^-1` with algebraic reverse transports for complex continuations. In the differentiated row one must also differentiate T itself, including incoming orientation and ordered X_e X_(link,a) D_W; differentiating only K would lose gauge covariance. In the actual normalized gauge coefficient also differentiate w, h, the retained mean maps and coarse minors/denominator where appropriate. A local linearized background response is diagnostic, not the signed expectation defined below.

## 2. Minimal signed finite test

Choose a small allowed 3-divisible four-torus with the pinned antiperiodic time and actual Stage30 bare m,g, and two noncoincident clover neighborhoods at x,y. If no such separated supports fit a minimal cell torus, enlarge to a two-cell spatial extent rather than accept overlapping Ward contacts inadvertently. Fix one spatial plane or spin polarization via a predetermined gauge-invariant spectator coefficient h_β. To avoid an accidental symmetry zero, allow a general fixed spinor polarization pair, not only a scalar trace. Use identical U samples/quadrature nodes, gauge action and physical Z for:

1. numerator W^one above;
2. comparator W^F given by the same two-row formula with ell_α replaced by the curvature row at x;
3. optional positive reconstruction control: recombine both terms in comparator and verify against the corresponding original two-source complementary Pfaffian minor computed directly from CD_W on each sampled U. Check all signs at a regular background plus a separate algebraic singular fixture.

Integrate numerator and comparator with exp(−S_W/g²) dHaar and divide by the actual Z; for a measurement of their ratio this common denominator algebraically cancels, not their signed gauge weights. Write measured correlators as C_one, C_F. When the signed comparator is nonzero with independently checked error, c_H=C_one/C_F is the unique scalar that zeroes this **single spectator correlation**. This is a definition at (a,g,m,H), not an observable universal mixing constant. Use at least a second separation, plane, or independently weighted same-measure spectator as held-out validation, preferably the original physical Ward comparison channel. Record signed numerator and denominator uncertainty/cancellation, source ordering, and contact conventions. No inference from absolute Pfaffians, quenched gauge samples without exact signed reweighting, or individual invertible backgrounds. The finite physical law specified here has not been numerically integrated in this workline.

## 3. What the projector does and does not isolate

For ordered plane basis Γ_(μν)=γ_μγ_ν (μ<ν), all sixteen Clifford monomials are orthonormal in the normalized spin trace `(A,B)=Tr(A†B)/4`. Contract adjoint rows with the invariant δ_ab. A **fixed-field matrix channel** with one fine λ leg can be projected locally by this spin trace, and trivially its vector/scalar/other plane pieces disappear. For example for a same-site spin-by-color row R_{a}, the projection against the sigma-F direction is
`Σ_{a,plane} F_plane^a Tr(Γ_plane† R_a)/(4 Σ_{a,plane}|F_plane^a|²)`
for real F and nonzero denominator; at flat background use the exact derivative in a specified legal link tangent, never divide by F=0. For different output λ locations the trace remains a spin projector but does not identify site derivatives/contact operators; comparing sites requires explicit covariant transport and support. The fixed Stage30 forest does not furnish all reflections in a single decomposition. The Clifford trace therefore does **not** authorize discarding a mechanism with the same Clifford tensor, nor does a formal coincident Fierz identity delete point-split cubic terms.

To orthogonalize several genuinely different operator candidates O_j in the **signed** measure, choose specified dual spectators H_i and use `M_ij=<O_j H_i>`. Only if its smallest singular value is bounded away from the numerical/analytic uncertainty on the actual domain can one solve `M c = <B H_i>` and subtract those measured components. It is a signed cross-correlation matrix, not a positive Hilbert Gram; a nonzero column operator can have a null measured norm, and source-equivalent/current-contact operators can have indistinguishable columns. Do not condition away the vanishing regions and do not rank operators from their canonical dimensions alone.

## Regression

`python3 e07_signed_projection_controls.py` verifies all 16×16 Clifford pairings via exact symbolic matrices, demonstrates that the trace cannot separate two mechanisms in one tensor, checks 360 permutations of the occupied internal/spectator fermion labels against the fixed Wick signs including both remaining fine pairing and coarse-mean contraction, and checks a nonzero signed-null direction. This is algebraic validation, not interacting gauge data.
