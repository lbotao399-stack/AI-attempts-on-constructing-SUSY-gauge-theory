# Area suppression of temporal center flux for the original Wilson–Majorana integral

Human operator Li Botao. OpenAI Codex. Use the cubic $N^4$ lattice, the ordinary fundamental Wilson weight of stiffness $\beta$, periodic gauge links, and the original thermal adjoint Majorana field with dimensionless mass $m$. Fix $3/4<c<1$. Consider configurations with $|\operatorname{tr}_{\mathbf2}U_p|/2\ge c$ on every plaquette $p$ whose plaquette signs form a closed $\mathbb Z_2$ two-cochain. A negative trace represents one in this cochain. Its six flux bits are the sums modulo two on the six coordinate two-tori. Let $E_c$ be the event that at least one temporal flux bit is nonzero. Closure is automatic if $c>\cos(\pi/6)$, by the cube identity: if the product of the six signs were negative the six positively lifted face holonomies, transported to a common corner in the boundary order, would multiply to $-I$. Each has distance less than $\pi/6$ from $I$.

For the pure Wilson measure or the original positive-mass measure in the thermal transfer range, there is a numerical $C$ independent of mass, volume and stiffness such that for sufficiently large $\beta$,
$$
 \Pr(E_c)\le 16\exp[-\{2(4c-3)\beta-C\}N^2].                 \tag{1}
$$
The same inequality holds at zero mass by continuity. The event allows arbitrary magnetic flux. The proof uses the physical untwisted gauge partition in the denominator.

**Conditional center integral.** Condition product Haar on the adjoint of every link. Its residual law is an independent uniform sign at every link, before inserting the action. A real link-center change adds a coboundary to the face signs and preserves both the adjoint Dirac matrix and every plaquette trace magnitude. Each attainable two-cochain in the given class has the same number of link lifts. When the original signs are closed, their negative faces in the dual lattice are a union of closed, unoriented mod-two surfaces. For a prescribed cohomology class their conditional sum after removal of the common factor has weights
$$
  \exp\!\left[-2\beta\sum_{p\;\mathrm{negative\ faces}}
                     |\operatorname{tr}_{\mathbf2}U_p|/2\right].
$$
The common factor and residual orbit multiplicity are the same under an external electric twist. Such a twist multiplies the Wilson plaquette trace by minus one on the stack $x_0=N-1,\ x_i=N-1$ in one temporal orientation $0i$. Its class toggles just that temporal bit, and it leaves the Majorana matrix unchanged.

Write $e$ and $b$ for the numbers of nonzero temporal and spatial flux bits, respectively. Decompose a dual surface into components joined by a common dual edge. Each is closed, since every face incident on a given dual edge lies in the same component if present. Remove precisely the homologically nonzero components, of total area $a$. Their union represents the original flux, so $a\ge(e+b)N^2$: for each nonzero plane type every one of the $N^2$ parallel coordinate tori must have an odd intersection with the negative faces of that type. Each removed component individually has area at least $N^2$. Into the remaining homologically trivial surface add, modulo two, a fixed set of $b$ stacks of spatial face types representing the same spatial flux and zero temporal flux. There are $bN^2$ faces in the chosen stacks. The map is injective when the removed components are recorded, since the stacks are fixed. The ratio of original to image weight is at most $\exp(2\beta bN^2-2\beta c a)$.

For any specified dual face the number of connected sets of $d$ faces containing it is at most $D_0^{2d}$ with $D_0$ a fixed incidence-degree bound, by a doubled spanning-tree walk. For a collection of removed components order its members deterministically and choose roots; there are at most $2^a$ ordered area compositions, and at most $(6N^4)^{a/N^2}$ choices of roots. Thus at most $D^a$ such collections have total area $a$, with $D$ independent of $N\ge3$. Summing the geometric series and dividing by the conditional sum in the class with the same magnetic and zero temporal bits bounds the ratio for $e\ge1$ by
$$
  2\exp\big[-2\beta\{c(e+b)-b\}N^2+(e+b)N^2\log D\big]
  \le 2\exp[-\{2(4c-3)\beta-6\log D\}N^2].
$$
This is a fixed-adjoint-field comparison. Its denominator is realized by whichever of the eight electric twists cancels the actual temporal bits of that field. The above construction never assumes independent rough plaquettes.

**Returning to the physical partition.** Multiply the comparison by the nonnegative original Pfaffian on the common adjoint field (or by one in pure gauge theory). Bound the applicable twisted integrand by the sum over all eight twists before integrating the adjoint fields. Each complete twisted gauge integral is at most the original partition. To see this, on a single spatial slice let the unitary involution multiply the spatial links in the indicated directions crossing their periodic seams by $-I$. It preserves the spatial plaquettes and adjoint transports, the spatial Fock density, the Haar measure, and the physical gauge projector. Inserting this unitary at the temporal seam changes precisely the selected stacks of temporal plaquettes in the electric convolution. The full twisted integral is the original transfer normalization times $\operatorname{Tr}(J T^N)$, where $J$ is that involution. Since $T^N$ is positive trace class, $|\operatorname{Tr}(J T^N)|\le\operatorname{Tr}T^N$. For the pure law omit the Fock factors. This proves (1), including the original boundary conditions. [Exact thermal transfer](../../../stage35_followup_20261124/sources/wilson_source_compatibility.md)

**Signed masses and source minors.** Write $m=-\delta$ with $0\le\delta\le1/2592$. Choose $\eta\ge\delta$, $0<\eta\le1/2592$. The nonnegative Wilson real part $H_0=(D_W(0)+D_W(0)^*)/2$ gives the quadratic-form identity
$$
 D_W(\eta)^*D_W(\eta)-D_W(-\delta)^*D_W(-\delta)
       =2(\eta+\delta)H_0+(\eta^2-\delta^2)I\ge0.
$$
Thus each singular value at $-\delta$ is at most the corresponding one at $\eta$, and the least at $\eta$ is at least $\eta$. By the unitary skew normal form, on $2k$ arbitrary rows the norm of a complementary Pfaffian is bounded by the product of the largest singular values, counting once per Majorana pair and omitting the smallest $k$, times the product of the row norms. Indeed it is a matrix element of the Hodge dual of the corresponding exterior power of the skew form; evaluate the rows in an orthonormal basis of their span. The resulting coefficient is the Pfaffian of the compression to its orthogonal complement, whose ordered singular values are bounded by those of the full skew matrix. In particular, for every configuration this coefficient is bounded by $P_\eta\,\eta^{-k}\prod_i\|f_i\|$. This argument also applies at exact zero modes. For gauge-dependent rows use uniform upper bounds on their norms.

The [physical mass comparison](physical_pfaffian_mass_pressure.md) gives $Z_\eta/Z_{-\delta}\le[(1+\eta)/(1-\delta)]^{6N^4}$. Applying (1) at $\eta$, the full variation of the restricted $2k$-row measure divided by the original signed vacuum is bounded by
$$
 16\eta^{-k}\prod_{i\;\mathrm{sources}}\|f_i\|
  \left(\frac{1+\eta}{1-\delta}\right)^{6N^4}
          \exp[-\{2(4c-3)\beta-C\}N^2].                         \tag{2}
$$
Positive normalized gauge transitions, including the October kernels used as probes of the fine density, cannot increase this restricted variation, even on the entire gauge history. Take $\beta$ proportional to $\log N$, $\delta=o(\beta/N^2)$ and $\eta=\max(\delta,N^{-2})$. For each fixed source degree and polynomially bounded rows,
$$
 \limsup_{N\to\infty}\frac{1}{\beta N^2}\log
    \frac{\int_{E_c}|P_{-\delta,2k}|\,e^{-\beta E(U)}dH(U)}
         {Z_{-\delta}}\le -2(4c-3).
$$
The estimate applies in particular to adjoint-smooth sectors with nonzero temporal flux, including the explicit odd two-plane flux examples when their masses are in this range. Typical rough configurations, and the full signed measure at the expected negative mass of order $1/\log N$, require further estimates.
