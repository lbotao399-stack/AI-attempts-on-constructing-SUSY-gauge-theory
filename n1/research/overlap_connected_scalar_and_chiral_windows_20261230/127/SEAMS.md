# Spin signs and the smooth blocked column

## What survives the change of spin

The momentum meshes differ. At side $n=n_0 m L^s$ with $m,L$ odd, $q_f n$ is an odd multiple of $\pi$. The diagonal $q_f(1,1,1,1)$ is on the 4AP mesh. On the thermal mesh the spatial phases must equal $+1$, while the temporal phase must equal $-1$. No diagonal momentum can do that. **Wave** 18–54 and **Hierarchy** 33–52, 113–126 fix the two probes. **Hierarchy** 140–149 permits a common target and subsequences via a sum of two deficits. It gives no identification of the two fitted measures or their numerical vacuum integrals. The statement “differ in general” in **Hierarchy** 245–249 is insufficient to infer a nonzero lower bound for a given pair of fits.

This distinction leaves [the single-character test](WINDOWS.md) intact. It uses **Common** (1)–(3) and the same physical 4AP vacuum on both sides of the scalar extraction. The additional auxiliary comparison in **Application** 144–182, when invoked, concerns the origin of the physical nonzero input. No equality to a thermal experiment enters the obstruction.

## Correcting the smooth free-column coefficient

The following calculation uses the smooth comparison column in **Bands** (1), with $j=4$ and $\theta_b=1/b$. Write $b$ for its width, called $M$ there, distinct from the number of cells in the window proof. Let $p=q u$ with $u=e_0$ or $u=(1,1,1,1)$, and $a=|u|^2\in\{1,4\}$. Put $v=v_b(p)$ and $s=v\cdot v$. **Bands** (2)–(3), **Wave** (1), (3) and the trace in **Lifts** 259–273 give
$$
 W_u(q)=-\frac{2s}{(1+s)^2}\frac{v_0}{q}.
$$
Indeed the upper-right block of $-(1-P_b)P_+P_b$ equals $-\mathrm i s(\gamma\cdot v)_{+-}/(1+s)^2$. The color trace and the spin pairing give the factor two.

Every nonprincipal alias in **Bands** (2) has a zero of order at least eight at $p=0$ from $h_b^8$ and is regular there. For fixed $b$ the alias sum is therefore $O_b(q^8)$. The uniform analytic bounds of **Bands** 72–111 give the same order uniformly by Taylor expansion on a smaller disk. Put $z=p/b$, $H=h_b(z)^8$, $S=\sin z\cdot\sin z$ and $B=\omega(z)-k(z)$. The principal term is $v^{(0)}=HB\sin z/(bS)$, by rationalizing $\omega+k$. Its norm is of order $1/|q|$. The discarded aliases affect $W$ by $O(q^9)$ since the derivative with respect to $v$ of $s v_0/(1+s)^2$ is $O(|v|^{-2})$ there. Hence
$$
 W_u(q)=-\frac{2b\sin(q/b)}{q H B}
             \left(1+\frac{b^2 S}{H^2 B^2}\right)^{-2}+O(q^9).
$$
The needed expansions are
$$
 H=1-\frac{a(1-b^{-2})}{3}q^2+O(q^4),\qquad
 B=2-\frac{a}{2b^2}q^2+O(q^4),\qquad
 b^2 S=a q^2+O(q^4).
$$
The first follows by raising the product of the centered sine ratios to the eighth power. In the second, $\omega(z)=1+O(|z|^4)$ by **Bands** 88–94. Thus
$$
 W_u(q)=-1+
 \left(\frac a6+\frac{a}{12b^2}+\frac1{6b^2}\right)q^2+O(q^4),
 \qquad
 \lim_{q\to0}\frac{W_{(1,1,1,1)}(q)-W_{e_0}(q)}{q^2}
 =\frac12+\frac1{4b^2}.                                            \tag{1}
$$
The values for $b=1,3,5$ are $3/4,19/36,51/100$. Width five checks the symbol independently of which widths occur on the selected trajectory. The physical $q_f=\pi/n_0$ is fixed when the period grows.

## Which conclusions the estimates justify

* The free derivative in (1) does not force a difference of zeros. For example the linear families $E'_\chi(z)=(z-z_*)\mathcal D^\chi$ obey the size and remainder bounds in **Wave** (4)–(5) for a sufficiently small common nonzero $z_*$. Their readings have different slopes but the same root. This tests the proposed implication of those inequalities. It asserts no physical realization of the trial families. Likewise, a contraction estimate is an upper bound, and a sum of signed reset differences can cancel. Neither an integrated Casimir constant nor a decay rate for the interacting bilinear follows from a shift of the lowest allowed momentum.
* **Stationary** 347–378 compares matched Taylor data through degree two and explicitly limits that comparison. Even granting an additional higher link-derivative winding estimate, it cannot be substituted for a derivative in independent physical sources. **Products** 158–182 holds the fit fixed and uses the whole undivided polynomial. The distinction also applies to the row read in **Packet** 21–60.
* **Variation** 97–120 takes a norm before the first gauge integration. **Scalar** 239–275 bounds the normalized generating functional by separate extensive costs. At fixed scale the bound $\exp(C d^4-cd)$ grows with $d$ when $C>0$. That growth alone gives no lower bound on the quantity estimated. **Volume** 260–295 treats a free trivial-holonomy failure of thermal spatial positivity and leaves the interacting question open. The four-axis estimate of **Limits** 590–609, 645–690 concerns fixed cells after the cutoff limit. One such estimate per placement can coexist with a divergent sum over relative placements.
* The later **Catalog** 7086–7101, 7222–7238 and **Limits** 54–111 specify the subsequent scope and retained inputs. A proposed sufficient mechanism would still need its precise marked bounds. If it implied a uniform rooted absolute estimate on these unprojected chiral coefficients, equation (6) of [the window proof](WINDOWS.md) would exclude it for $\xi\ne0$. A bulk cancellation or a gap above each sector vacuum alone makes no such assertion about a mixed vacuum. For example a mixture of two signs has nonzero connected moments even when all intra-sector connected chiral moments of order at least two vanish.

This check compares the two boundary conventions. It supplies no interacting cross-character estimate, no sign-tail rate and no proof of the upstream November inputs.
