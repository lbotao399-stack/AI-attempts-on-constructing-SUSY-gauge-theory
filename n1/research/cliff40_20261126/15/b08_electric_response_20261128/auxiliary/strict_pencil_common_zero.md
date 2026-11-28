# Strictness of every real current combination does not imply a nonzero original electric response

27 November 2026, America/Los_Angeles (host date: 28 November 2026, UTC). Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.  
Task: Issue 149, original Wilson–Majorana B08.3; auxiliary logical control.  
Input revision: `1720a3f3f4ee8fa7eec212b41b415f98b860664a`, PR 166.  
Bounded repository output: `n1/research/cliff40_20261126/15/b08_electric_response_20261128/auxiliary`. No canonical metadata is changed.  
First missing actual-model estimate: exclude the simultaneous original electric response zero at an original critical numerator zero.

## 1. Precise scope

The following complete auxiliary thermal Fock construction has all of these properties at the same observation time:

- A strictly positive transfer on all 64 states of six complex canonical modes, with norm exactly one.
- The complete four-spinor coherent Majorana column in each of three adjoint color positions, with the inherited coherent adjoint.
- Two real source pieces whose sum is the full source, with all six modes in each piece and every source coefficient nonzero and of absolute value at most one.
- The exact full current identities \(T_0=\gamma_0\chi^E\) and \(S_0=\gamma_0\chi-2T_0\).
- A strictly positive self Wronskian for every nonzero real linear combination of \(\chi^E,\chi^B\), and a positive definite real centered-derivative Gram form on their real span.
- Both original electric response readouts equal to zero: \(\tau_1=\tau_2=0\). Consequently both the original determinant and numerator equal zero.

This is an auxiliary canonical operator construction. It is not the Wilson clover source dictionary, an integration over the Wilson gauge law, a realization of the physical Gauss constraint, or evidence of a physical common zero. Its implication is confined to logic: the strictness statements above do not by themselves establish original-source admissibility. Additional Wilson dynamics are still required.

The earlier complete auxiliary implementations and conventions are imported without alteration from the source pins in section 7. Their full four-spinor frame, two factors of the transfer in each marked column, complete occupation trace, and original scalar normalization are retained.

## 2. Complete positive transfer and fixed source coefficients

Use the six canonical modes \(c_j\) already used by the inherited auxiliary construction. Retain all their canonical anticommutation relations and all 64 occupation states. Put two modes in each color and take

\[
T=
2^{-[c_1^\dagger c_1+1-c_2^\dagger c_2+
       c_3^\dagger c_3+1-c_4^\dagger c_4]}
3^{-[c_5^\dagger c_5+1-c_6^\dagger c_6]}.
\tag{1}
\]

The exponents are nonnegative integers. Thus \(0<T\le I\) on the whole Fock space and \(\|T\|=1\). One member of each color pair carries the opposite signed transition energy. No canonical mode or state is removed or redefined. Summing every occupation gives

\[
Z_N=\operatorname{Tr}T^N
=(1+2^{-N})^4(1+3^{-N})^2.
\tag{2}
\]

Fix \(3\mid N\), \(N\ge18\). The positive rational number used in the coefficients is

\[
r_N=
\frac{9(2^{-N/3}-2^{-2N/3})(1+3^{-N})}
     {16(3^{-N/3}-3^{-2N/3})(1+2^{-N})}>0.
\tag{3}
\]

It depends on the chosen period only. In every centered difference below, it is held fixed at exactly this value at all three neighboring times.

Let \(\lambda^a\) be the complete inherited canonical coherent Majorana column of color \(a\), with the same charge-conjugation signs. Define the complete marked columns by

\[
\begin{aligned}
T_\chi&=
T\frac{\lambda^1+\lambda^2+\lambda^3}{1+r_N}T,\\
T_{\chi^E}&=
T\frac{\tfrac12\lambda^1+\tfrac12\lambda^2-r_N\lambda^3}
       {1+r_N}T,\\
T_{\chi^B}&=
T\frac{\tfrac12\lambda^1+\tfrac12\lambda^2+(1+r_N)\lambda^3}
       {1+r_N}T.
\end{aligned}
\tag{4}
\]

Every displayed coefficient is nonzero. Their absolute values are at most one. The common factor \(1/(1+r_N)\) is part of this explicitly defined auxiliary source and is common to all three columns; it changes none of the asserted zeros or strictness properties. The scalar normalization of every thermal readout remains exactly \(1/(N^3Z_N)\).

Source linearity gives \(T_\chi=T_{\chi^E}+T_{\chi^B}\). Multiplication by \(\gamma_0\) defines the complete marked \(T_0,S_0\) columns by their original identities. Because all coefficients in (4) are real, every column obeys the inherited complete coherent adjoint. The \(T_0,S_0\) columns have the corresponding opposite adjoint sign, exactly as in the pinned source. The checker verifies these identities on all four spinor rows and all 64 states.

## 3. Complete thermal traces and the exact common zero

For a canonical mode with positive transition energy \(\log k\), both thermal orientations contribute

\[
\frac{k^{-t}+k^{-(N-t)}}{1+k^{-N}}
\quad\hbox{and}\quad
\frac{k^{-(N-t)}-k^{-t}}{1+k^{-N}}
\tag{5}
\]

to the second and first scalar readouts, respectively. Its negative-energy partner has the same second readout and the opposite first readout. This follows by replacing its single occupation factor with the hole factor in (1), and summing the remaining five occupations exactly. It includes both thermal images and all creation and annihilation rows.

Consequently the full source and electric/full mixed correlations satisfy, for every allowed integer observation time,

\[
\begin{aligned}
c_1(t)&=0,\\
c_2(t)&=
\frac{1}{N^3(1+r_N)^2}
\left[
4\frac{2^{-t}+2^{-(N-t)}}{1+2^{-N}}
+2\frac{3^{-t}+3^{-(N-t)}}{1+3^{-N}}
\right],\\
\ell_1\bigl(\mathcal G^{\chi^E,\chi}(t)\bigr)&=0,\\
\ell_2\bigl(\mathcal G^{\chi^E,\chi}(t)\bigr)&=
\frac{1}{N^3(1+r_N)^2}
\left[
2\frac{2^{-t}+2^{-(N-t)}}{1+2^{-N}}
-2r_N\frac{3^{-t}+3^{-(N-t)}}{1+3^{-N}}
\right].
\end{aligned}
\tag{6}
\]

The original marked \(T_0=\gamma_0\chi^E\) exchanges these two scalar readouts. The centered derivative therefore gives

\[
\begin{aligned}
\tau_1(t)&=-\frac{2}{N^3(1+r_N)^2}
\left[
\frac34\frac{2^{-t}-2^{-(N-t)}}{1+2^{-N}}
-\frac43r_N\frac{3^{-t}-3^{-(N-t)}}{1+3^{-N}}
\right],\\
\tau_2(t)&=0.
\end{aligned}
\tag{7}
\]

Equation (3), with the exact centered factors \(\sinh\log2=3/4\) and \(\sinh\log3=4/3\), now yields

\[
\boxed{\tau_1(N/3)=\tau_2(N/3)=0.}
\tag{8}
\]

No source coefficient is differentiated or retuned. The complete source matrices used in the three traces at \(N/3-1,N/3,N/3+1\) are identical.

The original full current identity gives

\[
\begin{aligned}
s_1&=\partial_0^c c_2-2\tau_1=\partial_0^c c_2<0,\\
s_2&=\partial_0^c c_1-2\tau_2=0,\\
\delta&=c_1\tau_2-c_2\tau_1=0,\\
P&=Z_N^2(s_2\tau_1-s_1\tau_2)=0.
\end{aligned}
\tag{9}
\]

The strict derivative sign follows directly from (6) for \(t<N/2\). In particular the full Wronskian is strictly positive at the common zero:

\[
c_1\partial_0^cc_1-c_2\partial_0^cc_2
=-c_2\partial_0^cc_2>0.
\tag{10}
\]

## 4. Every nonzero real current combination has a strict self Wronskian

Take any real coefficients \(\alpha,\beta\), not both zero. The first two color coefficients of \(\alpha\chi^E+\beta\chi^B\) are \((\alpha+\beta)/[2(1+r_N)]\), and the third is \([-r_N\alpha+(1+r_N)\beta]/(1+r_N)\). The complete coefficient map is injective, because its first and third rows have determinant

\[
\frac{1+2r_N}{2(1+r_N)^2}>0.
\tag{11}
\]

Each retained mode has a nonzero signed transition energy. Distinct canonical modes occupy distinct matrix entries on the full occupation space. Thus a nonzero real combination in (11) cannot commute with \(T\) or \(T^2\).

More strongly, repeating the complete trace calculation, with these real coefficients and their squares, gives

\[
\ell_1\bigl(
\mathcal G^{\alpha\chi^E+\beta\chi^B,
             \alpha\chi^E+\beta\chi^B}(t)\bigr)=0
\tag{12}
\]

and

\[
\begin{aligned}
&\ell_2\bigl(
\mathcal G^{\alpha\chi^E+\beta\chi^B,
             \alpha\chi^E+\beta\chi^B}(t)\bigr)\\
&=\frac{1}{N^3(1+r_N)^2}
\left[
(\alpha+\beta)^2
 \frac{2^{-t}+2^{-(N-t)}}{1+2^{-N}}
+2[-r_N\alpha+(1+r_N)\beta]^2
 \frac{3^{-t}+3^{-(N-t)}}{1+3^{-N}}
\right]>0.
\end{aligned}
\tag{13}
\]

The negative centered derivative of (13) is

\[
\begin{aligned}
\frac{1}{N^3(1+r_N)^2}
\left[
\frac34(\alpha+\beta)^2
 \frac{2^{-t}-2^{-(N-t)}}{1+2^{-N}}
+\frac83[-r_N\alpha+(1+r_N)\beta]^2
 \frac{3^{-t}-3^{-(N-t)}}{1+3^{-N}}
\right]>0
\end{aligned}
\tag{14}
\]

for \(t<N/2\). The two real square coefficients cannot both vanish by (11). Equations (12)–(14) prove a strict self Wronskian for **every** nonzero real combination. This universal statement follows from the exact complete quadratic forms; it is not inferred from sampling several coefficient choices.

## 5. Complete centered-derivative Gram form

The real centered-derivative Gram matrix in the ordered source pair \((\chi^E,\chi^B)\) means the matrix with entry
\(-\partial_0^c\ell_2(\mathcal G^{\chi^A,\chi^D})(N/3)\), for \(A,D\) each equal to \(E\) or \(B\). Its entries are obtained by the complete occupation trace, and (3) gives its exact value:

\[
\boxed{
\frac{4(1+2r_N)}{3N^3(1+r_N)^2}
\frac{3^{-N/3}-3^{-2N/3}}{1+3^{-N}}
\begin{pmatrix}
r_N&-r_N\\
-r_N&r_N+2
\end{pmatrix}.}
\tag{15}
\]

The prefactor is positive. The first diagonal entry of the displayed matrix is \(r_N>0\), and its determinant is \(2r_N>0\). Thus the full real centered-derivative Gram form is positive definite. Its electric row nevertheless annihilates the full-source coefficient vector:

\[
\begin{pmatrix}r_N&-r_N\end{pmatrix}
\begin{pmatrix}1\\1\end{pmatrix}=0.
\tag{16}
\]

This is exactly the zero in (8). The matrix (15) is a calculated consequence of the complete four-spinor, 64-state system (1)–(4), not a replacement for that system.

## 6. Executed finite verification and limitations

The exact fixtures were executed at both original search-range periods:

\[
\begin{array}{c|c|c|c}
N&t&N/2-t&r_N\\\hline
36&12&6&\displaystyle\frac{2401514164751985952}{32913399541616361}\\[2mm]
39&13&13/2&\displaystyle\frac{8497786690144879260464128}{77633591153406004494963}
\end{array}
\tag{17}
\]

The standalone checker constructs all six 64-by-64 canonical annihilation matrices, verifies all canonical anticommutators on all occupation states, builds every complete marked spinor, and sums every state pair in the original thermal trace. It checks both neighboring times with fixed source matrices, both full source adjoints, the complete \(T_0,S_0\) identities, both Ward–Wronskian algebraic identities, the positive commutator trace identity, and the two zero response readouts. It also verifies all coefficients of the universal real quadratic forms (12)–(15), their strictness conditions, and the exact source provenance.

Commands executed from this directory:

```sh
python3 -I -B verify_strict_pencil_common_zero.py --write
python3 -I -B verify_strict_pencil_common_zero.py --check
```

The frozen result contains **23 grouped exact scientific checks and one grouped provenance check**. Twelve inherited exact assertions are included in the grouped scientific checks; they are not counted again. During development, two provisional coefficient formulas for the Gram prefactor and source coefficient minor were rejected by complete rational trace checks; the corrected expressions are (11) and (15), and the final replay checks both exactly.

Replacing the centered derivative by a continuum derivative would replace the zero cancellation by a nonzero multiple of \(\log2-(9/16)\log3>0\), since \(2^{16}>3^9\). The full two-image formula (6) is verified directly; no image or source contribution is omitted.

The result does not establish an actual Wilson common zero, a failure of actual tuning, or completion of any milestone. It only rules out inferring original electric/full response nonvanishing from strict real source independence, strict self Wronskians, and a positive definite centered-derivative Gram form alone. It requires a separately attributed internal AI scope review before use as reviewed evidence.

## 7. Immutable imported source pins

Repository: `lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`. The complete, nontruncated input tree at `1720a3f3f4ee8fa7eec212b41b415f98b860664a` contains these exact blobs. Their membership was checked against `next4045_input_tree.json`, and their contents were fetched and checked byte for byte:

| Local copy | Original repository path | Git blob | SHA-256 |
|---|---|---|---|
| `auxiliary_sources/verify_full_electric_wronskian_control.py` | `n1/research/cliff40_20261126/15/b08_critical_control/signal/verify_full_electric_wronskian_control.py` | `77474c25697ea9cb0794db1ed9ebd0e313fa6553` | `1cf0c0575511785114f1b755554ceac694bdb80a180f6562d859d700df5784e6` |
| `auxiliary_sources/physical_current_two_time_bound.md` | `n1/research/cliff40_20261126/15/b08_critical_control/signal/sources/physical_current_two_time_bound.md` | `7c9295241c1d17c75791f9d1cacf8eaf2e4f1109` | `6d964b992f4dbf152d2c28525bb596d714b7c7a8c4d456097434d232b816d445` |

The imported auxiliary source convention is also described in sections 4–5 of `n1/research/cliff40_20261126/15/b08_critical_control/signal/full_electric_wronskian_control.md` at the declared input revision. The two imported files are complete; their sizes are 18,752 and 15,518 bytes, respectively. The checker reuses only the original complete thermal matrix routines and checks every imported byte before executing them.
