# A prescribed length for the signed Wilson cylinder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18, B08.5 and D10. Li Botao, operator. OpenAI Codex GPT-6
/root, 23 December 2026 UTC. Output [November transfer](./).
Input main **2b71f9f1869e46b0d419aec90b1b3f102ae7000d**,
map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
Earlier inputs in the effective-length proof refer to that main.

## Domain and first missing estimate

Take the original Wilson gauge measure, one adjoint Wilson
Majorana, negative exponent, charge divisor, periodic links
and periodic spatial spin, antiperiodic temporal spin. Take
spatial sizes $L_1,N,N$ along $x,y,z$, temporal size $N$,
$N\ge8$, $L_1\ge N$, $|m|\le1/2592$, $4\le\beta=4/g^2\le N$.
This includes the critical search at $\beta=4\log N$.
The original partition is $Z_1$, its partner with the
additional antiperiodic $x$ sign is $Z_2$.

[Parity (5)](wilson_cylinder_parity_dec22.md),
blob **2a28e6e8e13566af345503a96fb270e42eab5ce3**, gives
$$
 0\le1-Z_1/Z_2\le 2(\operatorname{Tr}T/\lambda)
                        (\lambda_{\rm o}/\lambda)^{L_1-1},
 \qquad \lambda_{\rm o}<\lambda .
$$
Here $T$ is the positive transfer on singlets along $x$,
$\lambda=\|T\|$ and $\lambda_{\rm o}$ is its odd norm.
The proof treats the three other periods as fixed before
using compactness. The [source estimate (1)](wilson_cylinder_transport_dec22.md),
blob **3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**, needs
$Z_2/Z_1\le2$. Give a length depending only on $N$ which
works uniformly, without spectral data or a search in mass.
Keep track of every factor that grows with $N$. In particular
a bound per unit four-volume does not suffice. This addresses
the cylinder-length objection on the issue.

## Test of the proposed argument

Use the actual transfer and both traces of
[signed pressure §§2–4](wilson_signed_pressure_dec12.md),
blob **893f67f7d8ca929e450324d9ac63a467876355fd**,
[the November signed shifts](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**,
and the [coherent map (4)–(9)](signed_pressure_dec12_inputs/source_transfer_theorem.md),
blob **75324f1cb1179284b54652d2eb2dc8f16e2087a5**.
Force a lower signal with two opposite transitions of definite
parity. Retain the temporal center sign separately. An arbitrary
odd matrix could have equal opposite transitions, so its
supertrace test could vanish. To get an upper bound in physical
time, move only the translated word through the half steps.
Its link and fermion support must be controlled quantitatively
even with a character on every time cut. Do not assume that
the inverse kinetic operator is bounded, or that omission of
all spatial Gauss constraints costs a length-independent factor.
Compare the final length with an equal-sided lattice and obtain
separate technical and scope review before using the result.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
