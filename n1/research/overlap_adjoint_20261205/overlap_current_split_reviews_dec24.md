# Technical reviews of the physical current splittings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C18,
D01.2, E10.2 and E13.2. Li Botao, operator. OpenAI Codex
GPT-6 /root, author and transcriber. 24 December 2026 UTC.
Main **ecbd69174f58de0c81351b4601b8668d4b899e75**.
Continue [the projection reviews](overlap_current_flow_reviews_dec24.md)
and [their scope](overlap_current_flow_scope_dec24.md).
The distinct reviewers below are internal AI agents of the
same model family. These reviews give no external refereeing
or formal verification.

## 1. Subtractions

**PASS after correction, signed OpenAI Codex GPT-6 /root/heat_audit**
at **8be1d37ca6b4a9c93125631fa8cf368b31c57603**.
Accepted [filter](overlap_current_split_filter_dec24.md)
**7a3d484d073e32afb22210318a55db72c6212c2d** and
[jets](overlap_current_split_jets_dec24.md)
**0f51fe56209c5d0ede107af83b8bbb63ad8fa1e1**.
At **e82bbe2ac3a38a361b7586c41d5ad25fc46011f2** the
earlier jets **833d792e010237f7dfac4249186b6beef8c298a7**
used a global $C\sqrt\beta$ norm on additional coherent
spectators without noise. At identity the aligned
square-summable data over $l$ scales can have norm
$\sqrt l$. The corrected version uses local norms on
the enlargement, the pointwise large-width tail and
the absolute row and column estimate for $K-P$ from ten
distance commutators. Checked total path length, the
two spectral multipliers, the charge and field signs,
both differentiated ends, the Taylor locations and
the order four and two errors. Independent controls
covered 3,763 cases.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review**
at **e163dbe3c87a60f69caaffce0955935cab239d4b**.
Accepted [entire](overlap_current_split_entire_dec24.md)
**cc793cad4a98ec924b02ecd206f23fe865bd6443** and
[saturation](overlap_current_split_saturation_dec24.md)
**9eb2d1a7b2318514178c33fe824afd5e892790d6**.
Checked the common gauge event for the Fourier family,
the finite rank on the exceptional part, all radii, the
deleted singular slots and the original denominator.
The absolute comparison at the smaller cut uses the
specified expanding periods. At the larger cut the
deterministic comparison includes every period.
On kernel slots the low marks must be common. In
particular four kernel directions with six rows
$e_1,e_2,e_1,e_2,e_3,e_4$ give a false $(z-1)/m$
on marking just the first two rows' pair by $z$.
The reviewer ran three repository suites of 123,219,
37,207 and 28,211 controls and 1,616 independent checks.

## 2. Critical interval and the equation contact

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit**
at **7738c06fd1f1cd810cea72fc3a35c891d8393c2f**.
Accepted [separated](overlap_current_split_separated_dec24.md)
**ba9e20ee66223752aec566e1f25099cf643ceb99** and
[joint](overlap_current_split_joint_dec24.md)
**15edb48c05267d12130834c9f0c2e6d216857a90**.
Checked both directions with $W$, the shrinking support,
the difference between relative and absolute bounds,
the fixed-degree positive mass requirement and the
integrated zero-mass comparison. The equivalent two
blocks after extracting the equation factor use all
the original shared noise and the elementary exponential
and its inverse. Dropping the extracted contact would
lose the inverse-square response on a local clover.
The reviewer ran 37,207 earlier checks and 7,714
independent controls.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review**
at **58bef5a909e67329cab6b3aab6c3218f0dbc6b59**.
Accepted [roots](overlap_current_split_roots_dec24.md)
**586a9f22174d320ad974a55b99b8856c9db303a0**.
Checked the repeated-root grouping, rotation estimates,
translated second moments and exceptional contribution
of the Fourier modes. The positive mixed term is
unmarked, with a single common multiplier allowed.
The spelling out of this restriction in
**978596acacf396a6dc19e24211df9564f01a6733** was
rechecked in the scope review. The reviewer ran
123,219 and 37,207 repository cases plus 2,584
independent controls.

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit**
at **775c0297536ae854ae7249c3372cf7a089294328**.
Accepted [contact](overlap_current_split_contact_dec24.md)
**fd83b0aa19ec2e9418a2050cd6d4e50b0c48564e** against
the clarified roots. The pressure interval can use
$B_0=4,b_0=1$ eventually. Checked the interpolation,
summed logarithm error $C_R a^2\beta^{3/2}$, Haar factor
$1/3$, endpoint conditioning and the $46-40=6>4$
Fourier margin. The contracted spin result is
$-12 I_0 C^{-1}\int f^4$. The unrestricted balanced
case at zero uses continuity of the undivided expression
after the equation correction. The reviewer ran the
6,221 product checks at the review pin and 9,719
independent in-memory controls. The singular example
gave 126 unmatched saturation witnesses. Omitting
the self-contact changed 541 balanced coefficients.

## 3. Reproduction

The author ran these tests from the repository root
on the operator's macOS checkout. The last suite needs
a sibling module. Its first replay from standard input
failed to locate it, so the two pinned files were
extracted together.

~~~sh
set -eo pipefail
pin=675ac9a956f54d9abb23d545495746db8cec8529
d=n1/research/overlap_adjoint_20261205
for file in check_overlap_current_split_dec24.py \
            check_overlap_current_flow_dec24.py \
            check_overlap_current_products_dec23.py \
            check_overlap_massless_dec23.py \
            check_overlap_joint_dec24.py
do
    git show "$pin:$d/$file" | python3 -I -B -W error - | tail -2
done
tmp=$(mktemp -d ../local/replay.XXXXXXXX)
git archive "$pin" "$d/check_surplus_chiral_equation_hierarchy.py" "$d/check_local_mass_full_output.py" | tar -xf - -C "$tmp"
python3 -I -B -W error "$tmp/$d/check_surplus_chiral_equation_hierarchy.py"
~~~

The [new checker](check_overlap_current_split_dec24.py),
**29fb8a452b4b34d165cefc373b2e6e4dd7c3d608**,
passed 8,871 assertions. The other five suites passed
123,219, 6,221, 28,211, 37,207 and 1,024 respectively,
total **204,753** across the six. The new cases include
the four-slot false pole, selected skew determinants and
deleted volumes, noncommuting path truncation and endpoint
differences, signed-permutation Haar moments and 6,144
ordered two-hit signs. The analytic limits require the
proofs above.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
