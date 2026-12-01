"""Check the Lean integers against the pinned Majorana sampler convention."""

from pathlib import Path
import sys

from sympy import Matrix, diag, eye, kronecker_product, zeros

directory = Path(__file__).resolve().parent
sys.path.insert(0, str(directory.parent / "n1"))
from fermion_refinement import append_sources, pfaffian_minors


skew = Matrix([[0, 1], [-1, 0]])
C = diag(skew, -skew, skew, -skew)
D = diag(zeros(4), (eye(4)/2 + kronecker_product(2*skew, eye(2))).inv())
A = C*D
norm = pfaffian_minors(2*C)(tuple(range(8)))
I = eye(8)
sels = [I[:,i] for i in (0,7,1,2,3)]
def mk(variations,spec):
    rows = Matrix.vstack(*([v.T*A for v in variations] + [(C*u).T for u in spec]))
    h = -rows*C.inv()*rows.T/2
    M = append_sources(A,rows,h)
    T=eye(M.rows)
    for j,v in enumerate(variations):
        T[:8,8+j] = v
    actual = T.T*M*T
    p=len(variations)
    assert all(actual[i,8+j] == 0 for i in range(8) for j in range(p))
    for j,v in enumerate(variations):
        for k,w in enumerate(variations):
            assert actual[8+j,8+k] == -(v.T*A*(eye(8)-D/2)*w)[0]
        for k,u in enumerate(spec):
            assert actual[8+j,8+p+k] == (v.T*C*(eye(8)-D/2)*u)[0]
    return M,actual

def pf(M):
    return pfaffian_minors(M)(tuple(range(M.rows)))
def mat(M):
    return "[" + ",\n  ".join(str([int(m) for m in M.row(i)]) for i in range(M.rows)) + "]"

found=None
for q in range(5,8):
    pair=mk([I[:,4],I[:,q]],[I[:,i] for i in range(4)])
    if pf(pair[0])!=0:
        found=q,pair
        break
assert found
q,(M2,S2)=found
M0,S0=mk([I[:,4]],sels[:3])
M1,S1=mk([I[:,4]],sels)
assert norm == 16
lean = (directory / "WardPfaffianContact.lean").read_text(encoding="utf-8")
expected = [0, 1, 16]
denominators = [1, 289, 4913]
for i, (name, M, S) in enumerate([
    ("oneBelow", M0, S0),
    ("oneThreshold", M1, S1),
    ("twoThreshold", M2, S2),
]):
    assert denominators[i] * pf(M) == expected[i] * norm
    assert pf(M)==pf(S)
    for suffix,V in [("Original",M),("Sheared",S)]:
        W=(578 if name=="twoThreshold" else 34)*V
        assert all(m.q==1 for m in W)
        declaration = f"def {name}{suffix} : List (List Int) := {mat(W)}"
        assert declaration in lean, f"Lean matrix differs: {name}{suffix}"
    print(name, "normalized coefficient:", pf(M) / norm)
