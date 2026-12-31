"""Absolute Wick-sign audit for the original #937 check_resonance.py exact() fixture.
Independent exterior-algebra expansion; this certifies the finite sign only.
Run beside the original checker: python3 -I -B -W error check_absolute_wick.py
"""
import ast
from itertools import product
from pathlib import Path
import sympy as s

assert __debug__

def top_from_exp(entries):
    # The degree-four term of exp(sum_{i<j} Aij eta_i eta_j) is Q^2/2.
    # Compute exterior signs directly, without a Pfaffian formula.
    result = s.Integer(0)
    for (ij, a), (kl, b) in product(entries.items(), repeat=2):
        seq = ij + kl
        if len(set(seq)) != 4:
            continue
        inversions = sum(seq[i] > seq[j] for i in range(4) for j in range(i+1,4))
        result += (-1)**inversions * a * b
    return s.expand(result / 2)

def from_syntax(node, env):
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -from_syntax(node.operand, env)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
        return from_syntax(node.operand, env)
    if isinstance(node, ast.BinOp):
        a, b = from_syntax(node.left, env), from_syntax(node.right, env)
        if isinstance(node.op, ast.Add): return a+b
        if isinstance(node.op, ast.Sub): return a-b
        if isinstance(node.op, ast.Mult): return a*b
    raise ValueError("Unexpected bare Wick expression: " + ast.dump(node))

def main():
    xx, xy, yx, yy, same_left, same_right = s.symbols(
        "xx xy yx yy same_left same_right")
    env = dict(zip(("xx","xy","yx","yy"), (xx,xy,yx,yy)))
    entries = {(0,1):same_left, (0,2):xx, (0,3):xy,
               (1,2):yx, (1,3):yy, (2,3):same_right}
    full = top_from_exp(entries)
    # Isolated matching tests give three independent absolute signs.
    cases = [({(0,1):1,(2,3):1}, 1),
             ({(0,2):1,(1,3):1}, -1),
             ({(0,3):1,(1,2):1}, 1)]
    for terms, expected in cases:
        assert top_from_exp(terms) == expected
    assert s.expand(full-(same_left*same_right-xx*yy+xy*yx)) == 0
    centered = full.subs({same_left:0,same_right:0})
    source = Path(__file__).with_name("check_resonance.py")
    tree = ast.parse(source.read_text())
    exact = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name=="exact"]
    assert len(exact)==1
    assigns = [n for n in ast.walk(exact[0]) if isinstance(n, ast.Assign)
               and any(isinstance(t,ast.Name) and t.id=="bare" for t in n.targets)]
    assert len(assigns)==1
    actual = from_syntax(assigns[0].value, env)
    assert s.expand(actual-centered)==0
    mutant = ast.parse("+xx*yy+xy*yx", mode="eval").body
    assert s.expand(from_syntax(mutant,env)-centered) == 2*xx*yy
    assert (from_syntax(mutant,env)-centered).subs({xx:2,yy:3,xy:0,yx:0}) == 12
    for vals in product((-2,-1,0,1,2),repeat=4):
        repl = dict(zip((xx,xy,yx,yy), vals))
        assert actual.subs(repl)==centered.subs(repl)
    print("PASS 3 independent matching signs; symbolic full/centered Wick coefficient; 625 integer fixtures; maintainer's sign mutation rejected")

if __name__ == "__main__":
    main()

