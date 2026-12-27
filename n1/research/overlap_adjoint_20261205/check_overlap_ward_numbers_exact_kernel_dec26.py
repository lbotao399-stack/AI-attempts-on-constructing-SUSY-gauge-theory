"""Exact T1(c) neutral monomial-support supplement to neutral v2 checker.
Usage: python -I -B -W error support.py neutral_exact_v2.py donor.py
No supergravity interpretation inferred.
"""
from pathlib import Path
from hashlib import sha1
import sys
if not __debug__:raise RuntimeError("assertions required")
if len(sys.argv)!=3:raise SystemExit(__doc__)
data=Path(sys.argv[1]).read_bytes()
assert sha1(b"blob %d\0"%len(data)+data).hexdigest()=="b482bb10e2446f82327c83549f7348992325f928"
ns={"__name__":"_neutral_support","__file__":sys.argv[1]}
exec(compile(data,sys.argv[1],"exec"),ns)
exec(compile(ns["DIMENSION_CODE"],"<dim>","exec"),{})
s=ns["converted"](Path(sys.argv[2]).read_bytes())
s=s[:s.rindex("if __name__=='__main__':")]+"\nif __name__=='__main__':\n    structural()\n    a0,a1,u0,u1=bases()\n    R=coordinates(a0,u0,u1)\n    Q,piv=certified_rref(clear_rows(matrix_pairs(R)),'R')\n    assert len(piv)==96\n    for j in range(R.cols):\n        if j in piv:continue\n        x=[FF(0)]*R.cols;x[j]=FF(1)\n        for i,k in enumerate(piv):x[k]=-FF(*Q[i,j])\n        if not any(x[:u0.size]):continue\n        den=lcm(*[v.denominator for v in x]); y=[int(v*den) for v in x]\n        g=gcd(*y[:u0.size])\n        assert R*Matrix(y)==Matrix([0]*R.rows)\n        assert gcd(*y)==1\n        groups=[]\n        for head,names,ws,off,sz,fields,chosen in u0.groups:\n            assert any(y[off:off+sz]),('zero group',fields)\n            pairs=[];off0=off\n            for w,ids in ws:\n                for c in ids:\n                    if y[off0]:pairs.append((w.text,c,str(FF(y[off0],g))))\n                    off0+=1\n            groups.append((''.join(fields),pairs))\n        assert set(k for k,v in groups)=={'JK','RR','fg','JJf','JKR','KKg','JJKK'}\n        print('U0 REPRESENTATIVE (projection primitive normalization):',groups,flush=True)\n        print('full integer vector:',y,flush=True)\n        break\n    else:raise AssertionError(\"no nonzero u0 projection\")\n"
exec(compile(s,"<neutral-support>","exec"),{"__name__":"__main__","__file__":"<neutral-support>"})
