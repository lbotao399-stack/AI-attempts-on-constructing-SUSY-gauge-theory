"""Check the exact independently archived general-analysis modules and import closure."""
from pathlib import Path
from hashlib import sha256,sha1
import json,re
from graphlib import TopologicalSorter

here=Path(__file__).resolve().parent
root=here.parents[2]
manifest=json.loads((here/'standalone_abstract_manifest.json').read_text())
assert len(manifest)==6
edges={}
for m,e in manifest.items():
    p=root/e['path']
    raw=p.read_bytes()
    assert sha256(raw).hexdigest()==e['sha256'],m
    assert sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==e['git_blob'],m
    source=re.sub(r'/-.*?-/|--[^\n]*',' ',raw.decode(),flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source),m
    imports=re.findall(r'^import ([\w.]+)',raw.decode(),re.M)
    assert imports==e['imports'] and all(i.startswith('Mathlib') or i in manifest for i in imports),m
    edges[m]=[i for i in imports if i in manifest]
order=tuple(TopologicalSorter(edges).static_order())
print('PASS six exact source files, standalone import closure:',', '.join(order))
